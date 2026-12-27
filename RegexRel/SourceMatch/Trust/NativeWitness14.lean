module

public import RegexRel.SourceMatch.Trust.MirWitnessReturn14
public import RegexRel.SourceMatch.Trust.MirIntervalBytes14

/-! The selected String and &str witness path over initialized byte regions.
The entry regions supply allocation metadata. The execution checks pointer
provenance and arithmetic bounds against that metadata and checks UTF-8 over
the loaded bytes. The caller reserves the destination of &str's Into<String>.
The word's original allocation becomes the returned witness's word. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeWitness14

open MirFrame14 (Frame args put init fetch)
open MirIntervalBytes14 (Byte Heap readBytes writeBytes)
open MirWitnessReturn14 (Usize)

structure Region where
  owner : Nat
  epoch : Nat
  address : Nat
  length : Nat
  capacity : Nat
  live : Bool
  deriving DecidableEq, Repr

structure Pointer where
  owner : Nat
  epoch : Nat
  address : Nat
  length : Nat
  deriving DecidableEq, Repr

def pointer (r : Region) : Pointer := ⟨r.owner,r.epoch,r.address,r.length⟩

def bounded (r : Region) : Prop :=
  (0 < r.address ∧ r.address < 2^64) ∧ r.length ≤ r.capacity ∧ r.capacity < 2^63 ∧
    r.address + r.capacity ≤ 2^64

instance (r : Region) : Decidable (bounded r) := by unfold bounded; infer_instance

def admitted (r : Region) (p : Pointer) : Prop :=
  r.live = true ∧ bounded r ∧ p = pointer r

instance (r : Region) (p : Pointer) : Decidable (admitted r p) := by
  unfold admitted
  infer_instance

def byteArray (bytes : List Byte) : ByteArray := ⟨(bytes.map UInt8.ofFin).toArray⟩

def bytesOf (s : String) : List Byte := s.toByteArray.data.toList.map UInt8.toFin

def decode (bytes : List Byte) : Option String := String.fromUTF8? (byteArray bytes)

@[simp] theorem byteArray_size (bs : List Byte) : (byteArray bs).size = bs.length := by
  simp [byteArray, ByteArray.size]

theorem decoded_bytes {bs : List Byte} {s : String} (ok : decode bs = some s) :
    s.toByteArray = byteArray bs := by
  unfold decode String.fromUTF8? at ok
  split at ok
  · cases ok
    rfl
  · contradiction

@[simp] theorem decode_bytesOf (s : String) : decode (bytesOf s) = some s := by
  have round : byteArray (bytesOf s) = s.toByteArray := by
    simp [byteArray,bytesOf,List.map_map,Function.comp_def]
  rw [decode,round,String.fromUTF8?,dite_eq_left s.isValidUTF8]
  rfl

private theorem list_count_le (cs : List Char) : cs.length ≤ cs.utf8Encode.size := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    rw [List.length_cons,List.utf8Encode_cons,ByteArray.size_append]
    have sz : [c].utf8Encode.size = c.utf8Size := by
      simp [List.utf8Encode_singleton,ByteArray.size]
    have hp := c.utf8Size_pos
    omega

theorem char_count_le (s : String) : s.toList.length ≤ s.utf8ByteSize := by
  have enc : s.toList.utf8Encode = s.toByteArray :=
    congrArg String.toByteArray (String.ofList_toList (s := s))
  simpa only [enc,String.size_toByteArray] using list_count_le s.toList

def loadBytes (h : Heap) (r : Region) (p : Pointer) : Option (List Byte) :=
  if admitted r p then readBytes h p.address p.length else none

def load (h : Heap) (r : Region) (p : Pointer) : Option String :=
  (loadBytes h r p).bind decode

private theorem read_length {h : Heap} {address length : Nat} {bs : List Byte}
    (read : readBytes h address length = some bs) : bs.length = length := by
  induction length generalizing address bs with
  | zero =>
    simp [readBytes] at read
    simp [← read]
  | succ n ih =>
    change (h address).bind (fun b =>
      (readBytes h (address+1) n).bind (fun tail => some (b::tail))) = some bs at read
    obtain ⟨b,_,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail,take,done⟩ := Option.bind_eq_some_iff.mp rest
    rcases Option.some.inj done with rfl
    simp [ih take]

theorem load_spec {h : Heap} {r : Region} {p : Pointer} {s : String}
    (ok : load h r p = some s) :
    admitted r p ∧ ∃ bs, readBytes h r.address r.length = some bs ∧
      s.toByteArray = byteArray bs ∧ s.utf8ByteSize = r.length ∧
      s.toList.length < 2^64 := by
  obtain ⟨bs,take,decoded⟩ := Option.bind_eq_some_iff.mp ok
  unfold loadBytes at take
  split at take
  · rename_i hp
    have read : readBytes h r.address r.length = some bs := by
      simpa [hp.2.2,pointer] using take
    have data := decoded_bytes decoded
    have size : s.utf8ByteSize = r.length := by
      rw [← String.size_toByteArray,data,byteArray_size,read_length read]
    have cnt := char_count_le s
    have bound := hp.2.1.2
    exact ⟨hp,bs,read,data,size,by omega⟩
  · contradiction

theorem load_width {h : Heap} {r : Region} {p : Pointer} {s : String}
    (read : load h r p = some s) : s.toList.length < 2^64 := by
  obtain ⟨_,_,_,_,_,width⟩ := load_spec read
  exact width

theorem load_exact {h : Heap} {r : Region} {p : Pointer} {bs : List Byte} {s : String}
    (ok : admitted r p) (initialized : readBytes h r.address r.length = some bs)
    (utf8 : decode bs = some s) : load h r p = some s := by
  rw [load,loadBytes,ite_eq_left ok]
  simpa [ok.2.2,pointer,initialized] using utf8

theorem load_utf8 {h : Heap} {r : Region} {p : Pointer} {bs : List Byte}
    (ok : admitted r p) (initialized : readBytes h r.address r.length = some bs)
    (utf8 : (byteArray bs).IsValidUTF8) :
    ∃ s, load h r p = some s ∧ s.toByteArray = byteArray bs ∧
      s.utf8ByteSize = r.length ∧ s.toList.length < 2^64 := by
  let s := String.fromUTF8 (byteArray bs) utf8
  have decoded : decode bs = some s := by
    rw [decode,String.fromUTF8?,dite_eq_left utf8]
  have read := load_exact ok initialized decoded
  obtain ⟨_,_,_,_,size,width⟩ := load_spec read
  exact ⟨s,read,decoded_bytes decoded,size,width⟩

def retire (r : Region) : Region := {r with epoch := r.epoch+1, live := false}

@[simp] theorem retired_load (h : Heap) (r : Region) (p : Pointer) :
    load h (retire r) p = none := by
  simp [load,loadBytes,admitted,retire]

def vacant (h : Heap) (r : Region) : Bool :=
  (List.range r.capacity).all fun i => (h (r.address+i)).isNone

theorem vacant_iff (h : Heap) (r : Region) :
    vacant h r = true ↔ ∀ i, i < r.capacity → h (r.address+i) = none := by
  simp [vacant,List.all_eq_true]

def separate (a b : Region) : Prop :=
  a.owner ≠ b.owner ∧
    (a.capacity = 0 ∨ b.capacity = 0 ∨
      a.address + a.capacity ≤ b.address ∨ b.address + b.capacity ≤ a.address)

instance (a b : Region) : Decidable (separate a b) := by unfold separate; infer_instance

def copyOK (h : Heap) (word source target : Region) : Prop :=
  target.live = true ∧ bounded target ∧ target.length = 0 ∧ vacant h target = true ∧
    source.length ≤ target.capacity ∧ separate word target ∧ separate source target ∧
      separate word source

instance (h : Heap) (word source target : Region) : Decidable (copyOK h word source target) := by
  unfold copyOK
  infer_instance

def filled (source target : Region) : Region := {target with length := source.length}

def copyInto (h : Heap) (word source target : Region) (p : Pointer) : Option (Heap × Region) := do
  if copyOK h word source target then
    let bs ← loadBytes h source p
    let _ ← decode bs
    return (writeBytes h target.address bs,filled source target)
  else none

private theorem read_congr {h g : Heap} {address length : Nat}
    (same : ∀ q, address ≤ q → q < address + length → g q = h q) :
    readBytes g address length = readBytes h address length := by
  induction length generalizing address with
  | zero => rfl
  | succ len ih =>
    rw [readBytes,readBytes,same address (by omega) (by omega)]
    rw [ih (fun q h₁ h₂ => same q (by omega) (by omega))]

theorem copy_frame {h : Heap} {word source target : Region} {p : Pointer} {g : Heap}
    {out : Region} (run : copyInto h word source target p = some (g,out)) :
    ∀ q, ∀ (_outside : q < target.address ∨ target.address + source.length ≤ q), g q = h q := by
  unfold copyInto at run
  split at run
  · obtain ⟨bs,take,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
    change some (writeBytes h target.address bs,filled source target) = some (g,out) at done
    rcases Option.some.inj done with ⟨rfl,rfl⟩
    unfold loadBytes at take
    split at take
    · rename_i ok
      have len := read_length take
      rw [ok.2.2] at len
      change bs.length = source.length at len
      intro q outside
      apply MirIntervalBytes14.write_noninterference
      rwa [len]
    · contradiction
  · contradiction

theorem copy_exact {h : Heap} {word source target : Region} {p : Pointer} {s : String}
    (ready : copyOK h word source target) (loaded : load h source p = some s) :
    ∃ g, copyInto h word source target p = some (g,filled source target) ∧
      load g (filled source target) (pointer (filled source target)) = some s := by
  obtain ⟨bs,read,decoded⟩ := Option.bind_eq_some_iff.mp loaded
  obtain ⟨adm,bytes,taken,_⟩ := load_spec loaded
  have same : readBytes h source.address source.length = some bs := by
    rw [loadBytes,ite_eq_left adm] at read
    simpa [adm.2.2,pointer] using read
  have len := read_length same
  refine ⟨writeBytes h target.address bs,?_,?_⟩
  · simp [copyInto,ready,read,decoded]
  · have ok : admitted (filled source target) (pointer (filled source target)) :=
      ⟨ready.1,⟨ready.2.1.1,ready.2.2.2.2.1,ready.2.1.2.2⟩,rfl⟩
    apply load_exact ok _ decoded
    simpa [filled,len] using MirIntervalBytes14.read_written h target.address bs

theorem copy_preserves_load {h g : Heap} {word source target r : Region} {p q : Pointer}
    {out : Region} {s : String} (run : copyInto h word source target p = some (g,out))
    (separated : separate r target) (loaded : load h r q = some s) :
    load g r q = some s := by
  obtain ⟨adm,_⟩ := load_spec loaded
  have ready : copyOK h word source target := by
    unfold copyInto at run
    split at run
    · assumption
    · contradiction
  have lengths := adm.2.1.2.1
  have targetLength := ready.2.2.2.2.1
  have same := read_congr (h := h) (g := g) (address := r.address) (length := r.length)
    (fun addr lo hi => by
      apply copy_frame run addr
      rcases separated.2 with hsep | hsep | hsep | hsep
      · omega
      · omega
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))
  rw [load,loadBytes,ite_eq_left adm] at loaded ⊢
  simpa [adm.2.2,pointer,same] using loaded

def transfer (r : Region) : Region := {r with epoch := r.epoch+1}

theorem transfer_load {h : Heap} {r : Region} {s : String}
    (ok : load h r (pointer r) = some s) :
    load h (transfer r) (pointer (transfer r)) = some s := by
  have adm := (load_spec ok).1
  have live : admitted (transfer r) (pointer (transfer r)) := ⟨adm.1,adm.2.1,rfl⟩
  rw [load,loadBytes,ite_eq_left adm] at ok
  rw [load,loadBytes,ite_eq_left live]
  exact ok

@[simp] theorem transfer_old_pointer_refused (h : Heap) (r : Region) :
    load h (transfer r) (pointer r) = none := by
  have stale : ¬ admitted (transfer r) (pointer r) := by
    intro adm
    have epochs := congrArg Pointer.epoch adm.2.2
    change r.epoch = r.epoch + 1 at epochs
    omega
  simp [load,loadBytes,stale]

structure Witness where
  word : Region
  relation : Region
  count : Usize
  deriving DecidableEq, Repr

inductive Value where
  | owner (p : Pointer)
  | relation (p : Pointer)
  | stringRef (p : Pointer)
  | slice (p : Pointer)
  | chars (p : Pointer)
  | count (n : Usize)
  | relationOwned (r : Region)
  | witness (w : Witness)
  deriving DecidableEq, Repr

abbrev Locals := Frame Value

def copyable : Value → Bool
  | .relation _ | .stringRef _ | .slice _ | .count _ => true
  | _ => false

def entry (word relation : Pointer) : Locals := args [.owner word,.relation relation]

def countPrefix (h : Heap) (word : Region) (f : Locals) : Option Locals := do
  let .owner p ← f 1 | none
  if !decide (admitted word p) then none else
    let g ← init f 6 (.stringRef p)
    let (.stringRef r,g) ← fetch copyable g (.move 6) | none
    let g ← init g 5 (.slice r)
    let (.slice r,g) ← fetch copyable g (.copy 5) | none
    let g ← init g 4 (.chars r)
    let (.chars r,g) ← fetch copyable g (.move 4) | none
    let s ← load h word r
    if fit : s.toList.length < 2^64 then init g 3 (.count ⟨s.toList.length,fit⟩)
    else none

def countFrame (word rel : Pointer) (n : Usize) : Locals :=
  let borrowed := put (entry word rel) 6 (some (.stringRef word))
  let sliced := put (put borrowed 6 none) 5 (some (.slice word))
  let iterated := put sliced 4 (some (.chars word))
  put (put iterated 4 none) 3 (some (.count n))

theorem count_prefix_exact {h : Heap} {word : Region} {p rel : Pointer} {s : String}
    (loaded : load h word p = some s) :
    countPrefix h word (entry p rel) =
      some (countFrame p rel ⟨s.toList.length,load_width loaded⟩) := by
  have adm := (load_spec loaded).1
  have width := load_width loaded
  change s.toList.length < 18446744073709551616 at width
  simp [countPrefix,countFrame,entry,MirFrame14.args,MirFrame14.install,MirFrame14.put,
    MirFrame14.empty,init,fetch,copyable,adm,loaded,width]

/-- The optimized aggregate's owner operand is consumed at this terminal
instruction. The word was borrowed only within countPrefix. -/
def terminal (word : Region) (f : Locals) : Option (Region × Locals) := do
  let .owner p ← f 1 | none
  if !decide (admitted word p) then none else
    let (.relationOwned rel,g) ← fetch copyable f (.move 7) | none
    let (.count n,g) ← fetch copyable g (.copy 3) | none
    let g ← init (put g 1 none) 0 (.witness ⟨transfer word,rel,n⟩)
    return (retire word,g)

def relationCall (h : Heap) (word source target : Region) (f : Locals) :
    Option (Heap × Locals) := do
  let (.relation rel,g) ← fetch copyable f (.copy 2) | none
  let (heap,owned) ← copyInto h word source target rel
  let g ← init g 7 (.relationOwned owned)
  return (heap,g)

theorem relation_call_exact {h g : Heap} {word source target : Region}
    {f : Locals} {p : Pointer}
    (argument : f 2 = some (.relation p)) (vacantResult : f 7 = none)
    (copied : copyInto h word source target p = some (g,filled source target)) :
    relationCall h word source target f =
      some (g,put f 7 (some (.relationOwned (filled source target)))) := by
  simp [relationCall,fetch,argument,copyable,copied,init,vacantResult]

def body (h : Heap) (word source target : Region) (f : Locals) :
    Option (Heap × Region × Locals) := do
  let g ← countPrefix h word f
  let (heap,g) ← relationCall h word source target g
  let (dead,out) ← terminal word g
  return (heap,dead,out)

def witnessFrame (p rel : Pointer) (result : Witness) : Locals :=
  put (put (put (put (countFrame p rel result.count) 7 (some (.relationOwned result.relation)))
    7 none) 1 none) 0 (some (.witness result))

theorem result_locals (p rel : Pointer) (result : Witness) :
    let f := witnessFrame p rel result
    f 0 = some (.witness result) ∧ f 1 = none ∧ f 4 = none ∧ f 6 = none ∧ f 7 = none := by
  simp [witnessFrame,countFrame]

theorem body_exact {h : Heap} {word source target : Region} {p rel : Pointer}
    {s r : String} (wordRead : load h word p = some s)
    (relationRead : load h source rel = some r) (ready : copyOK h word source target) :
    ∃ g, let n : Usize := ⟨s.toList.length,load_width wordRead⟩
         let result : Witness := ⟨transfer word,filled source target,n⟩
         body h word source target (entry p rel) =
           some (g,retire word,witnessFrame p rel result) ∧
         load g result.word (pointer result.word) = some s ∧
         load g result.relation (pointer result.relation) = some r ∧
         load g source rel = some r ∧
         ∀ q, q < target.address ∨ target.address + source.length ≤ q → g q = h q := by
  obtain ⟨g,copied,relOwned⟩ := copy_exact ready relationRead
  have adm := (load_spec wordRead).1
  have wordAfter := copy_preserves_load copied ready.2.2.2.2.2.1 wordRead
  have srcAfter := copy_preserves_load copied ready.2.2.2.2.2.2.1 relationRead
  rw [adm.2.2] at wordAfter
  refine ⟨g,?_,transfer_load wordAfter,relOwned,srcAfter,copy_frame copied⟩
  have converted := relation_call_exact (f := countFrame p rel ⟨s.toList.length,load_width wordRead⟩)
    (by simp [countFrame,entry,MirFrame14.args,MirFrame14.install,MirFrame14.put])
    (by simp [countFrame,entry,MirFrame14.args,MirFrame14.install,MirFrame14.put]) copied
  rw [body,count_prefix_exact wordRead]
  change (relationCall h word source target (countFrame p rel ⟨s.toList.length,load_width wordRead⟩)).bind _ = _
  rw [converted]
  simp [countFrame,witnessFrame,entry,MirFrame14.args,
    MirFrame14.install,MirFrame14.put,MirFrame14.empty,init,fetch,copyable,terminal,adm]

theorem owner_not_copyable (word rel : Pointer) :
    fetch copyable (entry word rel) (.copy 1) = none := by
  simp [entry,MirFrame14.args,MirFrame14.install,MirFrame14.put,fetch,copyable]

theorem body_retired_refused (h : Heap) (word source target : Region) (f : Locals) :
    body h (retire word) source target f = none := by
  unfold body countPrefix
  cases f 1 with
  | none => simp
  | some v => cases v <;> simp [admitted,retire]

def closure (h : Heap) (word constant target : Region) (p : Pointer) (f : Locals) :
    Option (Heap × Region × Locals) := do
  let .owner receiver ← f 2 | none
  let relation ← load h constant p
  if relation != "in_language" then none else
    let (g,dead,k) ← body h word constant target (entry receiver p)
    let .witness result ← k 0 | none
    let out ← init (put f 2 none) 0 (.witness result)
    return (g,dead,out)

theorem closure_exact {h : Heap} {word constant target : Region} {p rel : Pointer}
    {f : Locals} {s : String} (wordRead : load h word p = some s)
    (relationRead : load h constant rel = some "in_language") (ready : copyOK h word constant target)
    (receiver : f 2 = some (.owner p)) (vacantResult : f 0 = none) :
    ∃ g, let n : Usize := ⟨s.toList.length,load_width wordRead⟩
         let result : Witness := ⟨transfer word,filled constant target,n⟩
         closure h word constant target rel f =
           some (g,retire word,put (put f 2 none) 0 (some (.witness result))) ∧
         load g result.word (pointer result.word) = some s ∧
         load g result.relation (pointer result.relation) = some "in_language" ∧
         load g constant rel = some "in_language" ∧
         ∀ q, q < target.address ∨ target.address + constant.length ≤ q → g q = h q := by
  obtain ⟨g,run,wordAfter,relationAfter,constantAfter,frame⟩ :=
    body_exact wordRead relationRead ready
  refine ⟨g,?_,wordAfter,relationAfter,constantAfter,frame⟩
  simp [closure,receiver,relationRead,run,witnessFrame,init,vacantResult]

theorem closure_retired_refused (h : Heap) (word constant target : Region)
    (p : Pointer) (f : Locals) : closure h (retire word) constant target p f = none := by
  unfold closure
  cases f 2 with
  | none => rfl
  | some v =>
    cases v <;> simp [body_retired_refused]

def logicalMemory (word : Region) (next : Nat) (s : String) : MirWitnessReturn14.Memory :=
  ⟨word.owner,word.epoch,next,some s,[]⟩

def projectInput (h : Heap) (word : Region) (p : Pointer) (next : Nat) :
    Option MirWitnessReturn14.Memory :=
  (load h word p).map (logicalMemory word next)

def projectWitness (h : Heap) (w : Witness) : Option MirWitnessReturn14.Witness := do
  let s ← load h w.word (pointer w.word)
  let r ← load h w.relation (pointer w.relation)
  return ⟨s,r,w.count,w.word.owner,w.word.epoch-1⟩

def projectReturn (next : Nat) (out : Heap × Region × Locals) :
    Option (MirWitnessReturn14.Memory × MirWitnessReturn14.Value) := do
  let (h,dead,f) := out
  if dead.live then none else
    let .witness result ← f 0 | none
    let w ← projectWitness h result
    return (⟨dead.owner,dead.epoch,next+1,none,[]⟩,.witness w)

def logicalBody (h : Heap) (word source : Region) (p rel : Pointer) (next : Nat) :
    Option (MirWitnessReturn14.Memory × MirWitnessReturn14.Value) := do
  let c ← projectInput h word p next
  let r ← load h source rel
  MirWitnessReturn14.exec c (MirWitnessReturn14.entry c r)

theorem body_refines {h : Heap} {word source target : Region} {p rel : Pointer}
    {s r : String} (next : Nat) (wordRead : load h word p = some s)
    (relationRead : load h source rel = some r) (ready : copyOK h word source target) :
    (body h word source target (entry p rel)).bind (projectReturn next) =
      logicalBody h word source p rel next := by
  obtain ⟨g,run,wordAfter,relationAfter,_,_⟩ := body_exact wordRead relationRead ready
  let c := logicalMemory word next s
  have logical := MirWitnessReturn14.body_exact c s r rfl rfl (load_width wordRead)
  rw [run]
  simp only [logicalBody,projectInput,wordRead,Option.map_some,Option.bind_some,relationRead]
  change _ = MirWitnessReturn14.exec c (MirWitnessReturn14.entry c r)
  rw [MirWitnessReturn14.exec,logical]
  simp [projectReturn,projectWitness,wordAfter,relationAfter,witnessFrame,retire,
    MirWitnessReturn14.finished,MirWitnessReturn14.witnessFrame,logicalMemory,c]
  simp [transfer]

def logicalClosure (h : Heap) (word : Region) (p : Pointer) (next : Nat) :
    Option (MirWitnessReturn14.Memory × MirWitnessReturn14.Value) := do
  let c ← projectInput h word p next
  let frame := put MirFrame14.empty 2 (some (.owner c.owner c.epoch))
  let (dead,out) ← MirWitnessReturn14.closure c frame
  let v ← out 0
  return (dead,v)

theorem closure_refines {h : Heap} {word constant target : Region} {p rel : Pointer}
    {f : Locals} {s : String} (next : Nat) (wordRead : load h word p = some s)
    (relationRead : load h constant rel = some "in_language") (ready : copyOK h word constant target)
    (receiver : f 2 = some (.owner p)) (vacantResult : f 0 = none) :
    (closure h word constant target rel f).bind (projectReturn next) =
      logicalClosure h word p next := by
  obtain ⟨g,run,wordAfter,relationAfter,_,_⟩ :=
    closure_exact wordRead relationRead ready receiver vacantResult
  let c := logicalMemory word next s
  let frame := put MirFrame14.empty 2 (some (MirWitnessReturn14.Value.owner c.owner c.epoch))
  have logical := MirWitnessReturn14.closure_exact c frame s rfl rfl (load_width wordRead)
    (by simp [frame]) (by simp [frame])
  rw [run]
  simp only [logicalClosure,projectInput,wordRead,Option.map_some,Option.bind_some]
  change _ = (MirWitnessReturn14.closure c frame).bind _
  rw [logical]
  simp [projectReturn,projectWitness,wordAfter,relationAfter,retire,
    MirWitnessReturn14.finished,logicalMemory,c]
  simp [transfer]

open MirCursorAdmission14 (BoundTemplate)

theorem body_execution {rows : List String} (im : MirWitnessReturn14.Image rows)
    {h : Heap} {word source target : Region} {p rel : Pointer} {s r : String} (next : Nat)
    (wordRead : load h word p = some s) (relationRead : load h source rel = some r)
    (ready : copyOK h word source target) :
    BoundTemplate rows MirWitnessReturn14.witnessTemplate ∧
    (body h word source target (entry p rel)).bind (projectReturn next) =
      logicalBody h word source p rel next := by
  exact ⟨im.bound _ (by simp [MirWitnessReturn14.templates]),
    body_refines next wordRead relationRead ready⟩

theorem closure_execution {rows : List String} (im : MirWitnessReturn14.Image rows)
    {h : Heap} {word constant target : Region} {p rel : Pointer} {f : Locals} {s : String}
    (next : Nat) (wordRead : load h word p = some s)
    (relationRead : load h constant rel = some "in_language") (ready : copyOK h word constant target)
    (receiver : f 2 = some (.owner p)) (vacantResult : f 0 = none) :
    BoundTemplate rows MirWitnessReturn14.witnessTemplate ∧
    BoundTemplate rows MirWitnessReturn14.closureTemplate ∧
    rows[64024]? = some MirWitnessReturn14.constantLine ∧
    (closure h word constant target rel f).bind (projectReturn next) =
      logicalClosure h word p next := by
  exact ⟨im.bound _ (by simp [MirWitnessReturn14.templates]),
    im.bound _ (by simp [MirWitnessReturn14.templates]),im.constantChecked,
    closure_refines next wordRead relationRead ready receiver vacantResult⟩

end RegexRel.SourceMatch.Trust.NativeWitness14
