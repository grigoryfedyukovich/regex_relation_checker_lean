module

public import RegexRel.RelationEvidence.Wire

/-! Unique decoding of version 1 at the raw byte boundary.
The prefix lemmas quantify over arbitrary suffix bytes. They do not
assume compatible trusted headers, successful execution or even valid
search records. Only an entire file can frame a list of records. -/

@[expose] public section
namespace RegexRel.RelationEvidence.WireBoundary

open Wire
open Schema (Header GraphBinding)
open RustSearchMachine (Query ProductQuery)
open RustSearchDriver (Report)
open RelationModel (Request)
open RustNfaArena (State Nfa Transition)

def Prefix {α : Type} (code : α → Bytes) : Prop :=
  ∀ ⦃a b : α⦄ ⦃s t : Bytes⦄, code a ++ s = code b ++ t → a = b ∧ s = t

theorem Prefix.split {α : Type} {code : α → Bytes} (p : Prefix code)
    {a b : α} {s t : Bytes} :
    code a ++ s = code b ++ t ↔ a = b ∧ s = t :=
  ⟨fun h => p h, by rintro ⟨rfl,rfl⟩; rfl⟩

theorem Prefix.injective {α : Type} {code : α → Bytes} (p : Prefix code) :
    Function.Injective code := by
  intro a b h
  exact (p (s := []) (t := []) (by rw [h])).1

theorem Prefix.lift {α β : Type} {code : α → Bytes} (p : Prefix code)
    {f : β → α} (inj : Function.Injective f) : Prefix (fun x => code (f x)) := by
  intro a b s t h
  exact ⟨inj (p h).1,(p h).2⟩

theorem text_injective : Function.Injective text := by
  intro a b h
  apply String.toByteArray_inj.mp
  have eq : a.toByteArray.data = b.toByteArray.data := Array.toList_inj.mp h
  generalize a.toByteArray = x at *
  generalize b.toByteArray = y at *
  cases x; cases y; exact congrArg ByteArray.mk eq

theorem text_append (s t : String) : text (s ++ t) = text s ++ text t := by
  simp [text, String.toByteArray_append]

theorem small_no_space : ∀ n : Fin 10, (32 : UInt8) ∉ text n.val.repr := by
  intro n
  rw [Nat.repr_of_lt n.isLt]
  have digit : n.val.digitChar.val.toNat = 48 + n.val := Nat.toNat_digitChar_of_lt_ten n.isLt
  have single : n.val.digitChar.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr (by change n.val.digitChar.val.toNat ≤ 127; omega)
  rw [text,String.toUTF8_eq_toByteArray,String.toByteArray_singleton,List.utf8Encode_singleton,
    String.utf8EncodeChar_eq_singleton single]
  change (32 : UInt8) ∉ [n.val.digitChar.val.toUInt8]
  simp only [List.mem_singleton]
  intro eq
  have same := congrArg UInt8.toNat eq
  rw [UInt32.toNat_toUInt8,digit] at same
  change 32 = (48 + n.val) % 256 at same
  omega

theorem no_space (n : Nat) : (32 : UInt8) ∉ text n.repr := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 10
    · exact small_no_space ⟨n,small⟩
    · rw [Nat.repr_eq_repr_append_repr (by omega),text_append]
      exact fun h => (List.mem_append.mp h).elim (ih _ (by omega))
        (small_no_space ⟨n % 10,by omega⟩)

theorem separate {a b s t : Bytes} (x : (32 : UInt8) ∉ a) (y : (32 : UInt8) ∉ b)
    (h : a ++ (32 :: s) = b ++ (32 :: t)) : a = b ∧ s = t := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons d b => exact (y (List.mem_cons.mpr (.inl (List.cons.inj h).1))).elim
  | cons c a ih =>
    cases b with
    | nil => exact (x (List.mem_cons.mpr (.inl (List.cons.inj h).1.symm))).elim
    | cons d b =>
      obtain ⟨rfl,tail⟩ := List.cons.inj h
      obtain ⟨rfl,rfl⟩ := ih (fun m => x (List.mem_cons_of_mem _ m))
        (fun m => y (List.mem_cons_of_mem _ m)) tail
      exact ⟨rfl,rfl⟩

theorem nat_bytes (n : Nat) (s : Bytes) : nat n ++ s = text n.repr ++ (32 :: s) := by
  rw [nat,Nat.toString_eq_repr,text_append,List.append_assoc]
  rfl

theorem nat_prefix : Prefix nat := by
  intro a b s t h
  rw [nat_bytes,nat_bytes b] at h
  obtain ⟨numbers,tails⟩ := separate (no_space a) (no_space b) h
  have digits := congrArg String.toList (text_injective numbers)
  rw [Nat.toList_repr,Nat.toList_repr] at digits
  have eq := congrArg (fun ds => Nat.ofDigitChars 10 ds 0) digits
  simp only [Nat.ofDigitChars_ten_toDigits] at eq
  exact ⟨eq,tails⟩

theorem Prefix.block {α : Type} {code : α → Bytes} (p : Prefix code)
    {xs ys : List α} {s t : Bytes} (n : xs.length = ys.length)
    (h : xs.flatMap code ++ s = ys.flatMap code ++ t) : xs = ys ∧ s = t := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,h⟩
    | cons => cases n
  | cons x xs ih =>
    cases ys with
    | nil => cases n
    | cons y ys =>
      simp only [List.flatMap_cons,List.append_assoc] at h
      obtain ⟨rfl,tail⟩ := p h
      obtain ⟨rfl,rfl⟩ := ih (Nat.succ.inj n) tail
      exact ⟨rfl,rfl⟩

theorem Prefix.counted {α : Type} {code : α → Bytes} (p : Prefix code) :
    Prefix (many code) := by
  intro xs ys s t h
  simp only [many,List.append_assoc,nat_prefix.split] at h
  exact p.block h.1 h.2

theorem Prefix.tagged {α : Type} {code : α → Bytes} (p : Prefix code) :
    Prefix (optional code) := by
  intro a b s t h
  cases a <;> cases b <;>
    simp [Wire.optional,List.append_assoc,nat_prefix.split,p.split] at h ⊢ <;> exact h

theorem string_prefix : Prefix string :=
  Prefix.lift (Prefix.counted (nat_prefix.lift (f := UInt8.toNat) (fun _ _ => UInt8.toNat_inj.mp))) text_injective

def interval (r : Interval) := nat r.lo ++ nat r.hi

theorem interval_prefix : Prefix interval := by
  rintro ⟨a,b⟩ ⟨c,d⟩ s t h
  simpa [interval,List.append_assoc,nat_prefix.split,and_assoc] using h

def transition (t : Transition) := nat t.target ++ many interval t.label.val

theorem transition_prefix : Prefix transition := by
  rintro ⟨a,x⟩ ⟨b,y⟩ s t h
  simp only [transition,List.append_assoc,nat_prefix.split,interval_prefix.counted.split] at h
  obtain ⟨rfl,ab,rfl⟩ := h
  exact ⟨by rw [Subtype.ext ab],rfl⟩

def stateBytes (s : State) := many nat s.epsilon ++ many transition s.transitions

theorem state_prefix : Prefix stateBytes := by
  rintro ⟨a,b⟩ ⟨c,d⟩ s t h
  simp only [stateBytes,List.append_assoc,nat_prefix.counted.split,transition_prefix.counted.split] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨rfl,rfl⟩

theorem graph_prefix : Prefix graph := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ s t h
  change (nat b ++ nat c ++ many stateBytes a) ++ s =
    (nat e ++ nat f ++ many stateBytes d) ++ t at h
  simp only [List.append_assoc,nat_prefix.split,state_prefix.counted.split] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  exact ⟨rfl,rfl⟩

def command : Request → Bytes
  | .empty s => nat 0 ++ string s
  | .pair k l r => kind k ++ string l ++ string r

def binding : GraphBinding → Bytes
  | .unary g => nat 0 ++ graph g
  | .product k l r => kind k ++ graph l ++ graph r

theorem command_prefix : Prefix command := by
  intro x y s t h
  rcases x with a|⟨(_|_|_),l,r⟩ <;> rcases y with b|⟨(_|_|_),m,n⟩
  all_goals simp [command,kind,List.append_assoc,nat_prefix.split,string_prefix.split,and_assoc] at h ⊢
  all_goals exact h

theorem binding_prefix : Prefix binding := by
  intro x y s t h
  rcases x with a|⟨(_|_|_),l,r⟩ <;> rcases y with b|⟨(_|_|_),m,n⟩
  all_goals simp [binding,kind,List.append_assoc,nat_prefix.split,graph_prefix.split,and_assoc] at h ⊢
  all_goals exact h

def alphabetIndex (a : Alphabet) : Nat := if a = .ascii then 0 else 1

theorem alphabet_injective : Function.Injective alphabetIndex := by
  intro a b
  cases a <;> cases b <;> decide

theorem flag_injective : Function.Injective Bool.toNat := by
  intro a b
  cases a <;> cases b <;> decide

theorem header_prefix : Prefix header := by
  intro a b s t h
  let fields := fun h : Header =>
    nat h.version ++ command h.request ++ nat h.grammar.revision ++
    nat (alphabetIndex h.grammar.alphabet) ++ nat h.grammar.dotMatchesNewline.toNat ++
    nat h.grammar.maxRepeat ++ nat h.grammar.wordMax ++ binding h.graphs ++
    string h.pins.source ++ string h.pins.libraryMir ++ string h.pins.cliMir ++
    nat h.cap ++ nat h.deadline
  change fields a ++ s = fields b ++ t at h
  simp only [fields,List.append_assoc,nat_prefix.split,command_prefix.split,
    binding_prefix.split,string_prefix.split] at h
  obtain ⟨v,r,g,alphabet,dot,m,w,graphs,src,lib,cli,cap,deadline,tail⟩ := h
  have x := alphabet_injective alphabet
  have y := flag_injective dot
  refine ⟨?_,tail⟩
  rcases a with ⟨_,_,⟨_,_,_,_,_⟩,_,⟨_,_,_⟩,_,_⟩
  rcases b with ⟨_,_,⟨_,_,_,_,_⟩,_,⟨_,_,_⟩,_,_⟩
  simp only [Header.mk.injEq,Schema.Grammar.mk.injEq,Schema.PinBinding.mk.injEq]
  exact ⟨v,r,⟨g,x,y,m,w⟩,graphs,⟨src,lib,cli⟩,cap,deadline⟩

theorem scalar_prefix : Prefix (fun c : Scalar => nat c.val) :=
  nat_prefix.lift (f := fun c : Scalar => c.val) (fun _ _ => Subtype.ext)

theorem word_prefix : Prefix word := scalar_prefix.counted

theorem direction_prefix : Prefix direction := by
  intro a b s t h
  cases a <;> cases b <;> simp [direction,nat_prefix.split] at h ⊢ <;> exact h

theorem phase_prefix : Prefix phase := by
  intro a b s t h
  cases a <;> cases b <;>
    simp [phase,List.append_assoc,nat_prefix.split,word_prefix.split,
      direction_prefix.tagged.split,and_assoc] at h ⊢ <;> exact h

theorem key_prefix : Prefix key := nat_prefix.counted.counted

def parentEdge (e : Nat × Scalar) := nat e.1 ++ nat e.2.val
def nodeBytes (n : KeyData × Option (Nat × Scalar)) := key n.1 ++ Wire.optional parentEdge n.2

theorem edge_prefix : Prefix parentEdge := by
  rintro ⟨a,u⟩ ⟨b,v⟩ s t h
  simp only [parentEdge,List.append_assoc,nat_prefix.split] at h
  obtain ⟨rfl,uv,rfl⟩ := h
  exact ⟨by rw [Subtype.ext uv],rfl⟩

theorem node_prefix : Prefix nodeBytes := by
  rintro ⟨a,u⟩ ⟨b,v⟩ s t h
  simp only [nodeBytes,List.append_assoc,key_prefix.split,edge_prefix.tagged.split] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨rfl,rfl⟩

theorem row_prefix : Prefix row := by
  intro a b s t h
  let fields := fun r : Row =>
    phase r.phase ++ nat r.generated ++ nat r.index ++ Wire.optional nat r.elapsed ++
      many nat r.queue ++ many nodeBytes r.nodes ++ many key r.visited
  change fields a ++ s = fields b ++ t at h
  simp only [fields,List.append_assoc,phase_prefix.split,nat_prefix.split,
    nat_prefix.tagged.split,nat_prefix.counted.split,node_prefix.counted.split,
    key_prefix.counted.split] at h
  cases a; cases b
  simp only [Row.mk.injEq,and_assoc]
  exact h

theorem nat_cost (n : Nat) : 2 ≤ (nat n).length := by
  have nonempty : text n.repr ≠ [] := fun h =>
    Nat.repr_ne_empty (text_injective (a₂ := "") h)
  have size := List.length_pos_iff.mpr nonempty
  have eq := nat_bytes n []
  rw [List.append_nil] at eq
  rw [eq,List.length_append]
  change 2 ≤ _ + 1
  omega

theorem many_cost {α : Type} (code : α → Bytes) (xs : List α) :
    2 ≤ (many code xs).length := by
  rw [many,List.length_append]
  exact Nat.le_trans (nat_cost _) (Nat.le_add_right ..)

theorem optional_cost {α : Type} (code : α → Bytes) (x : Option α) :
    2 ≤ (Wire.optional code x).length := by
  cases x with
  | none => exact nat_cost 0
  | some a =>
    rw [Wire.optional,List.length_append]
    exact Nat.le_trans (nat_cost _) (Nat.le_add_right ..)

theorem phase_cost (p : Phase) : 2 ≤ (phase p).length := by
  cases p <;> simp only [phase,List.length_append] <;>
    repeat' first | exact nat_cost _ | apply Nat.le_trans _ (Nat.le_add_right ..)

/-- At least seven decimal tokens per row, including the three list
lengths. The bound holds before all semantic checks. -/
theorem row_cost (r : Row) : 14 ≤ (row r).length := by
  change 14 ≤ (phase r.phase ++ nat r.generated ++ nat r.index ++ Wire.optional nat r.elapsed ++
    many nat r.queue ++ many nodeBytes r.nodes ++ many key r.visited).length
  simp only [List.length_append]
  have := phase_cost r.phase
  have := nat_cost r.generated
  have := nat_cost r.index
  have := optional_cost nat r.elapsed
  have := many_cost nat r.queue
  have := many_cost nodeBytes r.nodes
  have := many_cost key r.visited
  omega

theorem records_cost (xs : List Row) : 14 * xs.length ≤ (xs.flatMap row).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have := row_cost x
    omega

theorem measured_cost (h : Header) (xs : List Row) :
    (header h).length + 14 * xs.length ≤ measured h xs := by
  rw [measured,encode,List.length_append]
  exact Nat.add_le_add_left (records_cost xs) _

theorem no_empty_records {xs : List Row} (h : xs.flatMap row = []) : xs = [] := by
  have cost := records_cost xs
  rw [h,List.length_nil] at cost
  exact List.length_eq_zero_iff.mp (by omega)

/-- There is no trusted row count in this implication. -/
theorem records_injective : Function.Injective (fun xs : List Row => xs.flatMap row) := by
  intro xs ys eq
  induction xs generalizing ys with
  | nil => exact (no_empty_records eq.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact no_empty_records eq
    | cons y ys =>
      obtain ⟨rfl,same⟩ := row_prefix eq
      exact congrArg (List.cons x) (ih same)

theorem encode_inj {a b : Header} {xs ys : List Row} :
    encode a xs = encode b ys ↔ a = b ∧ xs = ys := by
  constructor
  · intro h
    obtain ⟨same,rows⟩ := header_prefix h
    exact ⟨same,records_injective rows⟩
  · rintro ⟨rfl,rfl⟩; rfl

def pack (h : Header) (xs : List Row) : ByteArray := ⟨(encode h xs).toArray⟩

theorem pack_exact (h : Header) (xs : List Row) :
    (pack h xs).data.toList = encode h xs := by simp [pack]

theorem pack_size (h : Header) (xs : List Row) :
    (pack h xs).size = measured h xs := by simp [pack,measured,ByteArray.size]

theorem pack_inj {a b : Header} {xs ys : List Row} :
    pack a xs = pack b ys ↔ a = b ∧ xs = ys := by
  constructor
  · intro h
    apply encode_inj.mp
    rw [← pack_exact,← pack_exact b,h]
  · rintro ⟨rfl,rfl⟩; rfl

variable {q q' : Query} {ctx other : Context} {i : Input q} {j : Input q'}
  {file extra : ByteArray} {result : Report q} {answer : Report q'}
  {h : Header} {xs : List Row}

theorem bytes_injective : Function.Injective (fun b : ByteArray => b.data.toList) := by
  intro a b eq
  cases a; cases b
  exact congrArg ByteArray.mk (Array.toList_inj.mp eq)

theorem raw_iff :
    readFile ctx i file = some result ↔
      file.size ≤ ctx.limits.bytes ∧ ∃ rows, rows.length ≤ ctx.limits.records ∧
        file = pack (expected ctx i).header rows ∧ check i rows = some result := by
  rw [file_exact]
  constructor
  · rintro ⟨bound,rows,count,encoded,checked⟩
    exact ⟨bound,rows,count,bytes_injective (encoded.trans (pack_exact ..).symm),checked⟩
  · rintro ⟨bound,rows,count,rfl,checked⟩
    exact ⟨bound,rows,count,pack_exact ..,checked⟩

/-- A producer can supply any header and any rows. The existing byte
reader verifies those exact fields against the external trust anchor and
the local step checker. No equality of the producer's context is assumed. -/
theorem encoded_iff :
    readFile ctx i (pack h xs) = some result ↔
      h = (expected ctx i).header ∧ measured h xs ≤ ctx.limits.bytes ∧
      xs.length ≤ ctx.limits.records ∧ check i xs = some result := by
  rw [raw_iff,pack_size]
  constructor
  · rintro ⟨bytes,rows,bound,eq,checked⟩
    obtain ⟨headerEq,rfl⟩ := pack_inj.mp eq
    exact ⟨headerEq,bytes,bound,checked⟩
  · rintro ⟨rfl,bytes,count,checked⟩
    exact ⟨bytes,xs,count,rfl,checked⟩

theorem changed_header (changed : h ≠ (expected ctx i).header) :
    readFile ctx i (pack h xs) = none := by
  cases e : readFile ctx i (pack h xs) with
  | none => rfl
  | some r => exact (changed (encoded_iff.mp e).1).elim

theorem cross_context (a : readFile ctx i file = some result)
    (b : readFile other j file = some answer) :
    (expected ctx i).header = (expected other j).header := by
  obtain ⟨_,_,_,rfl,_⟩ := raw_iff.mp a
  exact (encoded_iff.mp b).1

theorem bindings (a : readFile ctx i file = some result)
    (b : readFile other j file = some answer) :
    ctx.request = other.request ∧ ctx.grammarRevision = other.grammarRevision ∧
    ctx.policy = other.policy ∧ q = q' ∧ ctx.pins = other.pins ∧
    i.cap = j.cap ∧ i.deadline = j.deadline := by
  obtain ⟨_,request,grammar,graphs,pins,cap,deadline⟩ := Header.mk.inj (cross_context a b)
  have policy := congrArg Schema.Grammar.toPolicy grammar
  rw [Schema.Grammar.policy_roundtrip,Schema.Grammar.policy_roundtrip] at policy
  exact ⟨request,congrArg Schema.Grammar.revision grammar,policy,
    GraphBinding.ofQuery_injective graphs,pins,cap,deadline⟩

theorem accepted_cost (ok : readFile ctx i file = some result) :
    ∃ rows, file = pack (expected ctx i).header rows ∧ check i rows = some result ∧
      (header (expected ctx i).header).length + 14 * rows.length ≤ file.size ∧
      rows.length ≤ ctx.limits.records ∧ file.size ≤ ctx.limits.bytes := by
  obtain ⟨limit,rows,bound,rfl,checked⟩ := raw_iff.mp ok
  exact ⟨rows,rfl,checked,by rw [pack_size]; exact measured_cost ..,bound,limit⟩

theorem file_unique (ok : readFile ctx i file = some result)
    {r : Report q} (ok' : readFile ctx i extra = some r) : file = extra ∧ result = r := by
  obtain ⟨_,xs,_,rfl,checked⟩ := raw_iff.mp ok
  obtain ⟨_,ys,_,rfl,also⟩ := raw_iff.mp ok'
  have same := Option.some.inj ((check_sound checked).2.2.symm.trans (check_sound also).2.2)
  subst ys
  exact ⟨rfl,Option.some.inj (checked.symm.trans also)⟩

/-- Every byte alteration of an accepted file, including padding and
noncanonical number spellings, is refused for the same trusted input. -/
theorem changed_bytes (ok : readFile ctx i file = some result)
    (diff : extra ≠ file) : readFile ctx i extra = none := by
  cases otherFile : readFile ctx i extra with
  | none => rfl
  | some r => exact (diff (file_unique otherFile ok).1).elim

theorem trailing (ok : readFile ctx i file = some result) (nonempty : 0 < extra.size) :
    readFile ctx i (file ++ extra) = none := by
  apply changed_bytes ok
  intro eq
  have size := congrArg ByteArray.size eq
  rw [ByteArray.size_append] at size
  omega

theorem mutated_rows (ok : readFile ctx i (pack h xs) = some result)
    {ys : List Row} (diff : ys ≠ xs) : readFile ctx i (pack h ys) = none :=
  changed_bytes ok (fun same => diff (pack_inj.mp same).2)

theorem epsilon_distinct {tag tag' : Option RustSearchFound.RelationTag}
    {c : Scalar} {cs : List Scalar} :
    phase (.found [] tag) ≠ phase .exhausted ∧
    phase (.found [] tag) ≠ phase (.found (c :: cs) tag') := by
  constructor <;> intro eq <;> cases phase_prefix.injective eq

/-- A tighter reader bounds the number of record iterations by the
actual file length, even with a very large trusted record allowance. -/
def clamp (ctx : Context) (file : ByteArray) : Context :=
  {ctx with limits.records := min ctx.limits.records (file.size / 14)}

def bounded (ctx : Context) (i : Input q) (file : ByteArray) : Option (Report q) :=
  readFile (clamp ctx file) i file

theorem bounded_eq (ctx : Context) (i : Input q) (file : ByteArray) :
    bounded ctx i file = readFile ctx i file := by
  apply Option.ext
  intro r
  unfold bounded
  constructor
  · intro h
    obtain ⟨bytes,rows,count,eq,ok⟩ := raw_iff.mp h
    exact raw_iff.mpr ⟨bytes,rows,(le_min_iff.mp count).1,eq,ok⟩
  · intro h
    obtain ⟨rows,encoded,ok,used,count,bytes⟩ := accepted_cost h
    exact raw_iff.mpr ⟨bytes,rows,le_min count (by omega),encoded,ok⟩

theorem bounded_rejects_oversize (size : ctx.limits.bytes < file.size) :
    bounded ctx i file = none := by
  rw [bounded_eq,readFile,ite_eq_right (Nat.not_le.mpr size)]

theorem bounded_steps (ctx : Context) (file : ByteArray) :
    14 * (clamp ctx file).limits.records ≤ file.size ∧
      (clamp ctx file).limits.records ≤ ctx.limits.records := by
  simp only [clamp]
  omega

/-- Compare with the structured verifier using actual lengths. The
context's abstract byte-size function cannot influence this equivalence. -/
def measuredEnvelope (h : Header) (xs : List Row) : Schema.Envelope (List Row) :=
  ⟨h,xs,(pack h xs).size,xs.length,ByteArray.empty⟩

theorem schema_iff :
    bounded ctx i (pack h xs) = some result ↔
    checkBound {ctx with byteSize := measured} i (measuredEnvelope h xs) = some result := by
  rw [bounded_eq,encoded_iff,bound_exact]
  simp only [Schema.Bound,measuredEnvelope,pack_size,expected]
  constructor
  · rintro ⟨rfl,bytes,count,checked⟩
    exact ⟨⟨rfl,rfl,rfl,bytes,trivial,count,rfl⟩,checked⟩
  · rintro ⟨⟨same,_,_,bytes,_,count,_⟩,checked⟩
    exact ⟨same,bytes,count,checked⟩

theorem raw_schema_iff :
    bounded ctx i file = some result ↔
      ∃ h xs, file = pack h xs ∧
        checkBound {ctx with byteSize := measured} i (measuredEnvelope h xs) = some result := by
  constructor
  · intro h
    have accepted := h
    rw [bounded_eq] at accepted
    obtain ⟨_,xs,_,rfl,_⟩ := raw_iff.mp accepted
    exact ⟨_,xs,rfl,schema_iff.mp h⟩
  · rintro ⟨_,_,rfl,checked⟩
    exact schema_iff.mpr checked

theorem verify_minimum {cursor : Cursor q} (ok : verify i xs cursor = some result) :
    2 ≤ xs.length := by
  rcases xs with _ | ⟨r,_ | ⟨s,rest⟩⟩
  · cases ok
  · rw [verify] at ok
    split at ok
    · cases step : next i cursor with
      | none => simp [step] at ok
      | some tag => cases tag <;> simp [step,verify] at ok
    · cases ok
  · simp

/-- A checked stream contains at least one step followed by a terminal.
Even an empty-word report cannot be the only record. -/
theorem minimum_size (ok : bounded ctx i file = some result) :
    2 ≤ ctx.limits.records ∧ (header (expected ctx i).header).length + 28 ≤ file.size := by
  rw [bounded_eq] at ok
  obtain ⟨xs,_,checked,bytes,count,_⟩ := accepted_cost ok
  unfold check at checked
  split at checked
  · obtain ⟨cur,_,proof⟩ := Option.bind_eq_some_iff.mp checked
    have := verify_minimum proof
    omega
  · cases checked

theorem bounded_iff_emitted (ok : check i xs = some result) :
    bounded ctx i file = some result ↔
      file = pack (expected ctx i).header xs ∧
        measured (expected ctx i).header xs ≤ ctx.limits.bytes ∧ xs.length ≤ ctx.limits.records := by
  rw [bounded_eq]
  constructor
  · intro h
    obtain ⟨limit,ys,count,rfl,checked⟩ := raw_iff.mp h
    have same := Option.some.inj ((check_sound ok).2.2.symm.trans (check_sound checked).2.2)
    subst ys
    rw [pack_size] at limit
    exact ⟨rfl,limit,count⟩
  · rintro ⟨rfl,limit,count⟩
    exact encoded_iff.mpr ⟨rfl,limit,count,ok⟩

theorem rejects_rebound (ok : bounded ctx i file = some result)
    (changed : (expected ctx i).header ≠ (expected other j).header) :
    bounded other j file = none := by
  rw [bounded_eq] at ok ⊢
  cases alt : readFile other j file with
  | none => rfl
  | some _ => exact (changed (cross_context ok alt)).elim

end RegexRel.RelationEvidence.WireBoundary
