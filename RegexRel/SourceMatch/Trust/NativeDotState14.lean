module

public import RegexRel.SourceMatch.Trust.NativeEarlyDot14

/-! Reconstruct both tracked owners and the caller frame from the local
dot execution. Other registry records may be present. The tracked set here
is the two actual operands, not every allocation reachable in a command. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDotState14
open NativeDomainOwners14
open NativeLoan14 (Place Pointer)
open NativeNormalize14 (registered view)
open NativeEarlyDot14 (start prepare deferred prepare_eq)
open NativeFrame14 (Stack setCell)
open NativeSetCall14 (Value)
open NativeSharedState14 (Valid readShared)

def pointer : Value → Option Pointer
  | .owned _ => none
  | .shared p => some p

theorem reserve_registry {s t p after} (good : NativeRegistry14.Valid s.owners)
    (ran : reserve s t = some (p,after)) : NativeRegistry14.Valid after.owners := by
  unfold reserve at ran
  split at ran
  · contradiction
  · simp only [Pure.pure,Bind.bind] at ran
    obtain ⟨⟨q,m⟩,a,h⟩ := Option.bind_eq_some_iff.mp ran
    cases h
    exact NativeRegistry14.allocate_valid good a

theorem make_registry {s layout mode keep made d}
    (good : NativeRegistry14.Valid s.owners)
    (ran : make s layout mode keep = some (made,d)) :
    NativeRegistry14.Valid made.owners := by
  unfold make at ran
  obtain ⟨⟨_,s1⟩,a,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,s2⟩,b,ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · obtain ⟨⟨_,_⟩,built,h⟩ := Option.bind_eq_some_iff.mp ran
    cases h
    unfold NativeConstants14.run at built
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
    split at built
    · obtain ⟨_,_,normalized⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,freed⟩ := NativeNormalize14.run_spec normalized
      exact NativeRegistry14.free_valid (reserve_registry (reserve_registry good a) b) freed
    · contradiction
  · contradiction

theorem words {s : State} {p xs} (read : s.read p = some xs) :
    ∃ r items, registered s.owners p = some r ∧
      NativeSet14.read s.bytes r (view p) = some items := by
  rw [State.read_words] at read
  obtain ⟨items,h,_⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨r,reg,dec⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨r,items,reg,dec⟩

theorem pair_heap {s : State} {d p xs ys} (good : NativeRegistry14.Valid s.owners)
    (left : s.read d = some xs) (right : s.read p = some ys)
    (apart : apartFrom s d p = true) :
    NativeHeapGuard14.Valid s.bytes s.owners [d,p] := by
  obtain ⟨a,u,ra,ru⟩ := words left
  obtain ⟨b,v,rb,rv⟩ := words right
  have sep : NativeDomain14.apart ⟨a,view d⟩ ⟨b,view p⟩ := by
    simpa [apartFrom,State.slot,ra,rb] using apart
  have ad : a.owner = d.id := (NativeSet14.read_spec ru).1.2.1
  have bp : b.owner = p.id := (NativeSet14.read_spec rv).1.2.1
  have dis : NativeNormalize14.separate d p a b :=
    ⟨by rw [← ad,← bp]; exact sep.1, sep.2⟩
  refine ⟨good,?_,?_⟩
  · intro q mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_,_,ra,ru⟩
    · exact ⟨_,_,rb,rv⟩
  · intro x hx y hy diff r t rx ry
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (diff rfl).elim
    · cases Option.some.inj (rx.symm.trans ra)
      cases Option.some.inj (ry.symm.trans rb)
      exact dis
    · cases Option.some.inj (rx.symm.trans rb)
      cases Option.some.inj (ry.symm.trans ra)
      exact NativeHeapGuard14.separate_symm dis
    · exact (diff rfl).elim

theorem newline_heap {s : State} {t d both p xs}
    (good : NativeRegistry14.Valid s.owners)
    (live : s.read d = some xs)
    (made : makeNewline s t d = some (both,p)) :
    NativeHeapGuard14.Valid both.bytes both.owners [d,p] := by
  obtain ⟨left,right⟩ := makeNewline_spec made live
  apply pair_heap _ left right
  all_goals
    unfold makeNewline at made
    split at made
    · obtain ⟨⟨q,temp⟩,issued,made⟩ := Option.bind_eq_some_iff.mp made
      dsimp only at made
      split at made
      · rename_i sep
        obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp made
        cases eq
        first | exact sep.1 | exact reserve_registry (after := temp) good issued
      · contradiction
    · contradiction

theorem seed {s : State} {d p} (heap : NativeHeapGuard14.Valid s.bytes s.owners [d,p]) :
    Valid pointer localFrame (setCell (start d) 9 (.initialized (.owned p)))
      s.bytes s.owners [d,p] := by
  have noPtr : ∀ k v q, setCell (start d) 9 (.initialized (.owned p)) k =
      .initialized v → pointer v = some q → False := by
    intro k v q hit recognized
    unfold start setCell at hit
    split at hit
    · cases hit; contradiction
    · split at hit
      · cases hit; contradiction
      · contradiction
  exact ⟨heap,fun _ _ _ _ h r => (noPtr _ _ _ h r).elim,
    fun _ _ _ _ h r => (noPtr _ _ _ h r).elim⟩

theorem issue {s : State} {f owner src dst places after g ptr}
    (good : Valid pointer localFrame f s.bytes s.owners places)
    (stored : ownedAt f src = some owner) (member : owner ∈ places)
    (ran : borrowLocalFrom s f src dst = some (after,g,ptr)) :
    Valid pointer localFrame g after.bytes after.owners places ∧
    g dst = .initialized (.shared ptr) ∧ ptr.place = owner ∧
    readShared after.bytes after.owners ptr = NativeNormalize14.read s.bytes s.owners owner := by
  unfold borrowLocalFrom at ran
  rw [stored] at ran
  simp only [Bind.bind,Option.bind_some] at ran
  obtain ⟨⟨l,m⟩,b,h⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨gf,i,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  have ok : NativeSharedState14.borrowInstall s.owners owner 10 localFrame f dst Value.shared =
      some (l,g,m) := by simp [NativeSharedState14.borrowInstall,b,i]
  simpa only [localFrame,Nat.zero_add] using
    NativeSharedState14.borrowInstall_preserves good member (show pointer (.shared l) = some l from rfl) ok

theorem prepared {s : State} {t d xs after f l p}
    (good : NativeRegistry14.Valid s.owners)
    (live : s.read d = some xs)
    (ran : prepare s t d = some (after,f,l,p)) :
    Valid pointer localFrame f after.bytes after.owners [d,p] ∧
    f 7 = .initialized (.shared l) ∧ l.place = d ∧
    ownedAt f 9 = some p ∧ after.read d = some xs ∧
    after.read p = some (RustCharsetPrimitives.singleton RustCharsetAlphabet.newline) := by
  rw [prepare_eq t live] at ran
  unfold deferred at ran
  obtain ⟨⟨both,q⟩,a,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨frame,o,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨st,ff,ptr⟩,b,h⟩ := Option.bind_eq_some_iff.mp ran
  cases h
  have heap := newline_heap good live a
  have eq := ownLocal_frame o
  subst frame
  have init := seed (s := both) heap
  obtain ⟨ok,cell,place,_⟩ := issue (s := both) init
    (show ownedAt (setCell (start d) 9 (.initialized (.owned p))) 3 = some d from rfl)
    (by simp) b
  obtain ⟨_,stored,kept,_⟩ := borrowLocalFrom_spec b
  obtain ⟨dl,nl⟩ := makeNewline_spec a live
  refine ⟨ok,cell,place,?_,(kept d).trans dl,(kept p).trans nl⟩
  rw [stored]
  rfl

/-- A concrete prefix ending immediately before the subtraction call at 29918. -/
def arguments (s : State) (layout : DomainStorage) (single : Storage) (mode : Alphabet) :
    Option (State × Stack Value × Pointer × Pointer) := do
  let (made,d) ← make s layout mode none
  let (both,frame,l,_) ← prepare made single d
  let (ready,args,r) ← borrowLocalFrom both frame 9 8
  return (ready,args,l,r)

theorem arguments_valid {s : State} {layout single mode ready args l r}
    (initial : NativeRegistry14.Valid s.owners)
    (ran : arguments s layout single mode = some (ready,args,l,r)) :
    Valid pointer localFrame args ready.bytes ready.owners [l.place,r.place] ∧
    args 7 = .initialized (.shared l) ∧ args 8 = .initialized (.shared r) ∧
    (readShared ready.bytes ready.owners l).map (List.map MirNormalization14.project) =
      some (RustCharsetPrimitives.alphabetIntervals mode) ∧
    (readShared ready.bytes ready.owners r).map (List.map MirNormalization14.project) =
      some (RustCharsetPrimitives.singleton RustCharsetAlphabet.newline) := by
  unfold arguments at ran
  obtain ⟨⟨made,d⟩,a,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨both,frame,left,p⟩,b,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨st,f,right⟩,c,h⟩ := Option.bind_eq_some_iff.mp ran
  cases h
  obtain ⟨valid,slot,identity,owned,domain,nl⟩ :=
    prepared (s := made) (make_registry initial a) (make_spec a).1 b
  obtain ⟨ok,cell,rightId,_⟩ := issue (s := both) valid owned (by simp) c
  obtain ⟨_,write,kept,_⟩ := borrowLocalFrom_spec c
  have slot7 : args 7 = .initialized (.shared l) := by rw [write]; exact slot
  have ll := ok.frame 7 (by decide) _ l slot7 rfl
  have rr := ok.frame 8 (by decide) _ r cell rfl
  refine ⟨by rw [identity,rightId]; exact ok,slot7,cell,?_,?_⟩
  · rw [NativeSharedState14.readShared_eq ll,identity,← State.read_words,kept]
    exact domain
  · rw [NativeSharedState14.readShared_eq rr,rightId,← State.read_words,kept]
    exact nl

theorem collect_arguments {s : State} {layout single mode ready args l r}
    (initial : NativeRegistry14.Valid s.owners)
    (ran : arguments s layout single mode = some (ready,args,l,r)) :
    ∃ frame, NativeFrame14.collect 10 localFrame NativeSetCall14.copyable args [.move 7,.copy 8] =
      some ([.shared l,.shared r],frame) ∧
      Valid pointer localFrame frame ready.bytes ready.owners [l.place,r.place] ∧
      frame 7 = .moved ∧ frame 8 = .initialized (.shared r) ∧ frame 9 = args 9 ∧
      NativeFrameGuard14.LiveShared ready.owners l ∧ NativeFrameGuard14.LiveShared ready.owners r := by
  obtain ⟨good,sl,sr,_⟩ := arguments_valid initial ran
  obtain ⟨frame,call,_,moved,copy,keep,ll,rr⟩ :=
    NativeFrameGuard14.dot_subtract_operands (base := 0) (capacity := 10)
      (copyable := NativeSetCall14.copyable) (by decide) good.frame sl sr
      (show pointer (.shared l) = some l from rfl) (show pointer (.shared r) = some r from rfl) rfl
  exact ⟨frame,call,(NativeSharedState14.collect_preserves good call).1,moved,copy,keep,ll,rr⟩

theorem call_registry {s : State} {site frame dest after final next}
    (initial : NativeRegistry14.Valid s.owners)
    (ran : callLocal site s frame dest = some (after,final,next)) :
    NativeRegistry14.Valid after.owners := by
  unfold callLocal at ran
  obtain ⟨⟨dst,mid⟩,a,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp ran
  cases h
  exact reserve_registry (after := mid) initial a

theorem release_registry {s : State} {ptr after}
    (initial : NativeRegistry14.Valid s.owners)
    (ran : releaseLocal s ptr = some after) :
    NativeRegistry14.Valid after.owners := by
  obtain ⟨m,h,eq⟩ := Option.map_eq_some_iff.mp ran
  cases eq
  exact NativeRegistry14.release_valid initial h

theorem drop_registry {s : State} {frame n keeps after final}
    (initial : NativeRegistry14.Valid s.owners)
    (ran : dropLocal s frame n keeps = some (after,final)) :
    NativeRegistry14.Valid after.owners := by
  unfold dropLocal at ran
  obtain ⟨⟨v,mid⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases v with
  | shared => contradiction
  | owned p =>
    dsimp only at ran
    split at ran
    · obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨m,freed,h⟩ := Option.bind_eq_some_iff.mp ran
      cases h
      exact NativeRegistry14.free_valid initial freed
    · contradiction

/-- The early-order caller supplies its own operand state, then retires both
temporary owners without compromising the registry for the next caller. -/
theorem handoff {s : State} {layout single dest mode out}
    (initial : NativeRegistry14.Valid s.owners)
    (ran : NativeEarlyDot14.run s layout single dest mode false = some out) :
    NativeRegistry14.Valid out.state.owners ∧
    ∃ ready args l r computed frame,
      arguments s layout single mode = some (ready,args,l,r) ∧
      Valid pointer localFrame args ready.bytes ready.owners [l.place,r.place] ∧
      callLocal dotSite ready args dest = some (computed,frame,6) ∧
      (readShared ready.bytes ready.owners l).map (List.map MirNormalization14.project) =
        some (RustCharsetPrimitives.alphabetIntervals mode) ∧
      (readShared ready.bytes ready.owners r).map (List.map MirNormalization14.project) =
        some (RustCharsetPrimitives.singleton RustCharsetAlphabet.newline) := by
  unfold NativeEarlyDot14.run at ran
  obtain ⟨⟨made,d⟩,a,ran⟩ := Option.bind_eq_some_iff.mp ran
  simp only [Bool.false_eq_true,↓reduceIte] at ran
  obtain ⟨⟨both,fr,l,p⟩,b,ran⟩ := Option.bind_eq_some_iff.mp ran
  unfold NativeEarlyDot14.resume at ran
  obtain ⟨⟨ready,args,r⟩,c,ran⟩ := Option.bind_eq_some_iff.mp ran
  have built : arguments s layout single mode = some (ready,args,l,r) := by
    simp [arguments,a,b,c]
  obtain ⟨ok,_,_,lhs,rhs⟩ := arguments_valid initial built
  obtain ⟨⟨computed,frame,pc⟩,called,ran⟩ := Option.bind_eq_some_iff.mp ran
  have pcEq : pc = 6 := by
    unfold callLocal at called
    obtain ⟨⟨_,_⟩,_,called⟩ := Option.bind_eq_some_iff.mp called
    obtain ⟨⟨_,_,_⟩,call,eq⟩ := Option.bind_eq_some_iff.mp called
    cases eq
    exact (NativeSetCall14.storage call).2.2.1
  subst pc
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,rel1,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,_⟩,drop1,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,rel2,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨endState,_⟩,drop2,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  have last := (finish_spec ran).1
  have v := call_registry ok.registry called
  have v1 := drop_registry (release_registry v rel1) drop1
  have v2 := drop_registry (release_registry v1 rel2) drop2
  exact ⟨last.symm ▸ v2,ready,args,l,r,computed,frame,built,ok,called,lhs,rhs⟩

/-- Re-establish the heap invariant on the outgoing owner for either
newline flag, together with its exact frame slot and decoded meaning. -/
theorem returned {s : State} {layout single dest mode newline out}
    (initial : NativeRegistry14.Valid s.owners)
    (ran : NativeEarlyDot14.run s layout single dest mode newline = some out)
    (image : NativeSetCall14.Input bytes manifest) :
    NativeHeapGuard14.Valid out.state.bytes out.state.owners [out.result] ∧
    out.frame 0 = .initialized (.owned out.result) ∧ out.block = 8 ∧
    out.state.read out.result = some (RustCharsetAlphabet.dotIntervals mode newline) := by
  have reg : NativeRegistry14.Valid out.state.owners := by
    cases newline
    · exact (handoff initial ran).1
    · unfold NativeEarlyDot14.run at ran
      obtain ⟨⟨made,d⟩,madeOk,ran⟩ := Option.bind_eq_some_iff.mp ran
      simp only [↓reduceIte] at ran
      obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
      rw [(finish_spec ran).1]
      exact make_registry initial madeOk
  rw [NativeEarlyDot14.run_eq] at ran
  obtain ⟨pc,frame,read,_⟩ := dot_exact ran image.image.program
  refine ⟨⟨reg,?_,?_⟩,frame,pc,read⟩
  · intro p member
    obtain rfl := List.mem_singleton.mp member
    exact words read
  · intro p hp q hq ne
    exact (ne ((List.mem_singleton.mp hp).trans (List.mem_singleton.mp hq).symm)).elim

end RegexRel.SourceMatch.Trust.NativeDotState14
