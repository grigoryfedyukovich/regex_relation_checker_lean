module

public import RegexRel.SourceMatch.Trust.NativeEarlyLoan14
public import RegexRel.SourceMatch.Trust.NativeSharedState14

/-! Dot's false arm borrows the domain before constructing the newline.
The new order is executable and gives the same complete Option result as
the admitted local caller, including the heap, owners and moved slots. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeEarlyDot14
open NativeDomainOwners14
open NativeLoan14 (Place Pointer borrow)
open NativeFrame14 (Stack setCell)
open NativeSetCall14 (Value)

abbrev Prepared := State × Stack Value × Pointer × Place

def start (d : Place) : Stack Value := setCell vacant 3 (.initialized (.owned d))

def prepare (s : State) (t : Storage) (d : Place) : Option Prepared := do
  let (borrowed,f,l) ← borrowLocalFrom s (start d) 3 7
  let (both,p) ← makeNewline borrowed t d
  let frame ← ownLocal f 9 p
  return (both,frame,l,p)

def deferred (s : State) (t : Storage) (d : Place) : Option Prepared := do
  let (both,p) ← makeNewline s t d
  let frame ← ownLocal (start d) 9 p
  let (m,f,l) ← borrowLocalFrom both frame 3 7
  return (m,f,l,p)

def install (d : Place) (h : NativeEarlyLoan14.Handoff) : Prepared :=
  (h.2.1,setCell (setCell (start d) 7 (.initialized (.shared h.1))) 9
    (.initialized (.owned h.2.2)),h.1,h.2.2)

theorem swap (d p : Place) (l : Pointer) :
    setCell (setCell (start d) 9 (.initialized (.owned p))) 7 (.initialized (.shared l)) =
    setCell (setCell (start d) 7 (.initialized (.shared l))) 9 (.initialized (.owned p)) := by
  funext k
  by_cases h : k = 7
  · subst k
    rfl
  · simp [setCell,h]

theorem ordered (s : State) (t : Storage) (d : Place) :
    prepare s t d = (NativeEarlyLoan14.early s t d).map (install d) := by
  cases b : borrow s.owners d.address d .shared with
  | none =>
    change (do
      let (borrowed,f,l) ← borrowLocalFrom s (start d) 3 7
      let (both,p) ← makeNewline borrowed t d
      let frame ← ownLocal f 9 p
      pure (both,frame,l,p)) = _
    have e : borrowLocalFrom s (start d) 3 7 = none := by
      simp [borrowLocalFrom,ownedAt,start,setCell,NativeFrame14.Cell.value,b]
    simp [e,NativeEarlyLoan14.early,b]
  | some pair =>
    obtain ⟨l,m⟩ := pair
    have e : borrowLocalFrom s (start d) 3 7 =
        some (⟨s.bytes,m⟩,setCell (start d) 7 (.initialized (.shared l)),l) := by
      unfold borrowLocalFrom
      rw [show ownedAt (start d) 3 = some d from rfl]
      simp only [Option.bind_some,Bind.bind,b]
      rfl
    cases a : makeNewline ⟨s.bytes,m⟩ t d with
    | none => simp [prepare,e,a,NativeEarlyLoan14.early,b]
    | some x =>
      obtain ⟨both,p⟩ := x
      simp only [prepare,e,a,NativeEarlyLoan14.early,b,Bind.bind,Option.bind_some]
      rfl

theorem deferred_eq (s : State) (t : Storage) (d : Place) :
    deferred s t d = (NativeEarlyLoan14.late s t d).map (install d) := by
  cases a : makeNewline s t d with
  | none => simp [deferred,a,NativeEarlyLoan14.late]
  | some x =>
    obtain ⟨both,p⟩ := x
    let f := setCell (start d) 9 (.initialized (.owned p))
    have installed : ownLocal (start d) 9 p = some f := rfl
    simp only [deferred,NativeEarlyLoan14.late,a,installed,Bind.bind,Option.bind_some]
    unfold borrowLocalFrom
    rw [show ownedAt f 3 = some d from rfl]
    simp only [Bind.bind,Option.bind_some]
    cases b : borrow both.owners d.address d .shared with
    | none => rfl
    | some y =>
      obtain ⟨l,m⟩ := y
      change some (State.mk both.bytes m, setCell f 7 (.initialized (.shared l)),l,p) =
        some (install d (l,⟨both.bytes,m⟩,p))
      rw [show setCell f 7 (.initialized (.shared l)) = _ from swap d p l]
      rfl

theorem prepare_eq {s : State} {d : Place} {xs : List Interval} (t : Storage)
    (live : s.read d = some xs) : prepare s t d = deferred s t d := by
  have occupied : s.owners.atAddress d.address ≠ none := by
    intro missing
    simp [State.read, State.slot, NativeNormalize14.registered, NativeLoan14.locate,missing] at live
  rw [ordered,deferred_eq,NativeEarlyLoan14.commute s t d occupied]

def resume (dest : Storage) (x : Prepared) : Option Returned := do
  let (s,frame,l,p) := x
  let (s,frame,r) ← borrowLocalFrom s frame 9 8
  let (s,frame,6) ← callLocal dotSite s frame dest | none
  let ret ← ownedAt frame 6
  let s ← releaseLocal s l
  let (s,frame) ← dropLocal s frame 3 [p,ret]
  let frame ← moveLocal frame 6 3
  let s ← releaseLocal s r
  let (s,frame) ← dropLocal s frame 9 [ret]
  let frame ← moveLocal (setCell frame 8 .moved) 3 0
  finish s frame 8

def run (s : State) (layout : DomainStorage) (single dest : Storage)
    (mode : Alphabet) (newline : Bool) : Option Returned := do
  let (made,d) ← make s layout mode none
  if newline then
    let f ← moveLocal (start d) 3 0
    finish made f 8
  else
    let args ← prepare made single d
    resume dest args


theorem run_eq (s : State) (layout : DomainStorage) (single dest : Storage)
    (mode : Alphabet) (newline : Bool) :
    run s layout single dest mode newline = NativeDomainOwners14.dot s layout single dest mode newline := by
  cases m : make s layout mode none with
  | none => simp [run,NativeDomainOwners14.dot,m]
  | some pair =>
    obtain ⟨made,d⟩ := pair
    have init3 : ownLocal vacant 3 d = some (start d) := rfl
    cases newline
    · simp only [run,NativeDomainOwners14.dot,m,init3,Bind.bind,Option.bind_some,Bool.false_eq_true,↓reduceIte,
        prepare_eq single (make_spec m).1]
      cases a : makeNewline made single d with
      | none => simp [deferred,a]
      | some tmp =>
        obtain ⟨both,p⟩ := tmp
        cases o : ownLocal (start d) 9 p with
        | none => simp [deferred,a,o]
        | some frame =>
          cases b : borrowLocalFrom both frame 3 7 with
          | none => simp [deferred,a,o,b]
          | some args =>
            obtain ⟨st,f,l⟩ := args
            simp only [deferred,a,o,b,Bind.bind,Option.bind_some,Pure.pure]
            rfl
    · simp only [run,NativeDomainOwners14.dot,m,init3,Bind.bind,Option.bind_some,↓reduceIte]

/-- The early borrow order refines the decoded dot program from the same capture. -/
theorem captured (image : NativeSetCall14.Input bytes manifest)
    {s layout single dest mode newline out}
    (ran : run s layout single dest mode newline = some out) (fuel : Nat) :
    let rows := image.raw.capture.image.splitOn "\n"
    (∃ body, MirIntervalAdmission14.select PublicPin.pin29880 Fix04.PublicPin.pinBodies = some body ∧
      PublicPin.Bound body rows) ∧
    rows[dotSite.line-1]? = some dotSite.render ∧
    out.block = 8 ∧ out.frame 0 = .initialized (.owned out.result) ∧
    CharsetAny13.run (CharsetAny13.linkedCalls image.image.program)
      image.image.dot.code.val mode newline (9+fuel) 0 {} = out.state.read out.result ∧
    (newline = false → ∃ p d q n, p.address = layout.domain.header ∧ q.address = single.header ∧
      Cleared out.state p d ∧ Cleared out.state q n) := by
  rw [run_eq] at ran
  exact NativeDomainOwners14.Input.dot_correspondence image ran fuel

end RegexRel.SourceMatch.Trust.NativeEarlyDot14
