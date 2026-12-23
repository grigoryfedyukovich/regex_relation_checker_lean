module

public import RegexRel.SourceMatch.Trust.ClassEntryProgress
public import RegexRel.SourceMatch.Trust.ClassFrames

/-! The class scanner uses the existing string byte length as a bound.
Every admitted member advances a scalar cursor, so any positive fuel
strictly above the remaining scalars gives the same execution. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLoopFuel

open ClassFramesCore (Pending Scan walk pending merge replace)
open ClassUnionStorage (Buffer)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open ParserReleases (Program)

theorem walk_extra (prog : Program) (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (gate : Pending → Bool) (start first second : Nat) (seen : Bool)
    (i count : Nat) (acc : Buffer)
    (positiveFirst : 0 < first) (positiveSecond : 0 < second)
    (roomFirst : s.state.input.toList.length < i + first)
    (roomSecond : s.state.input.toList.length < i + second) :
    walk prog im a policy s gate start first seen i count acc =
      walk prog im a policy s gate start second seen i count acc := by
  induction first generalizing second seen i count acc with
  | zero => omega
  | succ n ih =>
    cases second with
    | zero => omega
    | succ k =>
      rw [walk,walk]
      dsimp only
      split
      · split
        · rfl
        · rfl
        · split
          · rfl
          · rename_i member selected
            have advanced := ClassEntry.select_progress im.norm.classes.sh.esc policy s seen i member selected
            have firstPositive : 0 < n := by omega
            have secondPositive : 0 < k := by omega
            have firstRoom : s.state.input.toList.length < member.next + n := by omega
            have secondRoom : s.state.input.toList.length < member.next + k := by omega
            cases lowered : ClassAllocationPrefix.lower im a policy member.entry with
            | error e => rfl
            | ok pair =>
              obtain ⟨tok,rows⟩ := pair
              dsimp only
              generalize requestEq : pending i tok acc rows = req
              cases allowed : gate req with
              | false => rfl
              | true =>
                simp only [ite_true]
                apply congrArg (Option.bind (merge im req tok))
                funext merged
                apply congrArg (Option.bind (replace prog start count req member merged))
                funext returned
                obtain ⟨next,history⟩ := returned
                rw [ih k true member.next (count+1) next firstPositive secondPositive firstRoom secondRoom]
        · rfl
      · rfl

/-- Size-based recursion here reads byte-array metadata. The scanner can
stop at a refused union without computing a second scalar count. -/
def scan (prog : Program) (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (admit : Pending → Bool) (i : Nat) : Option (Bool × Scan) := do
  let cls := im.norm.classes.sh.esc.cls
  let comp := im.norm.classes.program
  guard (comp.init == 9 && comp.initEdge == 10)
  match ClassRoute.negate cls.program cls.cursor.program (ClassRoute.controls cls) s.state i with
  | none => return (false,.empty (.error
      (ClassFramesCore.ofReport (ParserSites.abortAt s.state.input i).report)
      (fun _ => ParserSites.abortAt s.state.input i)))
  | some (invert,next) =>
    let run ← walk prog im a policy s admit i (s.state.input.utf8ByteSize+1) false next 0 Buffer.empty
    return (invert,run)

theorem scan_exact (prog : Program) (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (gate : Pending → Bool) (i : Nat) :
    scan prog im a policy s gate i = ClassFrames.scan prog im a policy s gate i := by
  unfold scan ClassFrames.scan
  dsimp only
  have sizes := MatchRelB2MirSafety.scalar_count_input s.state.input
  cases read : ClassRoute.negate im.norm.classes.sh.esc.cls.program im.norm.classes.sh.esc.cls.cursor.program
      (ClassRoute.controls im.norm.classes.sh.esc.cls) s.state i with
  | none => rfl
  | some pair =>
    obtain ⟨invert,next⟩ := pair
    have same := walk_extra prog im a policy s gate i (s.state.input.utf8ByteSize+1)
      (s.state.input.toList.length+1) false next 0 Buffer.empty
      (by omega) (by omega) (by omega) (by omega)
    change (do
      guard (im.norm.classes.program.init == 9 && im.norm.classes.program.initEdge == 10)
      let run ← walk prog im a policy s gate i (s.state.input.utf8ByteSize+1) false next 0 Buffer.empty
      return (invert,run)) = (do
      guard (im.norm.classes.program.init == 9 && im.norm.classes.program.initEdge == 10)
      let run ← walk prog im a policy s gate i (s.state.input.toList.length+1) false next 0 Buffer.empty
      return (invert,run))
    rw [same]

end RegexRel.SourceMatch.Trust.ClassLoopFuel
