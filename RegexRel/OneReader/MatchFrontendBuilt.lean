import RegexRel.OneReader.MatchFrontendSplice
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

def builtBefore (e : MatchRoute.Calls) (s : Store) (cfg : NativeConfig) (form : ConfigForm)
    (pattern input : String) (backend : Val) (tree : Parsed) (n : Nat) :=
  ((afterSize e s cfg form pattern input backend tree).set 27 (.nat 0)).set 28 (.nat n) |>.set 36 (.node "Instant" [])

/-- One actual caller prefix from its first clock through parser, size,
the success discriminator, builder clock and checked builder. No caller
parse, count or graph result is supplied and no resource admission premise
is added to the existing canonical scope. -/
theorem canonicalBuiltPrefix {img : Array String} {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    {n : Nat} (callerGate : MatchRoute.check img = true) (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (builderGate : repeatGate img = true) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (e : MatchRoute.Calls) (form : ConfigForm) (s : Store) (input : String) (backend : Val) (extra : Nat) :
    ∃ pb, prefixRun img e pb cfg form (2*sizeOf tree.expr+2) (bodyFuel tree.expr).1 (bodyFuel tree.expr).2
      (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra) s pattern input backend
        [0,1,2,5,12,13,15,17,18] =
        (SourceMatch.Build.run (ArenaPlan.reserve tree) tree).map
          (fun g => builderAfter (builtBefore e s cfg form pattern input backend tree n) (BuilderEntry.encodeNfa g)) := by
  obtain ⟨pb,hp⟩ := canonicalSizeBranch callerGate parserGate sizeGate texts scope member parsed e form s input backend
  refine ⟨pb,?_⟩
  let B := (bodyFuel tree.expr).1
  let R := (bodyFuel tree.expr).2
  let d := (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth
  let bf := 3+extra
  let sf := 2*sizeOf tree.expr+2
  let t := (afterSize e s cfg form pattern input backend tree).set 27 (.nat 0)
  have earlier : prefixRun img e pb cfg form sf B R d bf s pattern input backend [0,1,2,5,12,13,15] = some t := by
    have prior := hp B R d bf
    dsimp only at prior
    simpa [sized,t,sf] using prior
  have held : t 6 = ParserGroup.modelValue tree.expr := by
    simp [t,afterSize,requiredAfter,requiredFrame,beforeSize,sizeStart,timedAt]
  have count : t 24 = SizeRec.outcome (.ok n) := by
    simp [t,afterSize,requiredAfter,sized]
  have complete := sizedToBuilt parsed sized scope.cap.2 entryGate builderGate e pb form sf extra t held count
  change prefixRun img e pb cfg form sf B R d bf s pattern input backend [0,1,2,5,12,13,15,17,18] = _
  rw [show [0,1,2,5,12,13,15,17,18] = [0,1,2,5,12,13] ++ 15::[17,18] by rfl,
    prefix_splice img e pb cfg form sf B R d bf s pattern input backend [0,1,2,5,12,13] 15 [17,18] callerGate]
  simp only [List.cons_append,List.nil_append,earlier,Option.bind_some]
  exact complete

end RegexRel.OneReader.MatchSizeBuilderCalls
