import RegexRel.OneReader.RelationAlphabetBoundarySteps

/-! Induction over both actual slice cursors. Exact block fuel is a derived
upper bound; the interpreter never receives the witness path or a membership
answer. -/
namespace RegexRel.OneReader.RelationAlphabet
open RelationAlphabetCapture MatchSizeBuilderCalls RustIntervals
open RustAstAdapter (CheckedSet)
open RustNfaRepresentatives (sortedBoundaries)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def endpoints (xs : List Interval) : List Nat := xs.flatMap (fun i => [i.lo,i.hi+1])
def EndpointFits (xs : List Interval) : Prop := ∀ i ∈ xs, i.lo < 2^32 ∧ i.hi+1 < 2^32

theorem inner_loop {img : Array String} (address : Nat) (pre post : List (List Interval))
    (remaining before : List Interval) (acc : List Nat) (s : Store) (fuel : Nat)
    (fit : EndpointFits remaining)
    (held : InnerFrame (pre++(before++remaining)::post) pre.length before.length acc s) :
    ∃ t, run (world img address) boundariesCode (5*remaining.length+2+fuel) 12 s =
      run (world img address) boundariesCode fuel 4 t ∧
      OuterFrame (pre++(before++remaining)::post) (pre.length+1) (acc++endpoints remaining) t := by
  induction remaining generalizing before acc s with
  | nil =>
    have h : InnerFrame (pre++before::post) pre.length before.length acc s := by simpa using held
    obtain ⟨t,path,frame⟩ := exit_inner address pre post before acc s h
    refine ⟨t,?_,by simpa [endpoints] using frame⟩
    simpa using run_resume [13] 12 4 fuel path
  | cons i rest ih =>
    obtain ⟨lo,hi⟩ := fit i (by simp)
    obtain ⟨u,path,frame⟩ := inner_step address pre post before rest i acc s held lo hi
    have reframe : InnerFrame (pre++((before++[i])++rest)::post) pre.length (before++[i]).length
        (acc++[i.lo,i.hi+1]) u := by simpa [List.append_assoc] using frame
    obtain ⟨t,ran,done⟩ := ih (before++[i]) (acc++[i.lo,i.hi+1]) u
      (fun j h => fit j (by simp [h])) reframe
    refine ⟨t,?_,by simpa [endpoints,List.append_assoc] using done⟩
    have eq : 5*(i::rest).length+2+fuel = [13,14,15,16].length+1+(5*rest.length+2+fuel) := by simp; omega
    rw [eq,run_resume [13,14,15,16] 12 12 (5*rest.length+2+fuel) path,ran]

theorem outer_loop {img : Array String} (ok : CharSets.checkIntervals img = true) (address : Nat)
    (remaining pre : List (List Interval)) (acc : List Nat) (s : Store) (k : Nat)
    (fit : ∀ xs ∈ remaining, EndpointFits xs)
    (held : OuterFrame (pre++remaining) pre.length acc s) :
    ∃ t, run (world img address) boundariesCode (loopFuel remaining+6+k) 4 s = some t ∧
      t 0 = finishValue (acc++endpoints remaining.flatten) ∧ t allocation = .released := by
  induction remaining generalizing pre acc s with
  | nil =>
    have h : OuterFrame pre pre.length acc s := by simpa using held
    obtain ⟨u,path,out,retired⟩ := finish_outer address pre acc s h
    refine ⟨u.set 0 (finishValue acc),?_,by simp [endpoints,Store.set],by simpa [Store.set,allocation] using retired⟩
    have eq : loopFuel []+6+k = [5,8,17,18].length+1+(k+1) := by simp [loopFuel]; omega
    rw [eq,run_resume [5,8,17,18] 4 19 (k+1) path]
    simp [run,boundariesCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,out]
  | cons xs rest ih =>
    obtain ⟨u,path,frame⟩ := enter_inner ok address pre rest xs acc s held
    have inFrame : InnerFrame (pre++([]++xs)::rest) pre.length 0 acc u := by simpa using frame
    obtain ⟨v,inner,exited⟩ := inner_loop address pre rest xs [] acc u (loopFuel rest+6+k) (fit xs (by simp)) inFrame
    have next : OuterFrame ((pre++[xs])++rest) (pre++[xs]).length (acc++endpoints xs) v := by
      simpa [List.append_assoc] using exited
    obtain ⟨t,done,val,retired⟩ := ih (pre++[xs]) (acc++endpoints xs) v
      (fun ys h => fit ys (by simp [h])) next
    refine ⟨t,?_,by simpa [endpoints,List.append_assoc] using val,retired⟩
    have eq : loopFuel (xs::rest)+6+k =
      [5,7,9,10,11].length+1+(5*xs.length+2+(loopFuel rest+6+k)) := by simp [loopFuel]; omega
    rw [eq,run_resume [5,7,9,10,11] 4 12 (5*xs.length+2+(loopFuel rest+6+k)) path,inner,done]

end RegexRel.OneReader.RelationAlphabet
