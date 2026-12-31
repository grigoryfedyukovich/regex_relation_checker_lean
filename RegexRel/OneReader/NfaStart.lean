import RegexRel.OneReader.NfaMatches
import RegexRel.RustNfaStep

namespace RegexRel.OneReader.NfaStart

open LinkedBodies (Capture)
open RustNfaArena (Nfa)

private def closureName := "Nfa::epsilon_closure::<[usize; 1]>"
def capture : Capture := ⟨51490, 51496,
  "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::start_subset(_1: &Nfa) -> Vec<usize> {",
  [(["_3 = copy ((*_1).1: usize);", "_2 = [move _3];"],
    "_0 = Nfa::epsilon_closure::<[usize; 1]>(copy _1, move _2) -> [return: bb1, unwind unreachable];"),
   ([],
    "return;")]⟩

private def arg (base : Nat) (path : List Step := []) : Arg := .at ⟨base, path⟩
def code : List Code :=
  [⟨[(⟨3, []⟩, .use (arg 1 [.deref, .field 1])), (⟨2, []⟩, .make "[]" [arg 3])],
     .call ⟨0, []⟩ closureName [arg 1, arg 2] 1⟩,
   ⟨[], .ret⟩]

#guard decide (compile capture.text = some code)

private def receiver : Val := .ref 4 []
private def seedArray (id : Nat) : Val := .node "[]" [.nat id]

private def entered (s : Store) (start : Nat) : Store :=
  (s.set 4 (.node "Nfa" [.node "()" [], .nat start])).set 1 receiver

def world (closure : List Nat → Option (List Nat)) : World where
  tagNumber _ := 0
  const _ := none
  call name args s :=
    match name, args with
    | "Nfa::epsilon_closure::<[usize; 1]>", [.ref 4 [], .node "[]" [.nat id]] =>
      (closure [id]).map fun ids => (NfaMatches.encoded ids, s)
    | _, _ => none

private def output (s : Store) : Val := s 0

@[local simp] private theorem setSame (s : Store) (i : Nat) (v : Val) : s.set i v i = v := by
  simp [Store.set]

@[local simp] private theorem setOther (s : Store) {i j : Nat} (v : Val) (ne : j ≠ i) :
    s.set i v j = s j := by
  simp [Store.set, ne]

theorem run_start (w : World) (closure : List Nat → Option (List Nat)) (start : Nat) (s : Store)
    (call : ∀ t, w.call closureName [receiver, seedArray start] t =
      (closure [start]).map (fun ids => (NfaMatches.encoded ids, t))) (reserve : Nat) :
    (run w code (reserve + 2) 0 (entered s start)).map output =
      (closure [start]).map NfaMatches.encoded := by
  have called := call (((entered s start).set 3 (.nat start)).set 2 (seedArray start))
  simp only [entered, seedArray, receiver] at called
  cases closed : closure [start] <;>
    simp [closed, code, arg, run, assignAll, End.next, Rhs.eval, Arg.eval, entered,
      receiver, load, store, locate, walk, sub, put, output, called]

def check (image : Array String) : Bool :=
  capture.check image && decide (compile capture.text = some code)

def runChecked (image : Array String) (closure : List Nat → Option (List Nat)) (start : Nat) (s : Store) : Option Val :=
  if check image then
    (compile capture.text).bind fun decoded => (run (world closure) decoded 2 0 (entered s start)).map output
  else none

theorem checked_exact {image : Array String} (ok : check image = true)
    (closure : List Nat → Option (List Nat)) (start : Nat) (s : Store) :
    runChecked image closure start s = (closure [start]).map NfaMatches.encoded := by
  have lowering := ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at lowering
  simpa [runChecked, ok, lowering.2] using run_start (world closure) closure start s (fun _ => rfl) 0

theorem checked_model {image : Array String} (ok : check image = true) (graph : Nfa) (slots : Nat)
    (s : Store) :
    runChecked image (RustNfaSubset.closureSubset graph slots) graph.start s =
      (RustNfaStep.startSubset graph slots).map NfaMatches.encoded :=
  checked_exact ok (RustNfaSubset.closureSubset graph slots) graph.start s

end RegexRel.OneReader.NfaStart
