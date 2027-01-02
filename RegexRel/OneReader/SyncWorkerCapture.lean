import RegexRel.OneReader.ClosedBodySelector
import RegexRel.OneReader.WorkerCode
import RegexRel.OneReader.SyncReportCapture

/-! Identify the worker body recovered from the control image. The
historical capture fixes the header and block lines, and the typed audit
binds the complete lowering at the catalog location. -/
namespace RegexRel.OneReader.SyncWorker

open ClosedImage ValueMemory

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev Scan := Array (List String × String) × Array String

private def scan (b : Scan) (line : String) : Option Scan :=
  if line == "    }" then do
    let term ← b.2.back?
    return (b.1.push (b.2.pop.toList,term),#[])
  else if line.startsWith "        " then some (b.1,b.2.push (line.drop 8).toString)
  else some b


private theorem scan_code (acc : Scan) (line : String) :
    scan acc ("        " ++ line) = some (acc.1,acc.2.push line) := by
  have neq : ("        " ++ line) ≠ "    }" := by
    intro eq
    have chars := congrArg String.toList eq
    simp at chars
  have prefixOk : ("        " ++ line).startsWith "        " = true := by simp
  have unindent : (("        " ++ line).drop 8).copy = line := by
    apply String.toList_injective
    simp
  simp [scan,neq,prefixOk,unindent]

private theorem scan_header (acc : Scan) (suffix : String) : scan acc ("    bb" ++ suffix) = some acc := by
  have neq : ("    bb" ++ suffix) ≠ "    }" := by
    intro eq
    have chars := congrArg String.toList eq
    simp at chars
  have prefixFail : ("    bb" ++ suffix).startsWith "        " = false := by
    apply Bool.eq_false_iff.mpr
    simp
  simp [scan,neq,prefixFail]

private theorem scan_blank (acc : Scan) : scan acc "" = some acc := rfl

private theorem scan_close (parts : Array (List String × String)) (body : Array String) (term : String) :
    scan (parts,body.push term) "    }" = some (parts.push (body.toList,term),#[]) := by
  simp [scan]

private def blockLines (b : (List String × String) × Nat) : List String :=
  ["    bb" ++ toString b.2 ++ ": {"] ++ (b.1.1 ++ [b.1.2]).map ("        " ++ ·) ++ ["    }"]

private def bodyLines (code : List (List String × String)) (pc : Nat) : List String :=
  (((code.zipIdx pc).map blockLines).intersperse [""]).flatten

private theorem scan_statements (stmts : List String) (parts : Array (List String × String)) (current : Array String) :
    (stmts.map ("        " ++ ·)).foldlM scan (parts,current) = some (parts,current ++ stmts.toArray) := by
  induction stmts generalizing current with
  | nil => simp
  | cons stmt stmts ih =>
    simp only [List.map_cons,List.foldlM_cons,scan_code,Option.bind_some,ih,Bind.bind,
      Option.some.injEq,Prod.mk.injEq,true_and]
    apply Array.toList_inj.mp
    simp

private theorem scan_block (b : List String × String) (pc : Nat) (parts : Array (List String × String)) :
    (blockLines (b,pc)).foldlM scan (parts,#[]) = some (parts.push b,#[]) := by
  cases b with
  | mk statements term =>
    simp only [blockLines,List.cons_append,List.nil_append,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
    rw [List.foldlM_cons]
    simp only [String.append_assoc,scan_header,Bind.bind,Option.bind_some,List.nil_append]
    rw [List.foldlM_append,scan_statements]
    simp only [Bind.bind,Option.bind_some,Array.empty_append,List.foldlM_cons,scan_code,
      scan_close,List.toList_toArray,List.foldlM_nil]
    rfl

private theorem scan_body (blocks : List (List String × String)) (pc : Nat) (parts : Array (List String × String)) :
    (bodyLines blocks pc).foldlM scan (parts,#[]) = some (parts ++ blocks.toArray,#[]) := by
  induction blocks generalizing pc parts with
  | nil => simp [bodyLines]
  | cons b tail ih =>
    cases tail with
    | nil =>
      have eq : bodyLines [b] pc = blockLines (b,pc) := by simp [bodyLines]
      rw [eq,scan_block]
      simp only [Option.some.injEq,Prod.mk.injEq,and_true]
      apply Array.toList_inj.mp
      simp
    | cons c cs =>
      have eq : bodyLines (b :: c :: cs) pc = blockLines (b,pc) ++ "" :: bodyLines (c :: cs) (pc+1) := by
        unfold bodyLines
        simp only [List.zipIdx_cons,List.map_cons,List.intersperse_cons_cons,List.flatten_cons,List.singleton_append]
      rw [eq,List.foldlM_append,scan_block]
      simp only [Bind.bind,Option.bind_some,List.foldlM_cons,scan_blank,ih,Option.some.injEq,Prod.mk.injEq,and_true]
      apply Array.toList_inj.mp
      simp

private theorem scan_list (xs : List String) (b : Scan) :
    (forIn xs b fun line (chunks,current) =>
      if line == "    }" then do
        let term ← current.back?
        pure (.yield (chunks.push (current.pop.toList,term),#[]))
      else if line.startsWith "        " then some (.yield (chunks,current.push (line.drop 8).toString))
      else some (.yield (chunks,current))) = xs.foldlM scan b := by
  have step : (fun (line : String) ((chunks,current) : Scan) =>
      if line == "    }" then do
        let term ← current.back?
        pure (.yield (chunks.push (current.pop.toList,term),#[]))
      else if line.startsWith "        " then some (.yield (chunks,current.push (line.drop 8).toString))
      else some (.yield (chunks,current))) =
      (fun line acc => ForInStep.yield <$> scan acc line) := by
    funext line state
    obtain ⟨parts,current⟩ := state
    dsimp only
    unfold scan
    split
    · cases current.back? <;> rfl
    · split <;> rfl
  rw [step]
  simpa using (List.forIn_yield_eq_foldlM (l := xs) (fun line acc => scan acc line)
    (fun _ _ acc => acc) b)
/-- Reopening the rendered body reconstructs its blocks, including the
last terminator. The scanner ignores block headers and blank separators. -/
theorem reopen_exact (cap : LinkedBodies.Capture) :
    SyncReport.reopen (SyncReport.bodyLines cap) = some (cap.text.toArray,#[]) := by
  have rendered : SyncReport.rendered cap = (bodyLines cap.text 0 ++ ["}"]).toArray := rfl
  have lines : SyncReport.bodyLines cap = (bodyLines cap.text 0).toArray := by
    unfold SyncReport.bodyLines
    rw [rendered]
    apply Array.toList_inj.mp
    simp [Array.toList_extract]
  rw [SyncReport.reopen,lines,List.forIn_toArray,scan_list,scan_body,Array.empty_append]

private def workerLocation : Location := ⟨6609,6722,6976,50⟩

private theorem worker_capture {img : Array String} (gate : TimedWorker.check img = true) :
    readCapture workerLocation img = some TimedWorker.capture := by
  have capture := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gate).1).1
  exact SyncReport.read_checked capture rfl rfl rfl (by decide) (by decide) (reopen_exact _)

private theorem loaded_worker_exact {pin : Array String} {b : Body} (image : TimedWorker.check pin = true)
    (typed : typedAuditGate TimedWorker.capture pin TimedWorker.code = true)
    (loaded : ClosedImage.load workerLocation pin = some b) :
    b.capture = TimedWorker.capture ∧ b.code = TimedWorker.code := by
  simp only [ClosedImage.load,Bind.bind] at loaded
  obtain ⟨cap,read,more⟩ := Option.bind_eq_some_iff.mp loaded
  obtain ⟨ls,layout,lower⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨code,comp,h⟩ := Option.bind_eq_some_iff.mp lower
  cases h
  have exactCap := Option.some.inj (read.symm.trans (worker_capture image))
  subst cap
  unfold typedAuditGate at typed
  rw [layout] at typed
  change decide (compileTyped ls.lookup TimedWorker.capture.text = some TimedWorker.code) = true at typed
  rw [comp] at typed
  exact ⟨rfl,Option.some.inj (of_decide_eq_true typed)⟩

private theorem stack_worker_body {pin img : Array String} {b : Body} (body :
    directBody pin img "nfa_match_input" = some b) : ClosedImage.load workerLocation pin = some b := by
  have start : directBodyStart "nfa_match_input" = some 6609 := rfl
  have whereAt : location 6609 = some workerLocation := rfl
  simp only [directBody,start,whereAt,Bind.bind,Option.bind_some] at body
  obtain ⟨parsed,fromPin,accepted⟩ := Option.bind_eq_some_iff.mp body
  split at accepted
  · cases accepted
    exact fromPin
  · contradiction

theorem selected_worker_code {pin img : Array String} {fuel : Nat} {args : List Val} {s : Store}
    {f : Frame} (image : TimedWorker.check pin = true)
    (typed : typedAuditGate TimedWorker.capture pin TimedWorker.code = true)
    (chosen : ClosedStack.select pin img fuel "nfa_match_input" args s = some f) :
    f.code = TimedWorker.code ∧ f.pc = 0 := by
  obtain ⟨b,g,body,lower,_,rfl,_,_,entry⟩ := ClosedStack.select_spec chosen
  obtain ⟨exactCap,exactCode⟩ := loaded_worker_exact image typed (stack_worker_body body)
  have ordinary : parserCharSwitchAllowed TimedWorker.capture = false := by decide
  have lowered : b.code = g := by simpa [ClosedStack.selectedCode,exactCap,ordinary] using lower
  exact ⟨lowered.symm.trans exactCode,entry⟩

end RegexRel.OneReader.SyncWorker
