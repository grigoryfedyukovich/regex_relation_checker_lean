module

public import RegexRel.SourceMatch.Trust.ClassFramesInventory
public import RegexRel.SourceMatch.Trust.ClassFramesRows

/-! An unrestricted decoded scan keeps the same ordered member stream and
logical cleanup events as the reference scanner. The live accumulator
records the raw union at each replacement and retains its actual capacity. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLoopFrames

open ClassFramesCore (Pending Ending Scan walk pending replace merge ofFault)
open ClassUnionStorage (Buffer ready)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open ClassAllocationPrefix (Operand)

def always (_ : Pending) : Bool := true

inductive Rows (im : CharsetMatch.Image mir) (a : Address) (policy : Policy) :
    List Interval → List Operand → List Interval → Prop where
  | nil (rows : List Interval) : Rows im a policy rows [] rows
  | cons (before : List Interval) (entry : Operand) (incoming : List Interval)
      (rest : List Operand) (final : List Interval)
      (lowered : ClassAllocationPrefix.lower im a policy entry = .ok (entry.1,incoming))
      (shape : ready incoming)
      (tail : Rows im a policy
        (RustCharsetUnion.union RustCharsetPrimitives.u32Max before incoming) rest final) :
      Rows im a policy before (entry :: rest) final

def EndProject (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (before : List Interval) (count : Nat) (old : ClassAllocationPrefix.Scan) (out : Ending) : Prop :=
  match old.ending with
  | .error source => out = .error (ofFault source) (fun _ => source)
  | .ok stop =>
    ∃ acc, Rows im a policy before old.members acc.rows ∧ acc.valid ∧
      out = .closed stop (count + old.members.length) acc ∧ ready acc.rows ∧ acc.rows.length ≤ 2^32

structure Projects (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (before : List Interval) (count : Nat) (old : ClassAllocationPrefix.Scan) (full : Scan) : Prop where
  members : full.members = old.members
  events : old.events = full.trace.events
  ending : EndProject im a policy before count old full.ending
  returns : ∀ event ∈ full.trace.returns, event.routine = .characterClass ∧
    (event.pc ∈ ClassFramesCore.exitSites ∨ event.pc = 66 ∨ event.pc = 70)

private theorem source_step (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (start fuel : Nat) (seen : Bool) (i count : Nat) :
    let fallback := ClassAllocationPrefix.Scan.mk [] (.error (ParserSites.abortAt s.state.input i)) []
    let run := fun next => ClassAllocationPrefix.walk ClassCleanup.canonical im policy s start fuel true next (count+1)
    (match ClassRoute.item im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) s.state seen i with
      | none =>
        ClassAllocationPrefix.Scan.failed (ClassCleanup.rejectClass ClassCleanup.canonical s.state.input i count
          (ClassCleanup.incomplete im policy s (!seen) i).2 (ClassCleanup.incomplete im policy s (!seen) i).1)
      | some (tok,k) =>
        let called := ClassCleanup.member im policy s.state.input (!seen) i k tok
        match called.output with
        | .error hit => ClassAllocationPrefix.Scan.failed (ClassCleanup.rejectClass ClassCleanup.canonical
            s.state.input i count called.temporary ⟨⟨hit.why,RustParserStream.sourceSpan s.state.input i k⟩,hit.output⟩)
        | .ok value =>
          match ClassCleanup.commit ClassCleanup.canonical tok count with
          | none => fallback
          | some events => (run k).prepend tok value events) =
    (match (ClassEntry.select im policy s seen i).legacy with
      | .error fault temps =>
        ClassAllocationPrefix.Scan.failed (ClassCleanup.rejectClass ClassCleanup.canonical s.state.input i count temps fault)
      | .member entry next =>
        match ClassCleanup.commit ClassCleanup.canonical entry.1 count with
        | none => fallback
        | some events => (run next).prepend entry.1 entry.2 events) := by
  dsimp only
  rw [ClassEntry.select_legacy]
  unfold ClassEntry.legacySelect
  cases ClassRoute.item im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) s.state seen i with
  | none => cases ClassCleanup.incomplete im policy s (!seen) i; rfl
  | some pair =>
    obtain ⟨tok,next⟩ := pair
    dsimp only
    cases (ClassCleanup.member im policy s.state.input (!seen) i next tok).output <;> rfl

theorem walk_projects (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (start fuel : Nat) (seen : Bool) (i count : Nat) (acc : Buffer)
    (shape : ready acc.rows) (valid : acc.valid) :
    ∃ full, walk ParserReleases.canonical im a policy s always start fuel seen i count acc = some full ∧
      Projects im a policy acc.rows count
        (ClassAllocationPrefix.walk ClassCleanup.canonical im.norm.classes.sh.esc policy s start fuel seen i count) full := by
  let esc := im.norm.classes.sh.esc
  induction fuel generalizing seen i count acc with
  | zero =>
    refine ⟨_,rfl,⟨rfl,rfl,?_,by simp [Scan.empty]⟩⟩
    simp only [EndProject,ClassAllocationPrefix.walk,ClassFramesCore.walk,Scan.empty,ClassFramesCore.unclosedAt,
      ClassEntrySpans.span_exact]
  | succ n ih =>
    rw [walk,ClassAllocationPrefix.walk]
    dsimp only
    have head : im.norm.classes.sh.esc.cls.program.headPeek = 15 := by rw [im.norm.classes.sh.esc.cls.expected]; rfl
    have bump : im.norm.classes.sh.esc.cls.program.closeBump = 20 := by rw [im.norm.classes.sh.esc.cls.expected]; rfl
    simp only [head,ite_true,ClassRoute.controls_exact,ClassRoute.peek_exact]
    cases seenHere : RustParserStream.peek s.state.input i with
    | none =>
      let fault := ClassFramesCore.unclosedAt s start i
      refine ⟨_,ClassFramesInventory.failure start 14 count acc (.mk fault) .empty _ .eof,⟨rfl,rfl,?_,?_⟩⟩
      · change Ending.error (ofFault fault) (fun _ => fault) = Ending.error
          (ofFault (ParserSites.bad .unterminatedClass (RustParserStream.sourceSpan s.state.input start i)
            "unterminated character class"))
          (fun _ => ParserSites.bad .unterminatedClass (RustParserStream.sourceSpan s.state.input start i)
            "unterminated character class")
        simp only [fault,ClassFramesCore.unclosedAt,ClassEntrySpans.span_exact]
      · intro event member
        cases List.mem_singleton.mp member
        exact ⟨rfl,Or.inl (by simp [ClassFramesCore.exitSites])⟩
    | some point =>
      rw [ClassLoop.head_present]
      by_cases closed : (seen && point.character == ']') = true
      · simp only [closed,ite_true,ClassRoute.take_exact,seenHere,Option.map_some,bump]
        exact ⟨_,rfl,⟨rfl,rfl,
          ⟨acc,.nil _,valid,by simp [Scan.empty],shape,MatchRelA3Charset.normalized_interval_count _ shape.1 shape.2⟩,
          by simp [Scan.empty]⟩⟩
      · rw [ite_eq_right closed]
        have equivalent := source_step im.norm.classes.sh.esc policy s start n seen i count
        simp only [ClassRoute.controls_exact] at equivalent
        change ∃ full, _ = some full ∧ Projects im a policy acc.rows count
          (match ClassRoute.item esc.cls.program esc.cls.cursor.program ClassLoop.control s.state seen i with
          | none => ClassAllocationPrefix.Scan.failed (ClassCleanup.rejectClass ClassCleanup.canonical
              s.state.input i count (ClassCleanup.incomplete esc policy s (!seen) i).2
              (ClassCleanup.incomplete esc policy s (!seen) i).1)
          | some (tok,k) =>
            let called := ClassCleanup.member esc policy s.state.input (!seen) i k tok
            match called.output with
            | .error hit => ClassAllocationPrefix.Scan.failed (ClassCleanup.rejectClass ClassCleanup.canonical
                s.state.input i count called.temporary
                  ⟨⟨hit.why,RustParserStream.sourceSpan s.state.input i k⟩,hit.output⟩)
            | .ok value =>
              match ClassCleanup.commit ClassCleanup.canonical tok count with
              | none => ⟨[],.error (ParserSites.abortAt s.state.input i),[]⟩
              | some events =>
                (ClassAllocationPrefix.walk ClassCleanup.canonical esc policy s start n true k
                  (count+1)).prepend tok value events) full
        erw [equivalent]
        have site := ClassEntry.select_reached im.norm.classes.sh.esc policy s seen i
        cases selected : ClassEntry.select im.norm.classes.sh.esc policy s seen i with
        | error pc issue owned =>
          rw [selected] at site
          obtain ⟨drops,failure⟩ := ClassFramesInventory.failure_reached issue pc owned site
          refine ⟨_,ClassFramesInventory.failure start pc count acc issue owned drops failure,⟨?_,?_,?_,?_⟩⟩
          · cases failure <;> rfl
          · cases failure <;> rfl
          · cases failure <;> rfl
          · cases failure <;> intro event member <;> cases List.mem_singleton.mp member <;>
              exact ⟨rfl,Or.inl (by simp [ClassFramesCore.exitSites])⟩
        | commit m =>
          rw [selected] at site
          have typed := ClassEntry.select_typed esc policy s seen i m selected
          obtain ⟨rows,lowered,readyRows⟩ := ClassScannerStorage.lower_typed im a policy m.entry typed
          let req := pending i m.entry.1 acc rows
          let next := (ClassUnionBudget.makeFrame m.entry.1 acc rows).after
          have merged := ClassFramesRows.merge_rows im i m.entry.1 acc rows shape readyRows
          obtain ⟨history,replaced,committed,sites,routine⟩ := ClassFramesInventory.replacement start count req next m site
          obtain ⟨rest,scanned,related⟩ := ih true m.next (count+1) next
            (ClassUnionStorage.union_ready shape readyRows)
            (ClassUnionBudget.slot_layout acc m.entry.1 rows shape readyRows).2.2.2.1
          dsimp only [req,next] at replaced scanned
          simp only [lowered,always,ite_true,merged,replaced,scanned,Bind.bind,Option.bind_some,Pure.pure]
          refine ⟨_,rfl,?_⟩
          simp only [ClassEntry.Read.legacy,committed]
          refine ⟨congrArg (m.entry :: ·) related.members,
            congrArg (history.events ++ ·) related.events,?_,?_⟩
          swap
          · intro event member
            change event ∈ history.returns ++ rest.trace.returns at member
            rcases List.mem_append.mp member with earlier | later
            · have pc := List.all_eq_true.mp sites event earlier
              simp only [Bool.or_eq_true,beq_iff_eq] at pc
              exact ⟨routine event earlier,Or.inr pc⟩
            · exact related.returns event later
          let old := ClassAllocationPrefix.walk ClassCleanup.canonical esc policy s start n true m.next (count+1)
          have ending := related.ending
          change EndProject im a policy next.rows (count+1) old rest.ending at ending
          change EndProject im a policy acc.rows count
            (old.prepend m.entry.1 m.entry.2 history.events) rest.ending
          unfold EndProject at ending ⊢
          change (match old.ending with | .error _ => _ | .ok _ => _) at ending ⊢
          cases finish : old.ending with
          | error fault => rw [finish] at ending; exact ending
          | ok stop =>
            rw [finish] at ending
            obtain ⟨final,computed,fit,closed,normal,reserved⟩ := ending
            refine ⟨final,.cons _ _ _ _ _ lowered readyRows computed,fit,?_,normal,reserved⟩
            rw [closed]
            have extent :
                count + 1 + old.members.length = count + (m.entry :: old.members).length := by
              simp only [List.length_cons]
              omega
            change Ending.closed stop (count+1+old.members.length) final =
              Ending.closed stop (count+(m.entry :: old.members).length) final
            rw [extent]

theorem Rows.meaning {im : CharsetMatch.Image mir} {a : Address} {policy : Policy}
    {before : List Interval} {entries : List Operand} {raw : List Interval}
    (path : Rows im a policy before entries raw) (shape : ready before)
    (typed : ∀ entry ∈ entries, ClassScannerStorage.Typed policy entry)
    (base : List Interval) (baseReady : ready base)
    (baseMeaning : ∀ ch, policy.alphabet.admits ch = true →
      RustIntervals.test before ch = RustIntervals.test base ch) :
    let reference := entries.foldl (fun soFar entry => RustCharsetUnion.union RustCharsetPrimitives.u32Max
      soFar (RustCharsetAlphabet.encodeClass policy.alphabet entry.2)) base
    ready reference ∧ ∀ ch, policy.alphabet.admits ch = true →
      RustIntervals.test raw ch = RustIntervals.test reference ch := by
  induction path generalizing base with
  | nil => exact ⟨baseReady,baseMeaning⟩
  | cons before entry incoming rest final lowered shapeItem tail ih =>
    obtain ⟨fit,itemMeaning⟩ := ClassFramesRows.lower_meaning im a policy entry incoming
      (typed entry (by simp)) lowered
    obtain ⟨rb,rn,rm⟩ := RustCharsetAlphabet.encode_class_correct policy.alphabet entry.2 fit
    let newRaw := RustCharsetUnion.union RustCharsetPrimitives.u32Max before incoming
    let encoded := RustCharsetAlphabet.encodeClass policy.alphabet entry.2
    let newBase := RustCharsetUnion.union RustCharsetPrimitives.u32Max base encoded
    have rawUnion := (RustCharsetUnion.union_contract _ before incoming shape.1 shapeItem.1 shape.2 shapeItem.2).2.2.1
    have baseUnion := (RustCharsetUnion.union_contract _ base encoded baseReady.1 rb baseReady.2 rn).2.2.1
    have agree (ch : Scalar) (admitted : policy.alphabet.admits ch = true) :
        RustIntervals.test newRaw ch = RustIntervals.test newBase ch := by
      apply Bool.eq_iff_iff.mpr
      rw [rawUnion,baseUnion,baseMeaning ch admitted,itemMeaning ch admitted,rm ch]
    exact ih (ClassUnionStorage.union_ready shape shapeItem)
      (fun e present => typed e (List.mem_cons_of_mem _ present)) newBase
      (ClassUnionStorage.union_ready baseReady ⟨rb,rn⟩) agree

theorem Rows.published {im : CharsetMatch.Image mir} {a : Address} {policy : Policy}
    {entries : List Operand} {raw : List Interval}
    (path : Rows im a policy [] entries raw) (shape : ready raw)
    (typed : ∀ entry ∈ entries, ClassScannerStorage.Typed policy entry) (inverted : Bool) :
    (if inverted then RustCharsetAlphabet.complement policy.alphabet raw
      else RustCharsetAlphabet.clipped policy.alphabet raw) =
      RustParserClass.finish policy inverted entries := by
  obtain ⟨reference,meaning⟩ := path.meaning ClassUnionStorage.ready_empty typed []
    ClassUnionStorage.ready_empty (fun _ _ => rfl)
  exact ClassFramesRows.publish_congr _ _ _ _ shape reference meaning

end RegexRel.SourceMatch.Trust.ClassLoopFrames
