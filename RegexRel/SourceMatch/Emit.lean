module

public import RegexRel.SourceMatch.EmitSite

/-! Source-indexed publication. Success of a formatting service and
delivery by a stream are independent. Only the latter governs whether
all requested bytes appear on the stream. -/

@[expose] public section
namespace RegexRel.SourceMatch.Emit

open PublicPin (Bound)
open ProcessPin (Files load)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format defaultRule)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliControl (AnalysisError RunError OutputChannel)
open MatchCLI (Reply Process)

theorem returns_iff (io : Service) (s : Script) :
    Returns io (calls s) ↔ ∀ f, (play io s).stop ≠ .abort f := by
  constructor
  · intro ok f abort
    obtain ⟨prior,site,frame,n,⟨later,h⟩,_,bad⟩ := (first_iff io s f).mp abort
    rw [h] at ok
    have earlier := ok (.write site frame) (List.mem_append.mpr (.inr (.head _)))
    rw [response, bad] at earlier
    contradiction
  · induction s with
    | exit | unavailable => intro _ _ hm; contradiction
    | step a k ih =>
      intro no
      have h : (response io a).fault = none := by
        cases eq : (response io a).fault with
        | none => rfl
        | some f =>
          apply False.elim (no f _)
          rw [play]
          simp only [eq]
      rw [step_return h] at no
      intro b mem
      rw [calls] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact h
      · exact ih () no b mem

theorem pinned_abort {f : Files} {p} (pin : load f = some p)
    (input : Input) (fs : Services I S) (fmt : Format I S) (analyze : Analyze) (render : Render)
    (args : List String) (io : Service) (fault : Fault) :
    (run io input fs fmt analyze render args).stop = .abort fault ↔
      ∃ prior site frame n,
        First io (program input fs fmt analyze render args) prior site frame fault n ∧
        (∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
          Bound site.owner (Artifact.rows text)) ∧
        site.call = some (printInstruction site.registers site.channel) ∧
        site.template = some (templateInstruction site.registers site.newline) ∧
        run io input fs fmt analyze render args =
          ⟨record io prior ++ [(.write site frame, .abort fault n)], .abort fault⟩ ∧
        observe (run io input fs fmt analyze render args) = none ∧
        ∀ ch, stream ch (run io input fs fmt analyze render args).events =
          stream ch (record io prior) ++
            (if site.channel = ch then frame.extract 0 n else ByteArray.empty) := by
  constructor
  · intro h
    obtain ⟨prior,site,frame,n,first⟩ := (first_iff io _ fault).mp h
    obtain ⟨bound,call,template⟩ := pinned_write pin site
    exact ⟨prior,site,frame,n,first,bound,call,template,first_trace first,abort_no_exit _ h,
      fun ch => (first_bytes first ch).1⟩
  · rintro ⟨_,_,_,_,first,_⟩
    rw [run, first_trace first]

theorem pinned_returned {f : Files} {p} (pin : load f = some p)
    (input : Input) (fs : Services I S) (fmt : Format I S) (analyze : Analyze) (render : Render)
    (args : List String) (io : Service)
    (returns : Returns io (calls (program input fs fmt analyze render args))) :
    run io input fs fmt analyze render args =
      ⟨record io (calls (program input fs fmt analyze render args)),
        (run good input fs fmt analyze render args).stop⟩ ∧
    ∀ site frame receipt,
      (Action.write site frame, receipt) ∈ (run io input fs fmt analyze render args).events →
      io site frame = receipt ∧ receipt.fault = none ∧
      (∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
        Bound site.owner (Artifact.rows text)) ∧
      site.call = some (printInstruction site.registers site.channel) ∧
      site.template = some (templateInstruction site.registers site.newline) := by
  refine ⟨returning_trace returns, ?_⟩
  rw [run, returning_trace returns]
  intro site frame receipt mem
  obtain ⟨a,inside,eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨rfl,returns _ inside,pinned_write pin site⟩

/-- Control for a write that splits a Unicode scalar. The attempted
frame contains both UTF-8 bytes and LF. The observation contains only
the first byte. The subsequent exit is unreachable. -/
theorem broken_pipe_control :
    let frame := ByteArray.mk #[195,169,10]
    let io : Service := fun _ _ => .abort .brokenPipe 1
    let t := play io (.step (.write .text frame) fun _ => .exit 0)
    t.stop = .abort .brokenPipe ∧ observe t = none ∧
      stream .stdout t.events = ByteArray.mk #[195] ∧ stream .stderr t.events = .empty := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A successful return and a fully delivered frame are distinguishable. -/
theorem short_control :
    let frame := ByteArray.mk #[89,69,83,10]
    let io : Service := fun _ _ => .short 2
    let s := Script.step (.write .text frame) fun _ => .exit 0
    (play io s).stop = (play good s).stop ∧
      stream .stdout (play io s).events ≠ stream .stdout (play good s).events := by
  refine ⟨rfl,fun h => ?_⟩
  have he : (2 : Nat) = 4 := congrArg ByteArray.size h
  contradiction

end RegexRel.SourceMatch.Emit
