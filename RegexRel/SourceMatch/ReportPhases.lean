module

public import RegexRel.SourceMatch.ReportTamper
public import RegexRel.SourceMatch.PublicTime

/-!
# Validation events and the public clock supply

Regain worker instants from actual elapsed reads and the worker origin.
The terminal measurement is distinct from every poll. A validation
observation carries the consumed byte trace, but only the start and
elapsed operations consume clock events. No validation time is read on
either resource stop.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3RawNfa (NativeConfig parameters observedRaw resultRecord)
open MatchJSON (Measured)

variable {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup} {f : Service}
  {mem : Edges.Memory} {hash : Seen.Hash} {x : MatchRelC3Timed.Invocation} {stride : Nat}
  {r : RustNfaMatch.Report} {out : Timed.Output Seen.Table} {o : MatchRelA4.Observation}

namespace Report

open Public (Time)
open MatchSource (millis nanos)
open RustNfaMatch (Stop)

def workerTag : Timed.Read → Public.Event
  | .poll _ => .poll
  | .terminal _ => .terminal

def workerStamp (t : Time) : Timed.Read → Nat
  | .poll ns | .terminal ns => t.worker.start + ns

def validationTag : Event → Option Public.Event
  | .start => some .validateNow
  | .elapsed _ => some .validateRead
  | _ => none

def elapsedMs : Event → Option Nat
  | .elapsed ms => some ms
  | _ => none

def terminalMs : Timed.Read → Option Nat
  | .poll _ => none
  | .terminal ns => some (millis ns)

def clockEvents (out : Timed.Output Seen.Table) (trace : List Event) : List Public.Event :=
  [.parseNow, .parseRead, .buildNow, .buildRead, .workerNow] ++
    (out.trace.flatMap Timed.Action.reads).map workerTag ++ trace.filterMap validationTag

def clockInstants (t : Time) (out : Timed.Output Seen.Table) (trace : List Event) : List Nat :=
  [t.parseStart, t.parseEnd, t.buildStart, t.buildEnd, t.worker.start] ++
    (out.trace.flatMap Timed.Action.reads).map (workerStamp t) ++
    (trace.filterMap validationTag).map (t.stamp (out.live.elapsedReads - 1))

theorem validation_events (x : MatchRelC3Timed.Invocation) (timing : Measured)
    (o : MatchRelA4.Observation) (stop : Stop) :
    (expectedEvents x timing o stop).filterMap validationTag = Public.validationEvents stop := by
  cases stop <;> rfl

theorem validation_durations (t : Time) (x : MatchRelC3Timed.Invocation)
    (o : MatchRelA4.Observation) (r : RustNfaMatch.Report) :
    (expectedEvents x t.measured o r.stop).filterMap elapsedMs =
      match r.stop with
      | .decided _ => [millis (t.validationEnd r.polls - t.validationStart r.polls)]
      | _ => [] := by
  rw [(Public.validation_exact t r.polls).2.2]
  cases r.stop <;> rfl

theorem worker_events (e : NfaEvidence files f mem hash x stride r out o) :
    (out.trace.flatMap Timed.Action.reads).map workerTag =
      List.replicate r.polls Public.Event.poll ++ [.terminal] := by
  rw [e.timed.reads]
  simp [Timed.observed, List.map_map, Function.comp_def, workerTag]

theorem worker_instants (t : Time) (supply : x.samples = t.worker)
    (e : NfaEvidence files f mem hash x stride r out o) :
    (out.trace.flatMap Timed.Action.reads).map (workerStamp t) =
      (List.range r.polls).map t.worker.stamps ++ [t.worker.stamps r.polls] := by
  have read (i : Nat) : t.worker.start + nanos t.worker i = t.worker.stamps i := by
    exact Nat.add_sub_of_le (t.worker.afterStart i)
  rw [e.timed.reads]
  simp [Timed.observed, List.map_map, Function.comp_def, workerStamp, supply,
    read, List.range_eq_range']

theorem terminal_unique (e : NfaEvidence files f mem hash x stride r out o) :
    (out.trace.flatMap Timed.Action.reads).filterMap terminalMs = [MatchSource.clock x.samples r.polls] := by
  rw [e.timed.reads]
  simp [Timed.observed, List.filterMap_map, Function.comp_def, terminalMs, MatchSource.clock]

theorem clock_events (timing : Measured) (e : NfaEvidence files f mem hash x stride r out o) :
    clockEvents out (expectedEvents x timing o r.stop) = Public.events r.polls r.stop := by
  rw [clockEvents, worker_events e, validation_events]
  simp only [Public.events, List.append_assoc]

theorem clock_instants (t : Time) (supply : x.samples = t.worker)
    (e : NfaEvidence files f mem hash x stride r out o) :
    clockInstants t out (expectedEvents x t.measured o r.stop) = Public.instants t r.polls r.stop := by
  rw [clockInstants, worker_instants t supply e, validation_events, e.services.reads]
  simp only [Public.instants, Nat.add_sub_cancel, List.append_assoc]

theorem phase_reads (cfg : NativeConfig) (timing : Measured)
    (e : NfaEvidence files f mem hash x stride r out o) :
    let y := resultRecord cfg timing x.graph x.samples x.subject r
    (out.trace.flatMap Timed.Action.reads).filterMap terminalMs = [y.phases.backend] ∧
      (expectedEvents x timing o r.stop).filterMap elapsedMs =
        (match r.stop with
        | .decided _ => [y.phases.validate]
        | _ => []) ∧
      y.phases.validate = ((expectedEvents x timing o r.stop).filterMap elapsedMs).headD 0 := by
  dsimp only
  rw [(timing_fields cfg timing x r).1, terminal_unique e]
  cases r.stop <;> exact ⟨rfl, rfl, rfl⟩

theorem source_clock_trace (pin : NfaPin.load files = some p)
    (cfg : NativeConfig) (t : Time) (supply : x.samples = t.worker) (width : PhasesFit t.measured)
    (e : NfaEvidence files f mem hash x stride r out o) :
    ((draft cfg t.measured x.graph x.subject out.live.report).bind
        (traced (Edges.methods f mem) t.measured x.graph x.slots x.subject)).map
        (fun (trace, y, checked) =>
          (clockEvents out trace, clockInstants t out trace, trace.filterMap elapsedMs, y, checked)) =
      some (Public.events r.polls r.stop, Public.instants t r.polls r.stop,
        (match r.stop with
        | .decided _ => [millis (t.validationEnd r.polls - t.validationStart r.polls)]
        | _ => []),
        resultRecord cfg t.measured x.graph x.samples x.subject r, .ok ()) := by
  rw [source_trace pin cfg t.measured width e, Option.map_some]
  dsimp only
  rw [clock_events t.measured e, clock_instants t supply e, validation_durations]

end Report
end RegexRel.SourceMatch
