module

public import RegexRel.SourceMatch.BuiltinQualified
public import RegexRel.SourceMatch.NfaReserve
public import RegexRel.SourceMatch.BuildOrder
public import RegexRel.SourceMatch.OrientOperands

/-! Shared builder, reversal and validator resources. The graph figures
cover layout payloads during vector relocation. The result identifies
whose graph and whose subject are used by each phase. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources edgeCount)
open RustParserRecursive (Parsed)
open RegexConfig (Selection)
open MatchOrient (Mode mode send)
open Public (Time)
open MatchRelG3Domain (Receipt)
open MatchArena (routedGraph)
open MatchConfig (Job)

variable {files : BuiltinPin.Files} {ext : RegexConfig.Error → String}
  {j : Job} {r : Receipt} {t : Time} {cfg : NativeConfig} {sel : Selection}

/-- Combines requested bytes for original graph storage, relocated
destination storage, and one owned temporary label. -/
def graphBytes (cfg : NativeConfig) (pattern : String) (direction : Mode) : Nat :=
  match direction with
  | .reversed => 2 * Build.inputBytes cfg pattern
  | .forward | .auto => Build.inputBytes cfg pattern

theorem shared_graph_bytes (detail : Builtin.Detail files ext j t cfg sel r) :
    Build.peakBytes j.rs r.analysis.tree ≤ graphBytes cfg j.pattern (mode sel.orientation) ∧
    Build.payload r.analysis.graph.states +
      (if mode sel.orientation = .reversed
       then Build.payload (routedGraph r.analysis.graph (mode sel.orientation)).states else 0) ≤
        graphBytes cfg j.pattern (mode sel.orientation) ∧
    (mode sel.orientation = .reversed →
      Orient.graphPeak j.rs r.analysis.tree ≤ graphBytes cfg j.pattern (mode sel.orientation)) := by
  have compileBytes := Build.input_peak (cfg := cfg) j.rs detail.ideal.1
  have built := detail.oriented.build
  have original := Build.payload_bound detail.oriented.valid.toArenaWF built.states.le built.edges.le
  change Build.payload r.analysis.graph.states ≤ Build.plannedBytes j.rs r.analysis.tree at original
  have two := detail.oriented.memory.retained
  have planned : Build.plannedBytes j.rs r.analysis.tree ≤ Build.peakBytes j.rs r.analysis.tree := by
    unfold Build.peakBytes
    omega
  cases oriented : mode sel.orientation <;> simp only [graphBytes, reduceCtorEq,
    ite_true, ite_false, Nat.add_zero, false_implies, true_implies, eq_self, and_true]
  · exact ⟨compileBytes,original.trans (planned.trans compileBytes)⟩
  · rw [oriented] at two
    unfold Orient.graphPeak
    omega
  · exact ⟨compileBytes,original.trans (planned.trans compileBytes)⟩

/-- All three worker families have the same signed byte cursor after
orientation. Geometric string growth uses the separate 2^62 guard. -/
theorem shared_subject (domain : Public.Domain j.rs t cfg j.pattern j.subject) :
    (send (mode sel.orientation) j.subject).utf8ByteSize = j.subject.utf8ByteSize ∧
    (send (mode sel.orientation) j.subject).utf8ByteSize < 2^63 ∧
    (send (mode sel.orientation) j.subject).length = j.subject.length := by
  exact ⟨Orient.send_bytes ..,(Orient.send_bytes ..).trans_lt domain.subjectBytes,Orient.length_send ..⟩

def reversalBytes (s : String) : Nat := s.utf8ByteSize + 2 * max 8 (2 * s.utf8ByteSize)

/-- Count both destination buffers along with the original byte string.
The encoded character fits in the proposed destination reservation. -/
theorem reversal_request {s : String} {old next used extra : Nat}
    (need : used + extra ≤ (send .reversed s).utf8ByteSize)
    (full : old < used + extra)
    (grow : next ≤ max 8 (max (used + extra) (2 * old)))
    (width : s.utf8ByteSize ≤ 2^62) :
    s.utf8ByteSize + old + next ≤ reversalBytes s ∧
    MatchRelC1NfaResource.FitsLayout 1 next := by
  have bytes : s.utf8ByteSize < 2^63 := by omega
  have request := (Orient.text_append bytes .reversed need).2.2 width old next full grow
  rw [Orient.send_bytes] at need
  refine ⟨?_,request.1⟩
  unfold reversalBytes
  omega

/-- The independent validator uses the original graph while its own
subset/closure buffers and a report copy of the original subject are
live. The reserve is obtained from the parser policy and input alone. -/
theorem validator_bytes (detail : Builtin.Detail files ext j t cfg sel r)
    (buffers : NfaReserve.Buffers r.analysis.graph.states.length) :
    Build.payload r.analysis.graph.states + buffers.bytes + j.subject.utf8ByteSize + 11 ≤
      graphBytes cfg j.pattern (mode sel.orientation) +
        NfaReserve.scratch (Build.bound cfg j.pattern) + j.subject.utf8ByteSize + 11 := by
  have graph := (shared_graph_bytes detail).2.1
  have original : Build.payload r.analysis.graph.states ≤ graphBytes cfg j.pattern (mode sel.orientation) :=
    (Nat.le_add_right _ _).trans graph
  have layout := NfaReserve.scratch_bound buffers
  have parsed := (Build.input_costs (cfg := cfg) detail.ideal.1 j.rs.wordMax).1
  have states := detail.oriented.build.states.le.trans parsed
  have growth := MatchRelC1NfaResource.request_ceiling_mono (minimum := 4) states
  unfold NfaReserve.scratch at layout ⊢
  omega

/-- With the known builder plan ceilings, the auxiliary NFA envelope
takes only input widths and the ordinary checked analysis domain. -/
theorem oriented_nfa_envelope (detail : Builtin.Detail files ext j t cfg sel r)
    (domain : Public.Domain j.rs t cfg j.pattern j.subject)
    (nodes : RustNfaCompile.stateCost j.rs.wordMax r.analysis.tree.expr ≤ 2^24)
    (edges : RustNfaCompile.edgeCost j.rs.wordMax r.analysis.tree.expr ≤ 2^32)
    (bytes : j.subject.utf8ByteSize ≤ 2^30) :
    NfaReserve.Envelope j.rs
      (Public.invocation j.rs t.worker cfg
        (routedGraph r.analysis.graph (mode sel.orientation)) (send (mode sel.orientation) j.subject)) := by
  have wf := MatchRelC1ReverseSeed.routedWF detail.oriented.valid (mode sel.orientation)
  have counts := detail.oriented.memory.counts
  refine ⟨wf,wf.stateSlots,?_,?_,?_,cfg.cap.toNat_lt,cfg.deadline.toNat_lt,?_⟩
  · simpa only [Public.invocation, counts.1] using detail.oriented.build.states.le.trans nodes
  · simpa only [Public.invocation, counts.2] using detail.oriented.build.edges.le.trans edges
  · simpa only [Public.invocation, Orient.send_bytes] using bytes
  · intro i within
    apply domain.time.duration i
    simpa only [Public.invocation, Orient.length_send] using within

theorem oriented_nfa_reserve {p : MatchRelA1MirDecode.Lookup}
    (pin : BuiltinPin.load files = some p)
    (detail : Builtin.Detail files ext j t cfg sel r)
    (domain : Public.Domain j.rs t cfg j.pattern j.subject)
    (nodes : RustNfaCompile.stateCost j.rs.wordMax r.analysis.tree.expr ≤ 2^24)
    (edges : RustNfaCompile.edgeCost j.rs.wordMax r.analysis.tree.expr ≤ 2^32)
    (bytes : j.subject.utf8ByteSize ≤ 2^30) :
    let m := mode sel.orientation
    let x := Public.invocation j.rs t.worker cfg
      (routedGraph r.analysis.graph m) (send m j.subject)
    ∃ report out o, NfaEvidence files.publicFiles.nfa binary (Edges.packed false)
      Public.collisions x 64 report out o ∧ NfaReserve.Bound x Public.collisions report out ∧
      ((MatchOrient.worker sel.backend = .nfa) → MatchOrient.receive m out.live.report.raw = r.analysis.raw) := by
  dsimp only
  have envelope := oriented_nfa_envelope detail domain nodes edges bytes
  obtain ⟨report,out,o,evidence,live,_⟩ :=
    NfaReserve.source (BuiltinPin.nfa_bound pin) envelope Public.collisions false
  refine ⟨report,out,o,evidence,live,?_⟩
  intro selected
  have called := detail.worker
  rw [detail.oriented.dispatches, selected] at called
  have executed := evidence.executed
  rw [NfaPin.sourceWorker, (NfaPin.methods_linked (BuiltinPin.nfa_bound pin) binary_valid
    (Edges.packed_valid envelope.wf false) j.rs.stateSlots).1, Option.map_some] at executed
  have ran := Option.some.inj executed
  change ((Timed.run (Seen.calls Public.collisions) (Edges.methods binary (Edges.packed false))
    (Public.invocation j.rs t.worker cfg (routedGraph r.analysis.graph (mode sel.orientation))
      (send (mode sel.orientation) j.subject))).toOption.map (·.live.report.raw)).map
    (MatchOrient.receive (mode sel.orientation)) = some r.analysis.raw at called
  rw [ran] at called
  exact Option.some.inj called

end RegexRel.SourceMatch.Resource
