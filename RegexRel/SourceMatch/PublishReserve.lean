module
public import RegexRel.SourceMatch.PublishInput
public import RegexRel.SourceMatch.BuildOrder

/-! A fixed compilation envelope for bounded pattern text.
The byte calculation charges both copies during relocation and an entire
Unicode label. Stack figures are conditional on the stated frame sizes.
Neither number describes whole-process RSS. -/

@[expose] public section
namespace RegexRel.SourceMatch
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Lift (Wire)
open MatchRelG3Domain (Receipt Certified)
open MatchRelG3CliControl (AnalysisError RunError)
open MatchCLI (Reply)
open MatchConfig (Job Checked request)
open RegexConfig (Selection)
open Public (Time Domain Member Answer)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {cfg : NativeConfig} {header : ByteArray} {t : Time} {states edges ns : Nat}
  {input : Input} {fs : Services I S} {fmt : Format I S}
  {j : Job} {r : Receipt} {sel : Selection} {ext : RegexConfig.Error → String}

namespace SmallNfa

open RustNfaArena (Resources)
open MatchRelC1NfaResource (PlanLayouts FitsLayout requestCeiling)
open MatchRelC1ReverseSeed (stateBytes transitionBytes intervalBytes)

structure Fragment (cfg : NativeConfig) (pattern : String) : Prop where
  size : pattern.utf8ByteSize ≤ 32
  repeats : cfg.policy.maxRepeat ≤ 1

variable {rs : Resources} {pattern : String}

theorem Fragment.scalars (frag : Fragment cfg pattern) : pattern.toList.length ≤ 32 := by
  rw [String.length_toList,← MatchSubjectIdentity.source_length]
  exact (MatchRelA3Counters.scalar_count_le_utf8_bytes pattern).trans frag.size

theorem Fragment.parser (frag : Fragment cfg pattern) : Parse.Ready pattern := by
  exact (Parse.ready_iff _).mpr ⟨frag.size.trans (by decide),frag.scalars.trans (by decide)⟩

theorem Fragment.cost (frag : Fragment cfg pattern) : Build.bound cfg pattern ≤ 102 := by
  have n := frag.scalars
  rw [Build.bound,MatchRelC2InputPatternSlots.inputStateBound,
    MatchRelC2TreePatternSlots.stateBound,max_eq_left frag.repeats]
  simp only [max_self,one_pow,Nat.mul_one]
  omega

theorem layouts {n : Nat} (h : n ≤ 102) : PlanLayouts n (2*n) := by
  constructor <;> simp only [FitsLayout,requestCeiling,stateBytes,transitionBytes] <;> omega

theorem Fragment.space (frag : Fragment cfg pattern)
    (machine : rs.wordMax = MatchRelG3CliEndpoint.wordMax)
    (slots : 102 ≤ rs.stateSlots) (links : 204 ≤ rs.edgeSlots) :
    Build.InputSpace rs cfg pattern := by
  have n := frag.cost
  exact ⟨n.trans slots,n.trans (by rw [machine]; decide),by omega,layouts n⟩

theorem Fragment.stack (frag : Fragment cfg pattern) :
    Parse.stackNeed pattern 4096 131072 ≤ 2^20 ∧ Build.stackBytes pattern 131072 4096 ≤ 2^20 := by
  have n := frag.scalars
  unfold Parse.stackNeed Build.stackBytes
  omega

theorem Fragment.peak (frag : Fragment cfg pattern) : Build.inputBytes cfg pattern ≤ 2^32 := by
  have n := frag.cost
  unfold Build.inputBytes Build.byteBound Build.perRow Build.perEdge requestCeiling
    intervalBytes stateBytes transitionBytes MatchRelC1ReverseSeed.usizeBytes
  omega

structure Covered (rs : Resources) (pattern : String) (r : Receipt) : Prop where
  states : r.analysis.graph.states.length ≤ 102
  links : RustNfaArena.edgeCount r.analysis.graph.states ≤ 204
  parse : Parse.stackNeed pattern 4096 131072 ≤ 2^20
  frames : ∀ child n, Build.Active r.analysis.tree.expr child n →
    n ≤ 34 ∧ 131072 + 4096 * n ≤ 2^20
  arena : ∃ finished : MatchRelC2Compile.Trace.Fragment rs,
    finished.graph = r.analysis.graph ∧
    ∀ old ∈ finished.storage.history.snapshots, ∀ new ∈ finished.storage.history.snapshots,
      ∀ temp, RustNfaArena.labelAdmitted temp = true →
        Build.payload old + Build.payload new + intervalBytes * temp.val.length ≤ 2^32

theorem covered (frag : Fragment cfg j.pattern) (machine : j.rs.wordMax = MatchRelG3CliEndpoint.wordMax)
    (slots : 102 ≤ j.rs.stateSlots) (links : 204 ≤ j.rs.edgeSlots)
    (d : Builtin.Detail files ext j t cfg sel r) : Covered j.rs j.pattern r := by
  have parsed := d.ideal.1
  have enough := (frag.space machine slots links).space parsed
  obtain ⟨g,ran,_,_,_,ev⟩ := from_expr_source_graph machine parsed enough
  rw [Build.run_eq,d.ideal.2.1] at ran
  obtain rfl := Option.some.inj ran
  obtain ⟨a,b⟩ := Build.input_costs (cfg := cfg) parsed j.rs.wordMax
  have n := frag.cost
  refine ⟨ev.states.le.trans (a.trans n),ev.edges.le.trans (b.trans (by omega)),frag.stack.1,?_,?_⟩
  · intro child k active
    exact ⟨(ev.stack _ _ active).trans (Nat.add_le_add_right frag.scalars 2),
      (ev.stack_bytes active 131072 4096).trans frag.stack.2⟩
  · obtain ⟨f,_,same,capacity⟩ := ev.capacity
    refine ⟨f,same,?_⟩
    intro old p new q label valid
    exact (Build.relocation (capacity _ p).2 (capacity _ q).2 valid).trans
      ((Build.input_peak (cfg := cfg) j.rs parsed).trans frag.peak)

end SmallNfa
end RegexRel.SourceMatch
