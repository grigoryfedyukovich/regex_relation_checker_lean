module

public import RegexRel.SourceMatch.BuiltinAliases
public import RegexRel.SourceMatch.BuiltinAgreement

/-! # Analysis route ledger

The one-based list positions are R01 through R84 in the roadmap.
Only the abstraction arm keeps its inner constructor. Two distinct
alphabets remain distinct rows even when a specific pattern behaves alike. -/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Lift (Wire)
open RegexConfig (Selection)
open Public (Time Domain Member Answer)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {cfg : NativeConfig} {header : ByteArray} {t : Time} {states edges : Nat}
  {input : Input} {fs : Services I S} {fmt : Format I S}

namespace Builtin

abbrev Key := Selection × Alphabet

def rows : List Key := [
  (⟨.automata,.automata,.forward⟩,.ascii),
  (⟨.automata,.automata,.reversed⟩,.ascii),
  (⟨.automata,.automata,.auto⟩,.ascii),
  (⟨.derivatives,.automata,.forward⟩,.ascii),
  (⟨.derivatives,.automata,.reversed⟩,.ascii),
  (⟨.derivatives,.automata,.auto⟩,.ascii),
  (⟨.antimirov,.automata,.forward⟩,.ascii),
  (⟨.antimirov,.automata,.reversed⟩,.ascii),
  (⟨.antimirov,.automata,.auto⟩,.ascii),
  (⟨.automata,.automata,.forward⟩,.unicode),
  (⟨.automata,.automata,.reversed⟩,.unicode),
  (⟨.automata,.automata,.auto⟩,.unicode),
  (⟨.derivatives,.automata,.forward⟩,.unicode),
  (⟨.derivatives,.automata,.reversed⟩,.unicode),
  (⟨.derivatives,.automata,.auto⟩,.unicode),
  (⟨.antimirov,.automata,.forward⟩,.unicode),
  (⟨.antimirov,.automata,.reversed⟩,.unicode),
  (⟨.antimirov,.automata,.auto⟩,.unicode),
  (⟨.reversal,.automata,.forward⟩,.ascii),
  (⟨.reversal,.automata,.reversed⟩,.ascii),
  (⟨.reversal,.automata,.auto⟩,.ascii),
  (⟨.minimized,.automata,.forward⟩,.ascii),
  (⟨.minimized,.automata,.reversed⟩,.ascii),
  (⟨.minimized,.automata,.auto⟩,.ascii),
  (⟨.antichain,.automata,.forward⟩,.ascii),
  (⟨.antichain,.automata,.reversed⟩,.ascii),
  (⟨.antichain,.automata,.auto⟩,.ascii),
  (⟨.hkc,.automata,.forward⟩,.ascii),
  (⟨.hkc,.automata,.reversed⟩,.ascii),
  (⟨.hkc,.automata,.auto⟩,.ascii),
  (⟨.portfolio,.automata,.forward⟩,.ascii),
  (⟨.portfolio,.automata,.reversed⟩,.ascii),
  (⟨.portfolio,.automata,.auto⟩,.ascii),
  (⟨.reversal,.automata,.forward⟩,.unicode),
  (⟨.reversal,.automata,.reversed⟩,.unicode),
  (⟨.reversal,.automata,.auto⟩,.unicode),
  (⟨.minimized,.automata,.forward⟩,.unicode),
  (⟨.minimized,.automata,.reversed⟩,.unicode),
  (⟨.minimized,.automata,.auto⟩,.unicode),
  (⟨.antichain,.automata,.forward⟩,.unicode),
  (⟨.antichain,.automata,.reversed⟩,.unicode),
  (⟨.antichain,.automata,.auto⟩,.unicode),
  (⟨.hkc,.automata,.forward⟩,.unicode),
  (⟨.hkc,.automata,.reversed⟩,.unicode),
  (⟨.hkc,.automata,.auto⟩,.unicode),
  (⟨.portfolio,.automata,.forward⟩,.unicode),
  (⟨.portfolio,.automata,.reversed⟩,.unicode),
  (⟨.portfolio,.automata,.auto⟩,.unicode),
  (⟨.abstraction,.automata,.forward⟩,.ascii),
  (⟨.abstraction,.automata,.reversed⟩,.ascii),
  (⟨.abstraction,.automata,.auto⟩,.ascii),
  (⟨.abstraction,.minimized,.forward⟩,.ascii),
  (⟨.abstraction,.minimized,.reversed⟩,.ascii),
  (⟨.abstraction,.minimized,.auto⟩,.ascii),
  (⟨.abstraction,.derivatives,.forward⟩,.ascii),
  (⟨.abstraction,.derivatives,.reversed⟩,.ascii),
  (⟨.abstraction,.derivatives,.auto⟩,.ascii),
  (⟨.abstraction,.antimirov,.forward⟩,.ascii),
  (⟨.abstraction,.antimirov,.reversed⟩,.ascii),
  (⟨.abstraction,.antimirov,.auto⟩,.ascii),
  (⟨.abstraction,.antichain,.forward⟩,.ascii),
  (⟨.abstraction,.antichain,.reversed⟩,.ascii),
  (⟨.abstraction,.antichain,.auto⟩,.ascii),
  (⟨.abstraction,.hkc,.forward⟩,.ascii),
  (⟨.abstraction,.hkc,.reversed⟩,.ascii),
  (⟨.abstraction,.hkc,.auto⟩,.ascii),
  (⟨.abstraction,.automata,.forward⟩,.unicode),
  (⟨.abstraction,.automata,.reversed⟩,.unicode),
  (⟨.abstraction,.automata,.auto⟩,.unicode),
  (⟨.abstraction,.minimized,.forward⟩,.unicode),
  (⟨.abstraction,.minimized,.reversed⟩,.unicode),
  (⟨.abstraction,.minimized,.auto⟩,.unicode),
  (⟨.abstraction,.derivatives,.forward⟩,.unicode),
  (⟨.abstraction,.derivatives,.reversed⟩,.unicode),
  (⟨.abstraction,.derivatives,.auto⟩,.unicode),
  (⟨.abstraction,.antimirov,.forward⟩,.unicode),
  (⟨.abstraction,.antimirov,.reversed⟩,.unicode),
  (⟨.abstraction,.antimirov,.auto⟩,.unicode),
  (⟨.abstraction,.antichain,.forward⟩,.unicode),
  (⟨.abstraction,.antichain,.reversed⟩,.unicode),
  (⟨.abstraction,.antichain,.auto⟩,.unicode),
  (⟨.abstraction,.hkc,.forward⟩,.unicode),
  (⟨.abstraction,.hkc,.reversed⟩,.unicode),
  (⟨.abstraction,.hkc,.auto⟩,.unicode)]

def key (s : Selection) (a : Alphabet) : Key := (representative s,a)

def countWorker (w : RustPublicMembership.Implementation) : Nat :=
  (rows.filter fun k => MatchOrient.worker k.1.backend == w).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem ledger :
    rows.length = 84 ∧ rows.Nodup ∧ countWorker .nfa = 72 ∧
    countWorker .derivative = 6 ∧ countWorker .antimirov = 6 ∧
    rows.all (fun k => decide (key k.1 k.2 = k)) = true := by
  decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 12000 in
theorem covers : Cases.matrix.all (fun k => decide (key k.1 k.2 ∈ rows)) = true := by
  decide +kernel

theorem unique_row (s : Selection) (a : Alphabet) : rows.count (key s a) = 1 := by
  have hit : (s,a) ∈ Cases.matrix :=
    List.mem_product.mpr ⟨MatchRelG3CliInnerAliases.all_decoded_choices s,by cases a <;> simp⟩
  have member : key s a ∈ rows := of_decide_eq_true (List.all_eq_true.mp covers _ hit)
  exact ledger.2.1.count.trans (ite_eq_left member)

theorem represented {k : Key} (mem : k ∈ rows) :
    key k.1 k.2 = k ∧ Cases.matrix.count k = 1 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp ledger.2.2.2.2.2 _ mem),Cases.once k.1 k.2⟩

theorem analysis_coverage (s : Selection) (a : Alphabet) :
    rows.length = 84 ∧ Cases.matrix.length = 324 ∧ Cases.matrix.count (s,a) = 1 ∧
    rows.count (key s a) = 1 :=
  ⟨ledger.1,Cases.matrix_size,Cases.once s a,unique_row s a⟩

end Builtin

theorem builtin_analysis_routes (pin : BuiltinPin.load files = some p)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (domain : Domain (input.job fs states edges).rs t cfg input.pattern input.subject) :
    let s := input.options.selection
    let rep := Builtin.key s cfg.alphabet
    let rs := (input.job fs states edges).rs
    let args := cfg.request input.pattern input.subject
    let wire := Builtin.analyze files rs t cfg rep.1 input.pattern input.subject
    Builtin.Cases.matrix.count (s,cfg.alphabet) = 1 ∧ Builtin.rows.count rep = 1 ∧
    MatchRelG3CliInnerAliases.factoryRoute rep.1 = MatchRelG3CliInnerAliases.factoryRoute s ∧
    Orient.runtime rep.1 args = Orient.runtime s args ∧
    Builtin.configured files states edges t input fs fmt = .ok (header,wire) ∧
    Builtin.Result files (input.errorText fs fmt) (input.job fs states edges) t cfg s wire := by
  dsimp only [Builtin.key]
  obtain ⟨factory,metadata,call,_⟩ := Builtin.representative_alias files (input.job fs states edges).rs
    t cfg input.options.selection input.pattern input.subject
  rw [call]
  exact ⟨Builtin.Cases.once ..,Builtin.unique_row ..,factory,metadata,
    Builtin.selected _ _ _ _ start,Builtin.selected_result pin start domain⟩

end RegexRel.SourceMatch
