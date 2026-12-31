import RegexRel.OneReader.BuilderRecEntryFuel

namespace RegexRel.OneReader.MatchSizeBuilderCalls

open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
open RegexRel.MatchRelG3RawNfa (NativeConfig)
set_option maxHeartbeats 3000000

/-- Invoke the actual captured required_states wrapper on the live parser
packet. Its caller gets the raw compiled Result, not a supplied size answer. -/
def requiredRaw (img : Array String) (v : Val) (cap fuel : Nat) : Option Val := do
  let (tree,_) ← FrontendValueAdapter.adapt 100 [] v
  guard (SizeRec.check img && cap < SizeRec.word)
  let s := Store.set (fun _ => .released) 100 tree
  (SizeRec.invoke (SizeRec.world fuel) SizeRec.requiredCode 2 [.ref 100 [],.nat cap] s).map Prod.fst

/-- Invoke the actual from_expr wrapper on the live parser packet. All
external parameters are numeric interpreter budgets. -/
def builderRaw (img : Array String) (v : Val) (B R depth fuel : Nat) : Option Val := do
  let (_,tree) ← FrontendValueAdapter.adapt 100 [] v
  BuilderEntry.runEntry img fuel (BuilderEntry.fullCall img B R depth) tree

theorem requiredRaw_eq (img : Array String) (e : Expr) (cap fuel : Nat) :
    requiredRaw img (ParserGroup.modelValue e) cap fuel = SizeRec.execute img e cap fuel := by
  rw [requiredRaw,FrontendValueAdapter.adapt_exact]
  unfold SizeRec.execute SizeRec.requiredRun SizeRec.initial
  by_cases h : (SizeRec.check img && decide (cap < SizeRec.word)) = true <;>
    simp [h,guard,bind,pure]

theorem requiredRaw_exact (img : Array String) (e : Expr) (cap fuel : Nat)
    (gate : SizeRec.check img = true) (width : cap < SizeRec.word)
    (enough : 2*sizeOf e+1 ≤ fuel) :
    requiredRaw img (ParserGroup.modelValue e) cap (fuel+1) =
      some (SizeRec.outcome (required e cap)) := by
  rw [requiredRaw_eq,SizeRec.required_tree_checked img e cap fuel gate width enough]

theorem builderRaw_exact {img : Array String} {cfg : NativeConfig} {pattern : String}
    {tree : Parsed} (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (space : ArenaPlan.space (ArenaPlan.reserve tree) tree = true)
    (entryGate : BuilderEntry.check img = true) (builderGate : repeatGate img = true)
    (extra : Nat) :
    builderRaw img (ParserGroup.modelValue tree.expr) (bodyFuel tree.expr).1 (bodyFuel tree.expr).2
      (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra) =
        (SourceMatch.Build.run (ArenaPlan.reserve tree) tree).map BuilderEntry.encodeNfa := by
  rw [builderRaw,FrontendValueAdapter.adapt_exact]
  obtain ⟨fit,envelope⟩ := reserve_fit space
  have admitted := guarded_admitted parsed
  simp only [bind,pure,Option.bind_some,SourceMatch.Build.run,SourceMatch.Build.fromExpr_eq]
  exact BuilderEntry.fromExprComputed_model entryGate builderGate fit admitted envelope extra

theorem builderRaw_small {img : Array String} {cfg : NativeConfig} {pattern : String}
    {tree : Parsed} {n : Nat} (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n) (small : cfg.cap.toNat ≤ 2^20)
    (entryGate : BuilderEntry.check img = true) (builderGate : repeatGate img = true)
    (extra : Nat) :
    builderRaw img (ParserGroup.modelValue tree.expr) (bodyFuel tree.expr).1 (bodyFuel tree.expr).2
      (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra) =
        (SourceMatch.Build.run (ArenaPlan.reserve tree) tree).map BuilderEntry.encodeNfa :=
  builderRaw_exact parsed (reserve_small sized small) entryGate builderGate extra

/-- These are the exact two call shapes at Match's bb12 and bb17. In
particular a wrong reference or malformed argument refuses rather than
delegating to the former opaque first-party service. The original caller
store is retained; each captured child invokes in its own frame. -/
def install (w : World) (img : Array String) (sizeFuel B R depth entryFuel : Nat) : World :=
  { w with call := fun name args s =>
      if name == "required_states" then
        match args with
        | [.ref 6 [],.nat cap] => (requiredRaw img (s 6) cap sizeFuel).map fun v => (v,s)
        | _ => none
      else if name == "Nfa::from_expr" then
        match args with
        | [.ref 6 []] => (builderRaw img (s 6) B R depth entryFuel).map fun v => (v,s)
        | _ => none
      else w.call name args s }

theorem installed_required {w : World} {img : Array String} {e : Expr} {s : Store}
    (held : s 6 = ParserGroup.modelValue e) (cap fuel B R depth entryFuel : Nat)
    (gate : SizeRec.check img = true) (width : cap < SizeRec.word)
    (enough : 2*sizeOf e+1 ≤ fuel) :
    (install w img (fuel+1) B R depth entryFuel).call "required_states" [.ref 6 [],.nat cap] s =
      some (SizeRec.outcome (required e cap),s) := by
  simp [install,held,requiredRaw_exact img e cap fuel gate width enough]

theorem installed_builder {w : World} {img : Array String} {cfg : NativeConfig} {pattern : String}
    {tree : Parsed} {n : Nat} {s : Store}
    (held : s 6 = ParserGroup.modelValue tree.expr)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n) (small : cfg.cap.toNat ≤ 2^20)
    (entryGate : BuilderEntry.check img = true) (builderGate : repeatGate img = true)
    (sizeFuel extra : Nat) :
    (install w img sizeFuel (bodyFuel tree.expr).1 (bodyFuel tree.expr).2
      (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra)).call "Nfa::from_expr" [.ref 6 []] s =
      (SourceMatch.Build.run (ArenaPlan.reserve tree) tree).map (fun g => (BuilderEntry.encodeNfa g,s)) := by
  simp [install,held,builderRaw_small parsed sized small entryGate builderGate extra,Option.map_map,Function.comp_def]

theorem wrong_required_owner (w : World) (img : Array String) (f B R d j k cap : Nat)
    (s : Store) (wrong : k ≠ 6) :
    (install w img f B R d j).call "required_states" [.ref k [],.nat cap] s = none := by
  simp [install]
  split <;> simp_all

theorem wrong_builder_owner (w : World) (img : Array String) (f B R d j k : Nat)
    (s : Store) (wrong : k ≠ 6) :
    (install w img f B R d j).call "Nfa::from_expr" [.ref k []] s = none := by
  simp [install]
  split <;> simp_all

theorem unrelated_call (w : World) (img : Array String) (f B R d j : Nat) (name : String)
    (args : List Val) (s : Store) (h₁ : name ≠ "required_states") (h₂ : name ≠ "Nfa::from_expr") :
    (install w img f B R d j).call name args s = w.call name args s := by
  simp [install,h₁,h₂]

end RegexRel.OneReader.MatchSizeBuilderCalls
