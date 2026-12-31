import RegexRel.OneReader.BuilderRecResource
import RegexRel.OneReader.FrontendValueBuild

namespace RegexRel.OneReader.BuilderEntry
open RustNfaArena RustNfaCompile
open RustAstAdapter (Expr)
open BuilderLeaves BuilderRec BuilderRecRepeat
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem stepRun {w g pc s c next t} (fuel : Nat)
    (found : g[pc]? = some c) (live : c.last ≠ .ret)
    (moved : advance w c s = some (next,t)) :
    run w g (fuel+1) pc s = run w g fuel next t := by
  simp only [advance,Option.bind_eq_some_iff] at moved
  obtain ⟨m,body,moved⟩ := moved
  simp [run,found,live,body,moved]

/-- The from_expr wrapper itself uses exactly three actual blocks. Child
execution receives its own fuel; no observed trace length is supplied. -/
theorem entry_three {img : Array String} (checked : check img = true)
    (build : BuildCall) (expr : Val) (states : List Val) (a b : Nat)
    (called : build expr (builder []) = some (fragment a b,builder states))
    (extra : Nat) :
    runEntry img (3+extra) build expr = some (nfa states a b) := by
  let s := frame expr
  let t := s.set 3 (vec [])
  let u := (((t.set 2 (builder [])).set 5 (.ref 2 [])).set 2 (builder states)).set 4 (fragment a b)
  let v := ((((u.set 6 (vec states)).set 7 (.nat a)).set 8 (.nat b)).set 0 (nfa states a b))
  have h0 : advance (world build) code[0] s = some (1,t) := rfl
  have hc : build expr (.node "Builder" [.node "slice" []]) = some (fragment a b,builder states) := called
  have h1 : advance (world build) code[1] t = some (2,u) := by
    simp [s,t,u,frame,advance,code,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
      End.next,world,Store.set,builder,vec,hc,fragment]
  have h2 : assignAll (world build) u code[2].body = some v := by
    simp [u,v,advance,code,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,world,Store.set,builder,fragment,nfa,vec]
  unfold runEntry
  rw [if_pos checked]
  change (run (world build) code (3+extra) 0 s).map (· 0) = _
  rw [show 3+extra=(extra+2)+1 by omega,stepRun (extra+2) rfl (by decide) h0,
    show extra+2=(extra+1)+1 by omega,stepRun (extra+1) rfl (by decide) h1]
  simp only [run,show code[2]? = some code[2] from rfl,h2,Option.bind_some]
  rfl

theorem fromExprComputed_model {img : Array String} {r : Resources} {e : Expr}
    (entry : check img = true) (gate : repeatGate img = true) (fit : WordFit r)
    (admitted : SourceAdmissible r.wordMax e) (envelope : BuildEnvelope r [] e) (extra : Nat) :
    runEntry img (3+extra) (fullCall img (bodyFuel e).1 (bodyFuel e).2 (plan r.wordMax e).depth) (encodeFull e) =
      (fromExpr r e).map encodeNfa := by
  obtain ⟨g,ran,_,_,_⟩ := build_exact (plan r.wordMax e).depth r [] e admitted (by omega) (empty_wf r) envelope
  have actual := runFullTree_model gate fit (bodyFuel_full e) ran
  have called : fullCall img (bodyFuel e).1 (bodyFuel e).2 (plan r.wordMax e).depth (encodeFull e) (builder []) =
      some (fragment g.start g.accept,builder (g.states.map stateVal)) := by
    simpa [fullCall,builder,vec,builderVal,arenaVal,BuilderLeaves.vec,nfaVal,fragVal,fragment] using actual
  rw [entry_three entry _ _ _ _ _ called extra,fromExpr,buildFrom,ran]
  rfl

end RegexRel.OneReader.BuilderEntry

namespace RegexRel.OneReader.FrontendValueAdapter
open SourceMatch SourceMatch.Trust SourceMatch.Size RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open BuilderRec BuilderRecRepeat
set_option maxHeartbeats 4000000

/-- Numeric computation of every fuel on the accepted old frontend AST.
Space is the old parsed-tree guard, independent of output graph. The size
error path stops before invoking the builder; the success path takes the
unchanged three-block from_expr wrapper. No existential or caller-chosen
fuel remains. -/
theorem source_value_computed {img : Array String} {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    (parsed : Guarded.parse cfg pattern = .ok tree)
    (space : ArenaPlan.space (ArenaPlan.reserve tree) tree = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (builderGate : repeatGate img = true) (extra : Nat) :
    let e := tree.expr
    let r := ArenaPlan.reserve tree
    runValue img (ParserGroup.modelValue e) cfg.cap.toNat (2*sizeOf e+2)
      (bodyFuel e).1 (bodyFuel e).2 (plan r.wordMax e).depth (3+extra) =
      match required e cfg.cap.toNat with
      | .error why => some (.error why)
      | .ok _ => (SourceMatch.Build.run r tree).map (fun g => .ok (BuilderEntry.encodeNfa g)) := by
  dsimp only
  rw [runValue_eq]
  have width : cfg.cap.toNat < SizeRec.word := cfg.cap.toNat_lt
  have size := SizeRec.checkedRequired_exact img tree.expr cfg.cap.toNat (2*sizeOf tree.expr+1)
    sizeGate width (Nat.le_refl _)
  obtain ⟨fit,envelope⟩ := reserve_fit space
  have admitted : SourceAdmissible (ArenaPlan.reserve tree).wordMax tree.expr := guarded_admitted parsed
  have built := BuilderEntry.fromExprComputed_model entryGate builderGate fit admitted envelope extra
  simp only [SourceMatch.Build.run,SourceMatch.Build.fromExpr_eq,show 2*sizeOf tree.expr+2=(2*sizeOf tree.expr+1)+1 by omega]
  cases result : required tree.expr cfg.cap.toNat with
  | error why => simp [SizedBuilderEntry.run,size,result]
  | ok n => simp [SizedBuilderEntry.run,size,result,built,Option.map_map,Function.comp_def]

/-- The space check is needed only on a successful size outcome. Explicit
size refusals are therefore covered even for trees with an unrepresentable
reserve. -/
theorem source_value_computed_if {img : Array String} {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    (parsed : Guarded.parse cfg pattern = .ok tree)
    (spaceIf : ∀ n, required tree.expr cfg.cap.toNat = .ok n →
      ArenaPlan.space (ArenaPlan.reserve tree) tree = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (builderGate : repeatGate img = true) (extra : Nat) :
    let e := tree.expr
    let r := ArenaPlan.reserve tree
    runValue img (ParserGroup.modelValue e) cfg.cap.toNat (2*sizeOf e+2)
      (bodyFuel e).1 (bodyFuel e).2 (plan r.wordMax e).depth (3+extra) =
      match required e cfg.cap.toNat with
      | .error why => some (.error why)
      | .ok _ => (SourceMatch.Build.run r tree).map (fun g => .ok (BuilderEntry.encodeNfa g)) := by
  cases result : required tree.expr cfg.cap.toNat with
  | error why =>
    dsimp only
    have width : cfg.cap.toNat < SizeRec.word := cfg.cap.toNat_lt
    have size := SizeRec.checkedRequired_exact img tree.expr cfg.cap.toNat (2*sizeOf tree.expr+1)
      sizeGate width (Nat.le_refl _)
    rw [runValue_eq]
    simp only [SizedBuilderEntry.run,show 2*sizeOf tree.expr+2=(2*sizeOf tree.expr+1)+1 by omega,
      size,result]
    rfl
  | ok n =>
    exact source_value_computed parsed (spaceIf n result) sizeGate entryGate builderGate extra

/-- The legacy small-cap route has no separate reserve premise; numeric
space and word fit are consequences of its size success. The same theorem
covers explicit refusal with no successful allocation claim. -/
theorem source_value_computed_small {img : Array String} {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    (parsed : Guarded.parse cfg pattern = .ok tree) (small : cfg.cap.toNat ≤ 2^20)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (builderGate : repeatGate img = true) (extra : Nat) :
    let e := tree.expr
    let r := ArenaPlan.reserve tree
    runValue img (ParserGroup.modelValue e) cfg.cap.toNat (2*sizeOf e+2)
      (bodyFuel e).1 (bodyFuel e).2 (plan r.wordMax e).depth (3+extra) =
      match required e cfg.cap.toNat with
      | .error why => some (.error why)
      | .ok _ => (SourceMatch.Build.run r tree).map (fun g => .ok (BuilderEntry.encodeNfa g)) :=
  source_value_computed_if parsed (fun _ sized => reserve_small sized small) sizeGate entryGate builderGate extra


end RegexRel.OneReader.FrontendValueAdapter
