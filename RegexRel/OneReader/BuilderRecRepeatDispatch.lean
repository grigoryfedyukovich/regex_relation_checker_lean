import RegexRel.OneReader.BuilderRecRepeatWorld

namespace RegexRel.OneReader.BuilderRecRepeat
open BuilderRec BuilderBuildCapture BuilderBuildLeaf BuilderLeaves
open EscapeLiteral (Within)
open Decimal (readRef)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def boxRef : Val := .ref exprOwner [0,0,1]
def boxed (body : Val) (address : Nat := 8) : Val :=
  .node "Box" [.boxPointer "ast::Expr" address exprOwner [0,0,1],body]
def repeatTree (body : Val) (lo : Nat) (hi : Option Nat) (sp : Val) (address : Nat := 8) : Val :=
  expr (.node "Repeat" [boxed body address,.nat lo,optWord hi]) sp

/-- The Box token has logical owner/path provenance. The aligned non-null
address is an E3 service token, not a claim about any native process address.
The captured MIR still carries out its actual casts and both checks. -/
def dispatchWorld (img : Array String) (child : Child) (repeatFuel : Nat) : World :=
  { recWorld img child with
    const := fun name => if name = layoutName "ast::Expr" "ALIGN" then some (.nat 8) else (recWorld img child).const name
    call := fun name args s => do
      match name,args with
      | "nfa::Builder::repeat",[.ref owner [],r,.nat lo,hi] => do
        guard (owner = builderOwner)
        let tree ← readRef s r
        let upper ← match hi with
          | .node "None" [] => some none
          | .node "Some" [.nat m] => some (some m)
          | _ => none
        let (out,next) ← runRepeat img child repeatFuel (s owner) tree lo upper
        return (out,s.set owner next)
      | _,_ => (recWorld img child).call name args s }

def runDispatch (img : Array String) (child : Child) (repeatFuel blockFuel : Nat) (owner tree : Val) : Option (Val × Val) := do
  guard (repeatGate img)
  let g ← buildRead
  let t ← run (dispatchWorld img child repeatFuel) g blockFuel 0 (buildFrame owner tree)
  return (t 0,t builderOwner)

/-- The actual 52317 Repeat arm passes the selected body, bound option and
updated owner through to 52661, after executing its Box validation path. -/
theorem dispatch_checked {img child repeatFuel owner body lo hi sp result final}
    (cap : repeatGate img = true)
    (built : runRepeat img child repeatFuel owner body lo hi = some (result,final)) : ∀ extra,
    runDispatch img child repeatFuel (5+extra) owner (repeatTree body lo hi sp) = some (result,final) := by
  intro extra
  let f := buildFrame owner (repeatTree body lo hi sp)
  let a := (f.set 3 (.ref exprOwner [0])).set 4 (.nat 5)
  let b := ((((((((((a.set 50 (.ref exprOwner [0,0])).set 51 (.ref exprOwner [0,1])).set 52 (.ref exprOwner [0,2])).set 56 (boxed body)).set 57 (.rawPointer 8 8 exprOwner [0,0,1])).set 58 (.erasedPointer 8)).set 59 (.nat 8)).set 60 (.nat 7)).set 61 (.nat 0)).set 62 (.bool true))
  let c := ((((b.set 63 (.erasedPointer 8)).set 64 (.nat 8)).set 65 (.bool false)).set 66 (.bool false)).set 67 (.bool true)
  let cc := ((c.set 53 boxRef).set 54 (.nat lo)).set 55 (optWord hi)
  let d := (cc.set builderOwner final).set 0 result
  have h0 : advance (dispatchWorld img child repeatFuel) buildCode[0] f = some (2,a) := rfl
  have h2 : advance (dispatchWorld img child repeatFuel) buildCode[2] a = some (39,b) := rfl
  have h39 : advance (dispatchWorld img child repeatFuel) buildCode[39] b = some (40,c) := rfl
  have hcall : (dispatchWorld img child repeatFuel).call "nfa::Builder::repeat"
      [builderRef,boxRef,.nat lo,optWord hi] cc = some (result,cc.set builderOwner final) := by
    have held : cc builderOwner = owner := rfl
    have read : readRef cc boxRef = some body := rfl
    cases hi with
    | none =>
      change (do guard (builderOwner = builderOwner)
                 let tree ← readRef cc boxRef
                 let (out,next) ← runRepeat img child repeatFuel (cc builderOwner) tree lo none
                 return (out,cc.set builderOwner next)) = _
      simp [guard,built,held,read]
    | some m =>
      change (do guard (builderOwner = builderOwner)
                 let tree ← readRef cc boxRef
                 let (out,next) ← runRepeat img child repeatFuel (cc builderOwner) tree lo (some m)
                 return (out,cc.set builderOwner next)) = _
      simp [guard,built,held,read]
  have h40 : advance (dispatchWorld img child repeatFuel) buildCode[40] c = some (38,d) := by
    change ((dispatchWorld img child repeatFuel).call "nfa::Builder::repeat"
      [builderRef,boxRef,.nat lo,optWord hi] cc).bind (fun (v,t) => some (38,t.set 0 v)) = _
    rw [hcall]; rfl
  have ran : Within (dispatchWorld img child repeatFuel) buildCode 5 0 f
      (fun t => t 0 = result ∧ t builderOwner = final) :=
    Within.back rfl (by decide) h0 (Within.back rfl (by decide) h2
      (Within.back rfl (by decide) h39 (Within.back rfl (by decide) h40
        (Within.done rfl rfl rfl (by simp [d,builderOwner,Store.set])))))
  have checked : buildCheck img = true := by
    have ok := (Bool.and_eq_true_iff.mp cap).1
    simp only [gate,Bool.and_eq_true] at ok
    exact ok.1.1.1.1.1
  obtain ⟨t,⟨out,own⟩,ran⟩ := ran
  have ran' := run_add_fuel ran extra
  unfold runDispatch
  rw [cap,buildLowered checked]
  simp [guard,ran',f,out,own]

end RegexRel.OneReader.BuilderRecRepeat
