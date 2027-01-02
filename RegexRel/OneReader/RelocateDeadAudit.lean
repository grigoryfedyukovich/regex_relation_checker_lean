import RegexRel.OneReader.RelocateDeadLocal

/-! Check the part of a capture that may execute before initialization.
The certificate is a set of control locations closed under the outgoing
edges that have not yet initialized the declared return local. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def avoidsPlace (r : Nat) (p : Loc) : Bool :=
  p.base != r && p.path.all (fun step => match step with | .index i => i != r | _ => true)

def avoidsArg (r : Nat) : Arg → Bool
  | .at p => avoidsPlace r p
  | _ => true

def avoidsRhs (r : Nat) : Rhs → Bool
  | .use a => avoidsArg r a
  | .ref p | .disc p => avoidsPlace r p
  | .cast k a => (match k with | .unsize _ => false | _ => true) && avoidsArg r a
  | .op _ xs | .make _ xs => xs.all (avoidsArg r)
  | .wordOp _ _ a b => avoidsArg r a && avoidsArg r b

def fragmentDest (r : Nat) (p : Loc) : Bool := decide (p = wholeLocal r) || avoidsPlace r p

def avoidsEnd (r : Nat) (e : End) : Bool :=
  match e with
  | .call p _ a _ => fragmentDest r p && a.all (avoidsArg r)
  | .drop p _ => avoidsPlace r p
  | .switch a .. | .check _ a _ => avoidsArg r a
  | .ret => false
  | .goto _ | .stop => true

def endInitializes (r : Nat) : End → Bool
  | .call p .. => decide (p = wholeLocal r)
  | _ => false

def deadAudit (r : Nat) (ready : Nat → Bool) (g : List Code) : Bool :=
  (List.range g.length).all fun pc =>
    if ready pc then
      match g[pc]? with
      | none => false
      | some c =>
        c.body.all (fun (p,a) => fragmentDest r p && avoidsRhs r a) &&
          (c.body.any (assignmentWrites r) ||
            (avoidsEnd r c.last && (endInitializes r c.last || (successors c.last).all ready)))
    else true

variable {ρ : Map} {r : Nat}

private theorem avoided_place {p : Loc} (full : Loc.Fixed ρ p)
    (ok : avoidsPlace r p = true) : Loc.Fixed (without ρ r) p := by
  simp only [avoidsPlace,Bool.and_eq_true,bne_iff_ne,List.all_eq_true] at ok
  refine ⟨⟨ok.1,full.1⟩,fun q member => ?_⟩
  have keep := full.2 q member
  have safe := ok.2 q member
  cases q <;> simp_all [stepFixed,without]

private theorem avoided_arg {a : Arg} (full : Arg.Fixed ρ a) (ok : avoidsArg r a = true) :
    Arg.Fixed (without ρ r) a := by
  cases a <;> first | exact avoided_place full ok | trivial

private theorem avoided_rhs {a : Rhs} (full : Rhs.Fixed ρ a) (ok : avoidsRhs r a = true) :
    Rhs.Fixed (without ρ r) a := by
  cases a <;> simp only [Rhs.Fixed,avoidsRhs,Bool.and_eq_true,List.all_eq_true] at full ok ⊢
  case use => exact avoided_arg full ok
  case ref => exact avoided_place full ok
  case disc => exact avoided_place full ok
  case cast kind arg =>
    refine ⟨?_,avoided_arg full.2 ok.2⟩
    cases kind <;> simp_all [castFixed]
  case op | make => exact fun arg mem => avoided_arg (full arg mem) (ok arg mem)
  case wordOp => exact ⟨avoided_arg full.1 ok.1,avoided_arg full.2 ok.2⟩

private theorem before_place {p : Loc} (full : Loc.Fixed ρ p) (ok : fragmentDest r p = true) :
    PlaceBefore ρ r p := by
  simp only [fragmentDest,Bool.or_eq_true,decide_eq_true_eq] at ok
  exact ok.imp id (avoided_place full)

private theorem before_end {e : End} {ready : Nat → Bool}
    (full : End.Fixed ρ e) (ok : avoidsEnd r e = true)
    (route : endInitializes r e = true ∨ (successors e).all ready = true) :
    BeforeEnd ρ r (fun n => ready n = true) e := by
  cases e with
  | ret => contradiction
  | call dest name args next =>
    obtain ⟨destSafe,argsSafe⟩ := Bool.and_eq_true_iff.mp ok
    have moved : ∀ a ∈ args, Arg.Fixed (without ρ r) a :=
      fun a mem => avoided_arg (full.2 a mem) (List.all_eq_true.mp argsSafe a mem)
    by_cases writes : dest = wholeLocal r
    · subst writes
      exact Or.inl ⟨name,args,next,rfl,moved⟩
    · have fixed : Loc.Fixed (without ρ r) dest := (before_place full.1 destSafe).resolve_left writes
      have nextReady := route.resolve_left (by simpa [endInitializes] using writes)
      exact Or.inr ⟨by simp,⟨fixed,moved⟩,List.all_eq_true.mp nextReady⟩
  | drop dest next =>
    exact Or.inr ⟨by simp,avoided_place full ok,List.all_eq_true.mp (route.resolve_left (by simp [endInitializes]))⟩
  | switch a limbs fallback =>
    exact Or.inr ⟨by simp,avoided_arg full ok,List.all_eq_true.mp (route.resolve_left (by simp [endInitializes]))⟩
  | check k a next =>
    exact Or.inr ⟨by simp,avoided_arg full ok,List.all_eq_true.mp (route.resolve_left (by simp [endInitializes]))⟩
  | goto next | stop =>
    exact Or.inr ⟨by simp,trivial,List.all_eq_true.mp (route.resolve_left (by simp [endInitializes]))⟩

theorem deadAudit_checked {ready : Nat → Bool} {g : List Code} (ok : deadAudit r ready g = true)
    (full : ∀ c ∈ g, Code.Fixed ρ c) : BeforeCode ρ r (fun n => ready n = true) g := by
  intro pc c found reached
  have index := (List.getElem?_eq_some_iff.mp found).1
  have gate := List.all_eq_true.mp ok pc (List.mem_range.mpr index)
  simp only [reached,found,↓reduceIte,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true] at gate
  have fixed := full _ (List.mem_of_getElem? found)
  refine ⟨fun x member => ?_,?_⟩
  · have checks := gate.1 x member
    have sides := fixed.1 x member
    exact ⟨before_place sides.1 checks.1,avoided_rhs sides.2 checks.2⟩
  · exact gate.2.imp id fun checked =>
      before_end fixed.2 checked.1 (checked.2.imp id fun h => List.all_eq_true.mpr h)

end RegexRel.OneReader.Relocate
