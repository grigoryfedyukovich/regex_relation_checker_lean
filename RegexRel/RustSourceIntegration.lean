module

public import RegexRel.RustSourceKey
public import RegexRel.RustSourceAbstraction

@[expose] public section

/-!
# Structural source lookup instantiated in the reconstruction theorem

These theorems discharge the generic lookup-soundness hypothesis using the
executable ordered lookup and verified all-span-clearing structural key.
They hold for arbitrary target pools, active sets, and scan orders. A missing
candidate or a different order may change the abstraction and discovery cost,
but every successful replacement still has the assigned source meaning.

The source traversal precedes binary lowering. No commutation with binary
subtree matching is used. Rust's Debug text, HashMap representation, allocation
and execution traces remain separate implementation obligations.
-/

namespace RegexRel.RustSourceIntegration

open RustAstAdapter

variable {n : Nat}

def keyedAbstract (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (r : Expr) : PublicAst (Sum Atom (Fin n)) :=
  RustSourceAbstraction.abstract (RustSourceKey.lookup target active order) r

def keyedLowered (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (r : Expr) : Regex (Sum Atom (Fin n)) :=
  RustSourceAbstraction.lowered (RustSourceKey.lookup target active order) r

theorem lookup_sound (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) :
    RustSourceAbstraction.LookupSound target (RustSourceKey.lookup target active order) := by
  intro r marker h
  exact RustSourceKey.lookup_denote target active order r h

theorem keyed_reconstruction (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (r : Expr) :
    Abstraction.substitute (RustSourceAbstraction.assignment target)
      (PublicAst.denote (CegarAbstraction.taggedTest Atom.test)
        (keyedAbstract target active order r)) = r.denote :=
  RustSourceAbstraction.abstract_denote target (RustSourceKey.lookup target active order)
    (lookup_sound target active order) r

theorem keyed_lowered_reconstruction (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (r : Expr) :
    Abstraction.substitute (RustSourceAbstraction.assignment target)
      ((keyedLowered target active order r).denote
        (CegarAbstraction.taggedTest Atom.test)) = r.denote :=
  RustSourceAbstraction.lowered_denote target (RustSourceKey.lookup target active order)
    (lookup_sound target active order) r

theorem keyed_normalized_reconstruction (target : Fin n → Expr)
    (active : Finset (Fin n)) (order : List (Fin n))
    (le : Expr → Expr → Bool) (r : Expr) :
    Abstraction.substitute (RustSourceAbstraction.assignment target)
      (PublicAst.denote (CegarAbstraction.taggedTest Atom.test)
        (keyedAbstract target active order (Expr.normalize le r))) = r.denote :=
  RustSourceAbstraction.normalized_abstract_denote target
    (RustSourceKey.lookup target active order) (lookup_sound target active order) le r

theorem keyed_included (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (left right : Expr)
    (h : (keyedLowered target active order left).denote
        (CegarAbstraction.taggedTest Atom.test) ≤
      (keyedLowered target active order right).denote
        (CegarAbstraction.taggedTest Atom.test)) :
    left.denote ≤ right.denote :=
  RustSourceAbstraction.lowered_included target (RustSourceKey.lookup target active order)
    (lookup_sound target active order) left right h

theorem keyed_equivalent (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (left right : Expr)
    (h : (keyedLowered target active order left).denote
        (CegarAbstraction.taggedTest Atom.test) =
      (keyedLowered target active order right).denote
        (CegarAbstraction.taggedTest Atom.test)) :
    left.denote = right.denote :=
  RustSourceAbstraction.lowered_equivalent target (RustSourceKey.lookup target active order)
    (lookup_sound target active order) left right h

theorem keyed_scalar_included (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (code : Fin n → Scalar) (hinj : Function.Injective code)
    (left right : Expr)
    (hleft : RustSourceAbstraction.SourceFresh code left)
    (hright : RustSourceAbstraction.SourceFresh code right)
    (h : (keyedLowered target active order left).denote
        (CegarEncoding.scalarTest Atom.test code) ≤
      (keyedLowered target active order right).denote
        (CegarEncoding.scalarTest Atom.test code)) :
    left.denote ≤ right.denote :=
  RustSourceAbstraction.scalar_included target (RustSourceKey.lookup target active order)
    (lookup_sound target active order) code hinj left right hleft hright h

theorem keyed_scalar_equivalent (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (code : Fin n → Scalar) (hinj : Function.Injective code)
    (left right : Expr)
    (hleft : RustSourceAbstraction.SourceFresh code left)
    (hright : RustSourceAbstraction.SourceFresh code right)
    (h : (keyedLowered target active order left).denote
        (CegarEncoding.scalarTest Atom.test code) =
      (keyedLowered target active order right).denote
        (CegarEncoding.scalarTest Atom.test code)) :
    left.denote = right.denote :=
  RustSourceAbstraction.scalar_equivalent target (RustSourceKey.lookup target active order)
    (lookup_sound target active order) code hinj left right hleft hright h

theorem keyed_normalized_scalar_included (target : Fin n → Expr)
    (active : Finset (Fin n)) (order : List (Fin n))
    (code : Fin n → Scalar) (hinj : Function.Injective code)
    (le : Expr → Expr → Bool) (left right : Expr)
    (hleft : RustSourceAbstraction.SourceFresh code left)
    (hright : RustSourceAbstraction.SourceFresh code right)
    (h : (keyedLowered target active order (Expr.normalize le left)).denote
        (CegarEncoding.scalarTest Atom.test code) ≤
      (keyedLowered target active order (Expr.normalize le right)).denote
        (CegarEncoding.scalarTest Atom.test code)) :
    left.denote ≤ right.denote :=
  RustSourceAbstraction.normalized_scalar_included target
    (RustSourceKey.lookup target active order) (lookup_sound target active order)
    code hinj le left right hleft hright h

theorem keyed_normalized_scalar_equivalent (target : Fin n → Expr)
    (active : Finset (Fin n)) (order : List (Fin n))
    (code : Fin n → Scalar) (hinj : Function.Injective code)
    (le : Expr → Expr → Bool) (left right : Expr)
    (hleft : RustSourceAbstraction.SourceFresh code left)
    (hright : RustSourceAbstraction.SourceFresh code right)
    (h : (keyedLowered target active order (Expr.normalize le left)).denote
        (CegarEncoding.scalarTest Atom.test code) =
      (keyedLowered target active order (Expr.normalize le right)).denote
        (CegarEncoding.scalarTest Atom.test code)) :
    left.denote = right.denote :=
  RustSourceAbstraction.normalized_scalar_equivalent target
    (RustSourceKey.lookup target active order) (lookup_sound target active order)
    code hinj le left right hleft hright h

end RegexRel.RustSourceIntegration
