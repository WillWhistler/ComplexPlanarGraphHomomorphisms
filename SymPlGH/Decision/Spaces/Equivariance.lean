module

public import SymPlGH.Decision.Spaces.Diagram
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Ordinary readings are equivariant

Lemma 43.1, the joint calculation: necessity of the carrying condition. Letters are
read in one ordinary dimension `n`; a unitary `u` acts on a positive letter
by `u`, on a negative letter by `ū`, and on words by Kronecker products
(`act`). If two readings `t, t'` of the generators are carried to one another
by `u` (`Carries`), every diagram is (`read_carries`): the diagram values at
`t` and `t'` satisfy `u w = w'`. Ordinary cups and the flip are fixed by every
`u` (`carries_cup`, `carries_flip`), so they may be listed among the
generators with their ordinary values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces

open scoped Matrix Kronecker
open OrderedCoordinateMatrix Word

variable {L : Type} (pos : L → Bool) {n : ℕ}

/-- The action of a matrix on the coordinates of a word. -/
def act (u : Matrix (Fin n) (Fin n) ℂ) : (W : Word L) →
    Matrix (Index (fun _ => n) W) (Index (fun _ => n) W) ℂ
  | .empty => 1
  | .letter a => if pos a then u else u.map star
  | .tensor X Y => act u X ⊗ₖ act u Y

variable {pos}

/-- A generator family read in dimension `n`. -/
abbrev reading (G : Word L → Word L → Type) (t : ∀ {X Y : Word L}, G X Y → Mat (fun _ => n) X Y) :
    Alphabet L where
  dim := fun _ => n
  Gen := G
  read := t

/-- `u` carries the reading `t` to `t'`: `u` intertwines every generator. -/
def Carries (u : Matrix (Fin n) (Fin n) ℂ) (G : Word L → Word L → Type)
    (t t' : ∀ {X Y : Word L}, G X Y → Mat (fun _ => n) X Y) : Prop :=
  ∀ {X Y : Word L} (g : G X Y), act pos u Y * t g = t' g * act pos u X

/-- The action of a unitary on the coordinates of `X(YZ)` corresponds to its action on `(XY)Z`
    under the associator. -/
theorem act_assoc (u : Matrix (Fin n) (Fin n) ℂ) (X Y Z : Word L) :
    (act pos u (.tensor X (.tensor Y Z)) : Matrix (Index (fun _ => n) X × (Index (fun _ => n) Y ×
      Index (fun _ => n) Z)) (Index (fun _ => n) X × (Index (fun _ => n) Y ×
      Index (fun _ => n) Z)) ℂ) * ofEquiv (Equiv.prodAssoc (Index (fun _ => n) X)
        (Index (fun _ => n) Y) (Index (fun _ => n) Z)) =
      ofEquiv (Equiv.prodAssoc (Index (fun _ => n) X) (Index (fun _ => n) Y)
        (Index (fun _ => n) Z)) * (act pos u (.tensor (.tensor X Y) Z) :
        Matrix ((Index (fun _ => n) X × Index (fun _ => n) Y) × Index (fun _ => n) Z)
          ((Index (fun _ => n) X × Index (fun _ => n) Y) × Index (fun _ => n) Z) ℂ) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨x, y, z⟩ ⟨⟨x', y'⟩, z'⟩
  simp [act, Matrix.kroneckerMap_apply, mul_assoc]

end SymPlGH.Decision.Spaces
