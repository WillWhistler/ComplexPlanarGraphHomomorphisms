module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreVectorUnits
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairShape
public import SymPlGH.Evaluation.Symmetric.ReadingFibreMor

/-!
# Families on a factor of a tensor word on the fibre over the pairs

See Lemma 17.16.

A family on the first factor carried by the tensor structure of the regular fibre is carried by the tensor structure of
the fibre over the pairs when both are read block by block in the exponent of the right label (`pair_natL`); on the
second factor the family has to commute with the move of the fermion, which the tensor structure applies to the second
factor (`pair_natR`). At a reading the fibres of a morphism on one factor are carried by the tensor structure to the
fibres of its tensor product with an identity (`GeneratedReading.fibreMor_natL`, `fibreMor_natR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix BigOperators

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

/-- **A family on the first factor carried by the regular tensor structure is carried on the fibre over the pairs.** -/
theorem pair_natL {X X' Y : Word L} {H : R.toRegularFibre.Fam X X'}
    {H₁ : R.toRegularFibre.Fam (.tensor X Y) (.tensor X' Y)}
    (hH : R.toRegularFibre.NatL H H₁) : R.pairFibre.NatL (R.liftPair H) (R.liftPair H₁) := by
  intro a b c x y
  funext ⟨u, o⟩
  change (R.fermionJ X' Y a c *ᵥ relTensorVec b (R.liftPair H a b *ᵥ x) y) ⟨u, o⟩ =
    (R.liftPair H₁ a c *ᵥ (R.fermionJ X Y a c *ᵥ relTensorVec b x y)) ⟨u, o⟩
  rw [R.liftPair_apply_mulVec, R.fermionJ_mulVec, R.fermionJ_mulVec', mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [R.liftPair_mulVec H a b x s, hH (a, false) (b, s) (c, u)]

/-- **A family on the second factor carried by the regular tensor structure and commuting with the move is carried
on the fibre over the pairs.** -/
theorem pair_natR {X Y Y' : Word L} {H : R.toRegularFibre.Fam Y Y'}
    {H₁ : R.toRegularFibre.Fam (.tensor X Y) (.tensor X Y')} (hH : R.toRegularFibre.NatR H H₁)
    (hmv : R.MoveEquivariant H) : R.pairFibre.NatR (R.liftPair H) (R.liftPair H₁) := by
  intro a b c x y
  funext ⟨u, o⟩
  change (R.fermionJ X Y' a c *ᵥ relTensorVec b x (R.liftPair H b c *ᵥ y)) ⟨u, o⟩ =
    (R.liftPair H₁ a c *ᵥ (R.fermionJ X Y a c *ᵥ relTensorVec b x y)) ⟨u, o⟩
  rw [R.liftPair_apply_mulVec, R.fermionJ_mulVec, R.fermionJ_mulVec', mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [R.moveBy_equivariant hmv b c s u y, hH (a, false) (b, s) (c, u)]

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

namespace GeneratedReading

variable {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)
variable {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
variable [Fintype Lab] [DecidableEq Lab]

/-- **The fibres of a morphism on the first factor are carried by the tensor structure** to the fibres of its tensor
product with the identity. -/
theorem fibreMor_natL {X X' : Word L} (Y : Word L) (u : R.w X ⟶ R.w X') :
    (R.regularFibre P).NatL (Y := Y) (fun a b => R.fibreMor P u a b)
      (fun a c => R.fibreMor P ((R.e X Y).hom ≫ (u ⊗ₘ 𝟙 _) ≫ (R.e X' Y).inv) a c) := fun a b c x y => by
  have h := R.fibreJ_natural_mor P u (𝟙 (R.w Y)) a c b x y
  rw [R.fibreMor_id] at h
  erw [Matrix.one_mulVec] at h
  exact h.symm

/-- **The fibres of a morphism on the second factor are carried by the tensor structure** to the fibres of the tensor
product of the identity with it. -/
theorem fibreMor_natR (X : Word L) {Y Y' : Word L} (w : R.w Y ⟶ R.w Y') :
    (R.regularFibre P).NatR (X := X) (fun a b => R.fibreMor P w a b)
      (fun a c => R.fibreMor P ((R.e X Y).hom ≫ (𝟙 _ ⊗ₘ w) ≫ (R.e X Y').inv) a c) := fun a b c x y => by
  have h := R.fibreJ_natural_mor P (𝟙 (R.w X)) w a c b x y
  rw [R.fibreMor_id] at h
  erw [Matrix.one_mulVec] at h
  exact h.symm

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
