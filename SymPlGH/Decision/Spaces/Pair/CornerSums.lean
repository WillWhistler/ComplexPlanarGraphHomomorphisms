module

public import SymPlGH.Decision.Spaces.Pair.Corner
public import SymPlGH.Decision.Spaces.Pair.TargetSums
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# Orthogonal sums in the corner of a unit projection

Section 43 (the target is closed under sums and orthogonal ranges) and
Section 44 (Lemma 43.6 at a simple-unit corner of `Tc`). A self-adjoint range is absorbed
by `o` exactly when the left and the right actions of `o` fix its projection (`absorbs_iff`). The
actions of `o` are natural, so the block-diagonal projection of absorbed ranges is again absorbed,
and the orthogonal sum of absorbed ranges in the self-adjoint ranges (`rangeDecomp`) is an
orthogonal sum in the corner (`corner_has_orth_sums`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-- `o ⊗ p` followed by the left unitor is the left unitor followed by the left action of `o` and
    `p`. -/
theorem tensorHom_leftUnitor_eq {X : C} (p : X ⟶ X) :
    (o ⊗ₘ p) ≫ (λ_ X).hom = (λ_ X).hom ≫ lact o X ≫ p := by
  simp [lact, tensorHom_def]

/-- `p ⊗ o` followed by the right unitor is the right unitor followed by the right action of `o`
    and `p`. -/
theorem tensorHom_rightUnitor_eq {X : C} (p : X ⟶ X) :
    (p ⊗ₘ o) ≫ (ρ_ X).hom = (ρ_ X).hom ≫ ract o X ≫ p := by
  simp [ract, tensorHom_def']

/-- **A range is absorbed by `o`** exactly when the two actions of `o` fix its projection. -/
theorem absorbs_iff (X : TargetRanges d) :
    Absorbs d o X ↔ lact o X.obj.X ≫ X.obj.p = X.obj.p ∧ ract o X.obj.X ≫ X.obj.p = X.obj.p := by
  unfold Absorbs
  rw [tensorHom_leftUnitor_eq, tensorHom_rightUnitor_eq, cancel_epi, cancel_epi]

section Decomp

variable {n : ℕ} {B : Fin n → TargetRanges d} {X : C}
  (O : OrthDecomp d X n (fun j => (B j).obj.X))

/-- An orthogonal sum of absorbed objects is absorbed. -/
theorem absorbs_sumObj (hB : ∀ j, Absorbs d o (B j)) : Absorbs d o (sumObj O) := by
  rw [absorbs_iff]
  constructor
  · change lact o X ≫ blockProj O = blockProj O
    simp only [blockProj, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Category.assoc, lact_natural, Category.assoc, ← Category.assoc (lact o _), ((absorbs_iff _).1 (hB j)).1]
  · change ract o X ≫ blockProj O = blockProj O
    simp only [blockProj, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Category.assoc, ract_natural, Category.assoc, ← Category.assoc (ract o _), ((absorbs_iff _).1 (hB j)).2]

end Decomp

/-- The underlying map of a finite sum of corner maps is the sum of the underlying maps. -/
theorem cornerHom_sum {X Y : Corner d o} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

variable [Fact (UnitProj d o)]

attribute [local instance] Corner.monoidal

/-- **The corner of a unit projection has orthogonal sums** when the category has. -/
theorem corner_has_orth_sums (sums : HasOrthSums d) : HasOrthSums (Corner.dagger (d := d) (o := o)) := by
  intro n B
  obtain ⟨X, ⟨O⟩⟩ := sums n (fun j => (B j).obj.obj.X)
  let R := rangeDecomp (B := fun j => (B j).obj) O
  refine ⟨⟨sumObj O, absorbs_sumObj O fun j => (B j).property⟩,
    ⟨⟨fun j => ObjectProperty.homMk (R.ι j), fun j => ?_, fun j k hjk => ?_, ?_⟩⟩⟩
  · exact ObjectProperty.hom_ext _ (R.iso j)
  · exact ObjectProperty.hom_ext _ (R.orth j k hjk)
  · apply ObjectProperty.hom_ext
    rw [cornerHom_sum]
    exact R.total

end SymPlGH.Decision.Spaces.Pair
