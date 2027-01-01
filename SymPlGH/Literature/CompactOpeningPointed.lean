module

public import SymPlGH.Literature.CompactOpeningDualSectors
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Logic.Equiv.Sigma

/-!
# The scalar dual-square criterion for pointedness

Once the neutral comparison writes the tensor of a simple object with
its dual as a sum of units, its single simple endomorphism line forces
the sum to have only one term. This is the invertibility step of
Lemma 17.16.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open scoped Classical

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- A split finite sum of unit objects in the stated object. -/
structure UnitCopies (X : C) (n : ℕ) where
  into : Fin n → (𝟙_ C ⟶ X)
  out : Fin n → (X ⟶ 𝟙_ C)
  diagonal : ∀ j, into j ≫ out j = 𝟙 _
  offDiagonal : ∀ j k, j ≠ k → into j ≫ out k = 0
  total : ∑ j, out j ≫ into j = 𝟙 X

/-- A dual square of a scalar-endomorphism object is the unit if it is
already a sum of units. -/
theorem unitCopies_dualSquare {A D : C} [ExactPairing D A] {n : ℕ}
    (P : UnitCopies (D ⊗ A) n) (hA : 𝟙 A ≠ 0)
    (scalar : ∀ a : A ⟶ A, ∃ c : ℂ, a = c • 𝟙 A) :
    Nonempty (D ⊗ A ≅ 𝟙_ C) := by
  have hCup : η_ D A ≠ 0 := by
    intro h
    have := congrArg (unitPairHom A A D) h
    exact hA (by simpa using this)
  have hUnit : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h
    apply hCup
    rw [← Category.id_comp (η_ D A), h, Limits.zero_comp]
  have hSquare : 𝟙 (D ⊗ A) ≠ 0 := by
    intro h
    apply hCup
    rw [← Category.comp_id (η_ D A), h, Limits.comp_zero]
  have hpos : 0 < n := by
    by_contra! hn
    have hn' : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact hSquare (by simpa using P.total.symm)
  let j : Fin n := ⟨0, hpos⟩
  have hInto : ∀ k, P.into k ≠ 0 := by
    intro k h
    apply hUnit
    simpa [h] using (P.diagonal k).symm
  have spanCup (u : 𝟙_ C ⟶ D ⊗ A) : ∃ a : ℂ, u = a • η_ D A := by
    obtain ⟨a, ha⟩ := scalar (unitPairHom A A D u)
    refine ⟨a, (unitPairHom A A D).injective ?_⟩
    simpa using ha
  obtain ⟨a, ha⟩ := spanCup (P.into j)
  have an : a ≠ 0 := fun h => hInto j (by simp [ha, h])
  have unique : ∀ k, k = j := by
    intro k
    by_contra hkj
    obtain ⟨b, hb⟩ := spanCup (P.into k)
    have hmulti : P.into k = (b / a) • P.into j := by
      rw [ha, hb, smul_smul, div_mul_cancel₀ _ an]
    have hz := P.offDiagonal k j hkj
    rw [hmulti, Linear.smul_comp, P.diagonal] at hz
    have hratio : b / a = 0 := (smul_eq_zero.mp hz).resolve_right hUnit
    exact hInto k (by rw [hmulti, hratio, zero_smul])
  have hsum : (Finset.univ : Finset (Fin n)) = {j} := Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp,
    fun k _ => unique k⟩
  have hsplit := P.total
  rw [hsum, Finset.sum_singleton] at hsplit
  exact ⟨⟨P.out j, P.into j, hsplit, P.diagonal j⟩⟩

/-- The dual square in a scalar monodromy block has trivial twist.
The nonzero coevaluation forces its scalar to be the unit scalar. -/
theorem dualSquare_twist_eq_id [BraidedCategory C] {A D : C} [ExactPairing D A]
    (hA : 𝟙 A ≠ 0) (twist : 𝟭 C ⟶ 𝟭 C) (unit : twist.app (𝟙_ C) = 𝟙 _)
    (balanced : twist.app (D ⊗ A) =
      ((β_ D A).hom ≫ (β_ A D).hom) ≫ (twist.app D ⊗ₘ twist.app A))
    {a b z : ℂ} (twistD : twist.app D = a • 𝟙 D) (twistA : twist.app A = b • 𝟙 A)
    (monodromy : (β_ D A).hom ≫ (β_ A D).hom = z • 𝟙 (D ⊗ A)) :
    twist.app (D ⊗ A) = 𝟙 (D ⊗ A) := by
  have cupLive : η_ D A ≠ 0 := by
    intro zero
    exact hA (by simpa using congrArg (unitPairHom A A D) zero)
  have scalar : twist.app (D ⊗ A) = (z * (a * b)) • 𝟙 (D ⊗ A) := by
    simp only [balanced, monodromy, twistD, twistA, tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
      whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_assoc]
    rw [show b * (a * z) = z * (a * b) by ac_rfl]
    rfl
  have cup := twist.naturality (η_ D A)
  have cupEq : (z * (a * b)) • η_ D A = η_ D A := by
    simpa [scalar, unit, Linear.comp_smul] using cup
  have eq := smul_left_injective ℂ cupLive (cupEq.trans (one_smul ℂ _).symm)
  rw [scalar, eq, one_smul]

/-- The grade-map bound when the neutral kernel contains at most two labels. -/
theorem card_labels_le_twice_grade {A Γ : Type*} [Group A] [Group Γ]
    [Finite Γ] (grade : A →* Γ) [Finite grade.ker]
    (onto : Function.Surjective grade) (neutral : Nat.card grade.ker ≤ 2) :
    Finite A ∧ Nat.card A ≤ 2 * Nat.card Γ := by
  refine ⟨grade.finite_iff_finite_ker_range.mpr ⟨inferInstance, inferInstance⟩, ?_⟩
  rw [← Subgroup.card_ker_mul_card_of_surjective onto]
  exact Nat.mul_le_mul_right _ neutral

end SymPlGH.CompactOpening
