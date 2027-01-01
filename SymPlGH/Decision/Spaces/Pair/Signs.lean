module

public import SymPlGH.Tensor.Symmetry.Exchanged
public import SymPlGH.Tensor.Symmetry.Twist
public import SymPlGH.Tensor.Symmetry.Braid

/-!
# Positive parts and paired negative parts have exchanged cups

Lemma 43.6, the pair criterion: `T` is the sum of the `Z_P` and their conjugates; by Theorem 13.32 it splits
into signs multiplying on products, and `L = T⁻`, `D = 1 ⊕ T⁺ ⊕ L L`. The positive part of the category has
tensor generator `D`, since the symmetry pairs negative letters.

In a category satisfying the hypotheses of Theorem 13.32 (`SymmetricSetting`), the range of
the plus projection of any object has parity zero (`parity_range_plus`), the range of the
parity projection has plus zero (`plus_range_parity`), and a tensor product of two such
negative ranges has parity zero (`parity_tensor_of_plus_zero`). An object of parity zero
has cups exchanged by the original symmetry (`exists_exchanged_of_parity_zero`), since the
changed symmetry agrees with it there; the product of two negative objects has exchanged
nested cups (`exists_exchanged_minus_tensor`): the nested cups of exchanged pairs for the
changed symmetry are exchanged by it (`nest_braiding`), and the product has parity zero. In
both the conjugate is the right dual (`exists_exchanged_of_parity_zero'`,
`exists_exchanged_minus_tensor'`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable [SymmetricCategory C] [RightRigidCategory C] {d : MonoidalDagger C}
  (S : SymmetricSetting d)

/-- An object isometric onto the range of the plus projection has zero parity part. -/
theorem parity_range_plus {X Y : C} (i : Y ⟶ X) (hi : i ≫ d.adjoint i = 𝟙 Y)
    (hp : d.adjoint i ≫ i = S.plus X) : S.parity Y = 0 := by
  have n := S.parity_natural i
  have h0 : i ≫ S.parity X = 0 := by
    calc i ≫ S.parity X = i ≫ (d.adjoint i ≫ i) ≫ S.parity X := by
          simp only [← Category.assoc, hi, Category.id_comp]
      _ = 0 := by rw [hp, S.plus_parity, Limits.comp_zero]
  rw [h0] at n
  calc S.parity Y = S.parity Y ≫ i ≫ d.adjoint i := by rw [hi, Category.comp_id]
    _ = 0 := by rw [← Category.assoc, ← n, Limits.zero_comp]

/-- An object isometric onto the range of the parity projection has zero plus part. -/
theorem plus_range_parity {X Y : C} (i : Y ⟶ X) (hi : i ≫ d.adjoint i = 𝟙 Y)
    (hp : d.adjoint i ≫ i = S.parity X) : S.plus Y = 0 := by
  have n := S.plus_natural i
  have h0 : i ≫ S.plus X = 0 := by
    calc i ≫ S.plus X = i ≫ (d.adjoint i ≫ i) ≫ S.plus X := by
          simp only [← Category.assoc, hi, Category.id_comp]
      _ = 0 := by rw [hp, S.parity_plus, Limits.comp_zero]
  rw [h0] at n
  calc S.plus Y = S.plus Y ≫ i ≫ d.adjoint i := by rw [hi, Category.comp_id]
    _ = 0 := by rw [← Category.assoc, ← n, Limits.zero_comp]

/-- The tensor of two objects without positive parts has parity zero. -/
theorem parity_tensor_of_plus_zero {X Y : C} (hX : S.plus X = 0) (hY : S.plus Y = 0) :
    S.parity (X ⊗ Y) = 0 := by
  rw [S.parity_tensor, hX, hY]
  simp

/-- The changed braiding with an object of parity zero is the braiding. -/
theorem changed_eq_of_parity_zero {A X : C} (hX : S.parity X = 0) :
    (S.changedBraiding A X).hom = (β_ A X).hom := by
  simp [SymmetricSetting.changedBraiding, SymmetricSetting.signOp, hX]

/-- **An object of parity zero has exchanged cups** for the original symmetry, with the right dual as the
conjugate. -/
theorem exists_exchanged_of_parity_zero' {X : C} (hX : S.parity X = 0) :
    ∃ P : ConjugatePair d X, P.dual = Xᘁ ∧ P.r ≫ (β_ P.dual X).hom = P.s := by
  obtain ⟨P, hd, hP⟩ := S.exists_exchanged_rightDual X
  exact ⟨P, hd, by rwa [← changed_eq_of_parity_zero S hX]⟩

/-- **A product of two negative objects has exchanged cups** for the original symmetry, with the product of the right
duals in the reversed order as the conjugate. -/
theorem exists_exchanged_minus_tensor' {X Y : C} (hX : S.plus X = 0) (hY : S.plus Y = 0) :
    ∃ P : ConjugatePair d (X ⊗ Y), P.dual = Yᘁ ⊗ Xᘁ ∧ P.r ≫ (β_ P.dual (X ⊗ Y)).hom = P.s := by
  obtain ⟨P, hPd, hP⟩ := S.exists_exchanged_rightDual X
  obtain ⟨Q, hQd, hQ⟩ := S.exists_exchanged_rightDual Y
  refine ⟨P.tensorPair Q, ?_, ?_⟩
  · change Q.dual ⊗ P.dual = Yᘁ ⊗ Xᘁ
    rw [hPd, hQd]
  rw [← changed_eq_of_parity_zero S (parity_tensor_of_plus_zero S hX hY)]
  have key := @nest_braiding C _ _ S.changedSymmetric _ _ _ _ P.r Q.r
  change nest Q.r P.r ≫ (S.changedBraiding (Q.dual ⊗ P.dual) (X ⊗ Y)).hom =
    nest (P.r ≫ (S.changedBraiding P.dual X).hom) (Q.r ≫ (S.changedBraiding Q.dual Y).hom) at key
  rw [hP, hQ] at key
  exact key

end SymPlGH.Decision.Spaces.Pair
