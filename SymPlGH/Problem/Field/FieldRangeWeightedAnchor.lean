module

public import SymPlGH.Problem.Field.FieldChannelAnchors
public import SymPlGH.Problem.Field.FieldReaderRangeIsometry

/-!
# The weighted anchor of the individual field range

Weighting the conjugated reader by the original field returns the
squared entries of the normalized mixed kernel. Its column is read
in the individual field chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q}

local notation "Colour" => Fin q

/-- The weighted reader has the exact real entry of the original
mixed kernel, with the order and field mass factors displayed. -/
theorem conjugatedFieldMatrix_weightedAnchor
    (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ t, embed (conj t) = star (embed t))
    (A B : Matrix Colour Colour P.field.K) (f : Colour → P.field.K)
    (order : 0 < q) (mass : ℕ) :
    let U := fieldCurrentMiddle (A.map embed) (B.map embed) (embed ∘ f)
    conjugatedFieldMatrix embed (fieldCurrentHost conj A B f) *ᵥ (fun y => embed (f y) / (mass : ℂ)) =
      entries (Matrix.of fun x z => ((q : ℂ) / (mass : ℂ)) * (U x z * star (U x z))) := by
  intro U
  have qLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr order.ne'
  funext ⟨x,z⟩
  have term (y : Colour) :
      conjugatedFieldMatrix embed (fieldCurrentHost conj A B f) (x,z) y =
        embed (A x y) * star (U x z) * star (embed (B z y)) := by
    change star (embed (fieldCurrent conj A B f y x z)) = _
    rw [fieldCurrent_embed embed conj compatible, fieldCurrent_apply]
    simp only [star_mul, star_star, Matrix.map_apply, U]
    ring
  have numerator : (∑ y : Colour, embed (f y) * (embed (A x y) * star (embed (B z y)))) =
      (q : ℂ) * U x z := by
    simp only [U, fieldCurrentMiddle, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ qLive, one_mul, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.map_apply, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp only [Matrix.mulVec, dotProduct, term, entries, Matrix.of_apply]
  calc
    _ = ((mass : ℂ)⁻¹ * star (U x z)) *
        ∑ y : Colour, embed (f y) * (embed (A x y) * star (embed (B z y))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [numerator]
      simp only [div_eq_mul_inv]
      ring

/-- The explicit weighted kernel belongs to the individual
conjugated field range in its original class coordinates. -/
theorem exists_fieldRangeWeightedAnchor
    (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ t, embed (conj t) = star (embed t))
    (A B : Matrix Colour Colour P.field.K) (f : Colour → P.field.K)
    (order : 0 < q) {mass : ℕ} (positive : 0 < mass)
    (C : FieldReaderClassChart conj (fieldCurrentHost conj A B f) mass)
    [Fintype (FieldReaderClass (fieldCurrentHost conj A B f))] :
    let U := fieldCurrentMiddle (A.map embed) (B.map embed) (embed ∘ f)
    ∃ w, fieldRangeInclusion embed (fieldCurrentHost conj A B f) mass *ᵥ w =
      entries (Matrix.of fun x z => ((q : ℂ) / (mass : ℂ)) * (U x z * star (U x z))) := by
  intro U
  have read := conjugatedFieldMatrix_weightedAnchor embed conj compatible A B f order mass
  rw [conjugatedFieldMatrix_factor C embed positive, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_smul] at read
  exact ⟨_, read⟩

end SymPlGH.TwoSorted.FieldReaderCycle
