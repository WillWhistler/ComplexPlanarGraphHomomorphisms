module

public import SymPlGH.Evaluation.Odd.Structure.FineRightSquare
public import SymPlGH.Evaluation.Odd.Structure.FineRightSquareBank

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right action of the fine algebra on the corner of the source (Lemma 15.16)

Lemma 15.16 (the corner `p F(V) p = pK ⊗ U Y`).

* `corner_commute`: if `U` is an isometry, `Δ` an orthogonal projection and `U^* Δ U` a projection,
  then `Δ` commutes with the range projection `U U^*`;
* `MaskedHadamardClassNumbering.maskedSource_isometry`: the masked source is an isometry;
* `MaskedDoubleHadamardForm.transport_endInclusion`: transported by the conjugate masked source `Ū`,
  the fine end inclusion is the class projection on the range of `Ū`:
  `Ū j_L(d) Ū^* = Δ_d Ū Ū^*`, with `Δ_d` the indicator of the fine class `d`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix
open scoped ComplexOrder

/-- **A projection whose compression to the range of an isometry is a projection commutes with the
range projection.** -/
theorem corner_commute {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (U : Matrix I S ℂ) (hU : Uᴴ * U = 1) (Δ : Matrix I I ℂ) (hΔh : Δᴴ = Δ) (hΔi : Δ * Δ = Δ)
    (hF : (Uᴴ * Δ * U) * (Uᴴ * Δ * U) = Uᴴ * Δ * U) : Δ * (U * Uᴴ) = (U * Uᴴ) * Δ := by
  set F := Uᴴ * Δ * U with hFd
  have hFh : Fᴴ = F := by
    rw [hFd, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hΔh, Matrix.mul_assoc]
  set X := Δ * U - U * F with hX
  have hXX : Xᴴ * X = 0 := by
    have e1 : Xᴴ = Uᴴ * Δ - F * Uᴴ := by
      rw [hX, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hΔh, hFh]
    rw [e1, hX]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    have a1 : Uᴴ * Δ * (Δ * U) = F := by rw [hFd, Matrix.mul_assoc, ← Matrix.mul_assoc Δ, hΔi, ← Matrix.mul_assoc]
    have a2 : Uᴴ * Δ * (U * F) = F * F := by rw [hFd]; simp only [Matrix.mul_assoc]
    have a3 : F * Uᴴ * (Δ * U) = F * F := by rw [hFd]; simp only [Matrix.mul_assoc]
    have a4 : F * Uᴴ * (U * F) = F * F := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
    rw [a1, a2, a3, a4, hF]
    abel
  have hX0 : X = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hXX
  have hΔU : Δ * U = U * F := sub_eq_zero.mp hX0
  have left : Δ * (U * Uᴴ) = U * Uᴴ * Δ * (U * Uᴴ) := by
    rw [← Matrix.mul_assoc, hΔU, hFd]
    simp only [Matrix.mul_assoc]
  have right : (U * Uᴴ) * Δ = U * Uᴴ * Δ * (U * Uᴴ) := by
    have := congrArg conjTranspose left
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hΔh, Matrix.mul_assoc] at this
    simp only [Matrix.mul_assoc]
    exact this
  rw [left]
  exact right.symm

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}

/-- **The masked source is an isometry.** -/
theorem MaskedHadamardClassNumbering.maskedSource_isometry (C : MaskedHadamardClassNumbering H S)
    (hadamard : H.IsHadamard) : C.maskedSourceᴴ * C.maskedSource = 1 := by
  ext s s'
  have h := congrFun (congrFun hadamard.conjTranspose_mul (C.column.symm (C.referenceClass, s)))
    (C.column.symm (C.referenceClass, s'))
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and] at h
  simp only [Matrix.mul_apply, conjTranspose_apply, MaskedHadamardClassNumbering.maskedSource,
    MaskedDoubleHadamardForm.normalizedSource, submatrix_apply, id, Matrix.smul_apply, smul_eq_mul,
    star_mul', hadamardClassScale_adjoint, Matrix.one_apply]
  have e : ∀ x, hadamardClassScale (Fin q) * star (H x (C.column.symm (C.referenceClass, s))) *
      (hadamardClassScale (Fin q) * H x (C.column.symm (C.referenceClass, s'))) =
      (hadamardClassScale (Fin q) * hadamardClassScale (Fin q)) *
        (star (H x (C.column.symm (C.referenceClass, s))) * H x (C.column.symm (C.referenceClass, s'))) :=
    fun x => by ring
  simp only [e, ← Finset.mul_sum, h, hadamardClassScale_mul_self]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos s.1).ne'
  by_cases hs : s = s'
  · subst hs
    simp only [ite_true, Fintype.card_fin, mul_one]
    exact inv_mul_cancel₀ hq
  · simp [hs]

/-- The indicator of a fine class, as a diagonal projection on the right carrier. -/
def MaskedHadamardClassNumbering.classDiagonal (C : MaskedHadamardClassNumbering H S) (d : S) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal fun x => if (C.row x).2 = d then 1 else 0

/-- The class diagonals are self-adjoint. -/
theorem MaskedHadamardClassNumbering.classDiagonal_conjTranspose (C : MaskedHadamardClassNumbering H S)
    (d : S) : (C.classDiagonal d)ᴴ = C.classDiagonal d := by
  rw [MaskedHadamardClassNumbering.classDiagonal, diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- The class diagonals are idempotent. -/
theorem MaskedHadamardClassNumbering.classDiagonal_idem (C : MaskedHadamardClassNumbering H S) (d : S) :
    C.classDiagonal d * C.classDiagonal d = C.classDiagonal d := by
  rw [MaskedHadamardClassNumbering.classDiagonal, diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

/-- For a Hadamard matrix, the end inclusion at a class is the class diagonal conjugated by the
    conjugate masked source. -/
theorem MaskedDoubleHadamardForm.endInclusion_eq_conjSource {C : MaskedHadamardClassNumbering H S}
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (d : S) :
    (Matrix.of fun s t => F.referenceSourceEndInclusion (s, t) d) =
      (C.maskedSource.map star)ᴴ * C.classDiagonal d * C.maskedSource.map star := by
  ext s t
  have e := congrFun (F.referenceSourceEndInclusion_col hadamard d) (s, t)
  simp only [Matrix.col_apply, SymPlGH.ChannelProjection.entries, Matrix.transpose_apply,
    MaskedHadamardClassNumbering.fineSourceCorner] at e
  rw [Matrix.of_apply, e]
  simp only [MaskedHadamardClassNumbering.classDiagonal, Matrix.mul_apply, conjTranspose_apply,
    Matrix.map_apply, star_star, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

end SymPlGH.TwoSorted
