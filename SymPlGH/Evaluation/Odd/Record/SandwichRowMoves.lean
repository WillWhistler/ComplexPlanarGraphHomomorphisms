module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyKappaSum

/-!
# Sandwiched factors combined along row coefficients, moved through a passage (Lemmas 15.17 and 13.19)

Lemma 15.17 (an old passage can move the points, and the transported index is used at the far end
of a passage), Lemma 13.19.

Let the pins `Π_t` move through a passage by blocks `K_(t p)` (from `t` to `p`), and the images `J_h` of the points of
a code by moves `M_(h' h)`. The sandwiched factor `Π_t J_h Π_t` then moves by the products `K_(t p) M_(h' h) K_(t w)`
(`RecordDatum.rightCutMat_pinSandwich_moves`). For a combination `A_(t, ℓ) = ∑_h T_t(ℓ, h) Π_t J_h Π_t` along row
coefficients `T`, when the combined products of moves are diagonal in the two pins and scalar on the blocks,
`∑_h T_t(ℓ, h) K_(t p) M_(h' h) K_(t w) = [p = w] f_(t p)(ℓ, h') K_(t p)`, the combination moves by the pin blocks
alone, with the row coefficients `f_(t p)` at the far end (`RecordDatum.rightCutMat_rowComb_sandwich`). If moreover
`f_(t p)(ℓ, ·)` is the combination `∑_(ℓ') X_(t p)(ℓ', ℓ) T_p(ℓ', ·)` of the rows of `T_p`, the combined factors move
among themselves: `A_(t, ℓ) ↦ ∑_(p, ℓ') A_(p, ℓ') ⊗ X_(t p)(ℓ', ℓ) K_(t p)` (`RecordDatum.rightCutMat_rowComb_moves`);
with `X_(t p) = 1` this keeps `ℓ` (`RecordDatum.rightCutMat_rowComb_keep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

namespace RecordDatum

variable {Rg Y Pt H : Type} [Fintype Rg] [DecidableEq Rg] [Fintype Y] [DecidableEq Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype H]

omit [DecidableEq Rg] [DecidableEq Y] [DecidableEq Pt] in
/-- The Kronecker product distributes over a finite sum on the right. -/
theorem kronecker_finsum_right {ι : Type} [Fintype ι] (A : Matrix Rg Rg ℂ) (B : ι → Matrix Y Y ℂ) :
    A ⊗ₖ (∑ i, B i) = ∑ i, A ⊗ₖ B i := by
  ext a b
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

omit [DecidableEq Rg] [DecidableEq Y] [DecidableEq Pt] in
/-- The Kronecker product distributes over a finite sum on the left. -/
theorem kronecker_finsum_left {ι : Type} [Fintype ι] (A : ι → Matrix Rg Rg ℂ) (B : Matrix Y Y ℂ) :
    (∑ i, A i) ⊗ₖ B = ∑ i, A i ⊗ₖ B := by
  ext a b
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

omit [DecidableEq Pt] in
/-- **A sandwiched factor moves by the products of the moves**: `Π_t J_h Π_t` moves through the passage as
`∑_(p, w, h') Π_p J_(h') Π_w ⊗ K_(t p) M_(h' h) K_(t w)`. -/
theorem rightCutMat_pinSandwich_moves (Pc : RefPassage Rg Y ℂ) (Pin : Pt → Matrix Rg Rg ℂ) (J : H → Matrix Rg Rg ℂ)
    (K : Pt → Pt → Matrix Y Y ℂ) (M : H → H → Matrix Y Y ℂ)
    (hPin : ∀ t, rightCutMat Pc (Pin t) = ∑ p, Pin p ⊗ₖ K t p)
    (hJ : ∀ h, rightCutMat Pc (J h) = ∑ h', J h' ⊗ₖ M h' h) (t : Pt) (h : H) :
    rightCutMat Pc (Pin t * J h * Pin t) =
      ∑ p, ∑ w, ∑ h', (Pin p * J h' * Pin w) ⊗ₖ (K t p * M h' h * K t w) := by
  rw [← rightCutMat_mul_rightCutMat, ← rightCutMat_mul_rightCutMat, hPin, hJ, Finset.sum_mul_sum,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- **Sandwiched factors combined along row coefficients move by the pin blocks alone** (Lemma 15.17): when
`∑_h T_t(ℓ, h) K_(t p) M_(h' h) K_(t w) = [p = w] f_(t p)(ℓ, h') K_(t p)`, the combination
`∑_h T_t(ℓ, h) Π_t J_h Π_t` moves as `∑_p (∑_(h') f_(t p)(ℓ, h') Π_p J_(h') Π_p) ⊗ K_(t p)`. -/
theorem rightCutMat_rowComb_sandwich (Pc : RefPassage Rg Y ℂ) (Pin : Pt → Matrix Rg Rg ℂ) (J : H → Matrix Rg Rg ℂ)
    (K : Pt → Pt → Matrix Y Y ℂ) (M : H → H → Matrix Y Y ℂ) {L : Type} (T : Pt → L → H → ℂ)
    (f : Pt → Pt → L → H → ℂ)
    (hPin : ∀ t, rightCutMat Pc (Pin t) = ∑ p, Pin p ⊗ₖ K t p)
    (hJ : ∀ h, rightCutMat Pc (J h) = ∑ h', J h' ⊗ₖ M h' h)
    (hx : ∀ t l h' p w, (∑ h, T t l h • (K t p * M h' h * K t w)) = if p = w then f t p l h' • K t p else 0)
    (t : Pt) (l : L) :
    rightCutMat Pc (∑ h, T t l h • (Pin t * J h * Pin t)) =
      ∑ p, (∑ h', f t p l h' • (Pin p * J h' * Pin p)) ⊗ₖ K t p := by
  have e1 : rightCutMat Pc (∑ h, T t l h • (Pin t * J h * Pin t)) =
      ∑ p, ∑ w, ∑ h', (Pin p * J h' * Pin w) ⊗ₖ (∑ h, T t l h • (K t p * M h' h * K t w)) := by
    rw [rightCutMat_sum]
    simp only [rightCutMat_smul, rightCutMat_pinSandwich_moves Pc Pin J K M hPin hJ, kronecker_finsum_right,
      Matrix.kronecker_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact Finset.sum_comm
  rw [e1]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p]
  · rw [kronecker_finsum_left]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [hx, ite_eq_left rfl, Matrix.kronecker_smul, Matrix.smul_kronecker]
  · intro w _ hw
    refine Finset.sum_eq_zero fun h' _ => ?_
    rw [hx, ite_eq_right (Ne.symm hw), Matrix.kronecker_zero]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- **Combined factors move among themselves** (Lemma 15.17): when moreover the far-end row
coefficients are combinations
of the rows of `T_p`, `f_(t p)(ℓ, ·) = ∑_(ℓ') X_(t p)(ℓ', ℓ) T_p(ℓ', ·)`, the combination
`A_(t, ℓ) = ∑_h T_t(ℓ, h) Π_t J_h Π_t` moves as `∑_(p, ℓ') A_(p, ℓ') ⊗ X_(t p)(ℓ', ℓ) K_(t p)`. -/
theorem rightCutMat_rowComb_moves (Pc : RefPassage Rg Y ℂ) (Pin : Pt → Matrix Rg Rg ℂ) (J : H → Matrix Rg Rg ℂ)
    (K : Pt → Pt → Matrix Y Y ℂ) (M : H → H → Matrix Y Y ℂ) {L : Type} [Fintype L] (T : Pt → L → H → ℂ)
    (X : Pt → Pt → L → L → ℂ)
    (hPin : ∀ t, rightCutMat Pc (Pin t) = ∑ p, Pin p ⊗ₖ K t p)
    (hJ : ∀ h, rightCutMat Pc (J h) = ∑ h', J h' ⊗ₖ M h' h)
    (hx : ∀ t l h' p w, (∑ h, T t l h • (K t p * M h' h * K t w)) =
      if p = w then (∑ l', X t p l' l * T p l' h') • K t p else 0)
    (x : Pt × L) :
    rightCutMat Pc (∑ h, T x.1 x.2 h • (Pin x.1 * J h * Pin x.1)) =
      ∑ z : Pt × L, (∑ h, T z.1 z.2 h • (Pin z.1 * J h * Pin z.1)) ⊗ₖ (X x.1 z.1 z.2 x.2 • K x.1 z.1) := by
  rw [rightCutMat_rowComb_sandwich Pc Pin J K M T (fun t p l h' => ∑ l', X t p l' l * T p l' h') hPin hJ hx,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.kronecker_smul, kronecker_finsum_left, Matrix.smul_kronecker, Finset.sum_smul, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]

/-- **Combined factors keeping the row index** (Lemma 15.17): when the far-end row coefficients are those of the target
pin, `∑_h T_t(ℓ, h) K_(t p) M_(h' h) K_(t w) = [p = w] T_p(ℓ, h') K_(t p)`, the combination moves as
`∑_z A_z ⊗ [z.2 = ℓ] K_(t z.1)`. -/
theorem rightCutMat_rowComb_keep (Pc : RefPassage Rg Y ℂ) (Pin : Pt → Matrix Rg Rg ℂ) (J : H → Matrix Rg Rg ℂ)
    (K : Pt → Pt → Matrix Y Y ℂ) (M : H → H → Matrix Y Y ℂ) {L : Type} [Fintype L] [DecidableEq L]
    (T : Pt → L → H → ℂ)
    (hPin : ∀ t, rightCutMat Pc (Pin t) = ∑ p, Pin p ⊗ₖ K t p)
    (hJ : ∀ h, rightCutMat Pc (J h) = ∑ h', J h' ⊗ₖ M h' h)
    (hx : ∀ t l h' p w, (∑ h, T t l h • (K t p * M h' h * K t w)) = if p = w then T p l h' • K t p else 0)
    (x : Pt × L) :
    rightCutMat Pc (∑ h, T x.1 x.2 h • (Pin x.1 * J h * Pin x.1)) =
      ∑ z : Pt × L, (∑ h, T z.1 z.2 h • (Pin z.1 * J h * Pin z.1)) ⊗ₖ (if z.2 = x.2 then K x.1 z.1 else 0) := by
  have hx' : ∀ t l h' p w, (∑ h, T t l h • (K t p * M h' h * K t w)) =
      if p = w then (∑ l', (if l' = l then (1 : ℂ) else 0) * T p l' h') • K t p else 0 := by
    intro t l h' p w
    rw [hx]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [rightCutMat_rowComb_moves Pc Pin J K M T (fun _ _ l' l => if l' = l then (1 : ℂ) else 0) hPin hJ hx' x]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z.2 = x.2
  · simp only [hz, ite_true, one_smul]
  · simp only [hz, ite_false, zero_smul]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
