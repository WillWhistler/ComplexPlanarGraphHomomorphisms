module

public import SymPlGH.Evaluation.Odd.Record.CodeVectorImages

/-!
# Orthogonal idempotents and the unit of a code through its image at one slot (Lemmas 13.19 and 15.17)

Lemma 13.19 (the slot embedding of a code is multiplicative and unital), Lemma 15.17
(the `Z` controls are orthogonal projections), Lemma 15.17 (the unit of the comparison code).

Through the image `γ_i(v) = ∑_h v_h γ_i(e_h)` of a code at a slot (`codeImage`): orthogonal idempotents of the code
have orthogonal idempotent images (`vecProd_codeImage_orth`), the image of the unit of the code is the unit of the
frame (`codeImage_unit`), and images of a finite sum are sums of images (`codeImage_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **Orthogonal idempotents of a code have orthogonal idempotent images at a slot.** -/
theorem vecProd_codeImage_orth {ι : Type} [DecidableEq ι] (s : σ) (i : Fin (Fintype.card (C.X s)))
    (P : ι → (F.code s).H → ℂ)
    (hP : ∀ a b, (F.code s).m *ᵥ (fun p => P a p.1 * P b p.2) = if a = b then P a else 0) (a b : ι) :
    vecProd R.toSlotFrame.mul (codeImage R s i (P a)) (codeImage R s i (P b)) =
      if a = b then codeImage R s i (P a) else 0 := by
  rw [vecProd_codeImage]
  have e : (fun x => ∑ h, ∑ h', (F.code s).m x (h, h') * P a h * P b h') =
      (F.code s).m *ᵥ (fun p => P a p.1 * P b p.2) := by
    funext x
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_assoc]
  rw [e, hP]
  split_ifs
  · rfl
  · unfold codeImage
    simp

/-- **The image of the unit of a code at a slot is the unit of the frame** (Lemma 13.19). -/
theorem codeImage_unit (s : σ) (i : Fin (Fintype.card (C.X s))) :
    codeImage R s i (fun h => (F.code s).η h ()) = R.toSlotFrame.unit := by
  have e := C.gmat_mul_unit s ((Fintype.equivFin (C.X s)).symm i)
  funext t
  have hu : R.toSlotFrame.unit t = ∑ r, R.ιᴴ t r * C.frameCode.η r () := by
    change (R.ιᴴ * C.frameCode.η) t () = _
    rw [Matrix.mul_apply]
  rw [hu, ← e]
  simp only [codeImage, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, copyImage_eq R, frameSlotState,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, pointCol, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The image of a finite sum of vectors is the sum of the images.** -/
theorem codeImage_sum {ι : Type} [Fintype ι] (s : σ) (i : Fin (Fintype.card (C.X s))) (P : ι → (F.code s).H → ℂ) :
    ∑ a, codeImage R s i (P a) = codeImage R s i (∑ a, P a) := by
  unfold codeImage
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_apply, Finset.sum_smul]

end SymPlGH.Evaluation.Odd.Record
