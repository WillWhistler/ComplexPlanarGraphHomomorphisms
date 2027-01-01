module

public import SymPlGH.Evaluation.Odd.Fine.CopiesSwap
public import SymPlGH.Evaluation.Odd.Fine.MergeUnitary
public import SymPlGH.Even.Record.ActionReaderPoint
public import SymPlGH.Evaluation.Odd.Fine.BankTransport
public import SymPlGH.Evaluation.Odd.Fine.FrontPassage

/-!
# The merges carry the passage of a code through a carrier to the exchange of copies (Section 15)

See Section 15.

For a carrier `P` and a code `s₀`, the merges `N = codeMergeMat R s₀` intertwine the passage of the
reference through `P` beside the points of the code, followed by the passage of the code through `P`, with
the passage of the reference through `P` beside the copies after the exchange of the copies with `P`
(`merge_passIn`). The rows of `N` are the right multiplications by the slot images; the reference passes a
product factor by factor (`compPass_mul'`) and a slot image as the code (`slotPointed_passes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- A triple finite sum may be taken in reverse order. -/
alias finset_sum_comm3 := SymPlGH.Evaluation.Odd.Fine.sum_reverse₃

/-- **The merges carry the code passage to the exchange of copies** (Lemma 15.16). -/
theorem merge_passIn (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (pt : ∀ s, F.X s)
    (P : F.Carrier Y) (s₀ : σ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ codeMergeMat R s₀) * passInMat (F.compPass P sort R.ι) (F.X s₀) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ P.pass s₀) =
      passInMat (F.compPass P sort R.ι) (Fin (F.slotCount sort s₀)) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (F.slotCount sort s₀)) Y) *
        rtensorMat (codeMergeMat R s₀) Y := by
  set c := F.compPass P sort R.ι
  set m := F.compMulOf sort R.ι
  set γ := fun (a : Fin (F.slotCount sort s₀)) (t : Fin k) (x : F.X s₀) => slotIdem R s₀ a x t
  have hpass : ∀ a y1 s x y0, ∑ t, c (y1, s) (t, y0) * γ a t x =
      ∑ x2, γ a s x2 * P.pass s₀ (y1, x2) (x, y0) := by
    intro a y1 s x y0
    have h := congrFun (congrFun (slotPointed_passes R full pt P s₀ a) (y1, s)) (x, y0)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    erw [Matrix.mul_apply] at h
    simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at h
    exact h
  have hmul := R.compPass_mul' P
  ext ⟨y, k', a⟩ ⟨k₀, x, y0⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    passInMat, rtensorMat, swapMat, codeMergeMat, rightMulM, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Prod.mk.injEq, ite_and]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hp' : ∀ y1 s, ∑ t, c (y1, s) (t, y0) * slotIdem R s₀ a x t =
      ∑ x2, slotIdem R s₀ a x2 s * P.pass s₀ (y1, x2) (x, y0) := fun y1 s => hpass a y1 s x y0
  symm
  calc ∑ k3, c (y, k') (k3, y0) * ∑ t, m k3 (k₀, t) * slotIdem R s₀ a x t
      = ∑ t, (∑ k3, c (y, k') (k3, y0) * m k3 (k₀, t)) * slotIdem R s₀ a x t := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ t, (∑ y1, ∑ s, ∑ t', c (y1, s) (t, y0) * c (y, t') (k₀, y1) * m k' (t', s)) *
          slotIdem R s₀ a x t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hmul y k' k₀ t y0]
    _ = ∑ y1, ∑ s, ∑ t', c (y, t') (k₀, y1) * m k' (t', s) *
          ∑ t, c (y1, s) (t, y0) * slotIdem R s₀ a x t := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t' _ => ?_
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = ∑ y1, ∑ s, ∑ t', c (y, t') (k₀, y1) * m k' (t', s) *
          ∑ x2, slotIdem R s₀ a x2 s * P.pass s₀ (y1, x2) (x, y0) := by
        simp only [hp']
    _ = ∑ y1, ∑ x2, (∑ t', (∑ s, m k' (t', s) * slotIdem R s₀ a x2 s) * c (y, t') (k₀, y1)) *
          P.pass s₀ (y1, x2) (x, y0) := by
        refine Finset.sum_congr rfl fun y1 _ => ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [finset_sum_comm3]
        refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun s _ => ?_
        ring


/-- **The exchange of the copies with a carrier, read through the merges, is the passage of the code
through the carrier**: `(L(c, Nᴴ))ᴴ (1 ⊗ c_D) (Nᴴ ⊗ 1) = 1 ⊗ swap`. -/
theorem merge_swap_eq (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (pt : ∀ s, F.X s)
    (P : F.Carrier Y) (s₀ : σ) :
    (rtensorMat (1 : Matrix (Fin k × Y) (Fin k × Y) ℂ) (F.X s₀) *
          ltensorMat (F.compPass P sort R.ι) (codeMergeMat R s₀)ᴴ)ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ P.pass s₀) *
        (rtensorMat (codeMergeMat R s₀)ᴴ Y *
          ltensorMat (F.compPass (F.copiesCarrier (Fin (F.slotCount sort s₀))) sort R.ι)
            (1 : Matrix (Fin k × Y) (Fin k × Y) ℂ)) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (F.slotCount sort s₀)) Y := by
  obtain ⟨u₁, u₂⟩ := codeMergeMat_unitary R full s₀
  have hc := R.compPass_unitary' P
  rw [rtensorMat_one, Matrix.one_mul, ltensorMat_one _ (R.compPass_unitary' _).1, Matrix.mul_one,
    ltensorMat_adjoint, conjTranspose_conjTranspose]
  unfold ltensorMat
  have key := merge_passIn R full pt P s₀
  calc (passInMat (F.compPass P sort R.ι) (Fin (F.slotCount sort s₀)))ᴴ *
          ((1 : Matrix Y Y ℂ) ⊗ₖ codeMergeMat R s₀) * passInMat (F.compPass P sort R.ι) (F.X s₀) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ P.pass s₀) * rtensorMat (codeMergeMat R s₀)ᴴ Y
      = (passInMat (F.compPass P sort R.ι) (Fin (F.slotCount sort s₀)))ᴴ *
          (((1 : Matrix Y Y ℂ) ⊗ₖ codeMergeMat R s₀) * passInMat (F.compPass P sort R.ι) (F.X s₀) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ P.pass s₀)) * rtensorMat (codeMergeMat R s₀)ᴴ Y := by
        simp only [Matrix.mul_assoc]
    _ = (passInMat (F.compPass P sort R.ι) (Fin (F.slotCount sort s₀)))ᴴ *
          passInMat (F.compPass P sort R.ι) (Fin (F.slotCount sort s₀)) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (F.slotCount sort s₀)) Y) *
          (rtensorMat (codeMergeMat R s₀) Y * rtensorMat (codeMergeMat R s₀)ᴴ Y) := by
        rw [key]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [passInMat_adj_mul _ hc.1, Matrix.one_mul, ← rtensorMat_mul, u₂, rtensorMat_one, Matrix.mul_one]

end SymPlGH.Evaluation.Odd.Fine
