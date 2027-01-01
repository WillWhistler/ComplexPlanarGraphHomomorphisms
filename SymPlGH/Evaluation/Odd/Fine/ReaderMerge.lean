module

public import SymPlGH.Evaluation.Odd.Fine.MergeCopy
public import SymPlGH.Evaluation.Odd.Fine.OpenedReaders

/-!
# The opened readers at the slots, read through the merges, are the reader of the points (Lemma 15.16)

See Section 15.

The reader of a code on a carrier is a natural map from the line of the code beside the carrier to the
carrier (`hom_codeReaderMat`). The opened readers at the slots of the code, stacked over the copies and read
through the merges, are the opening of the reader (`merge_reader_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y} {s₀ : σ}

/-- The matrix of a reader: `(x, y) ↦ ρ_x y`. -/
def codeReaderMat (ρ : F.Reader P s₀) : Matrix Y (F.X s₀ × Y) ℂ := Matrix.of fun y' q => ρ.proj q.1 y' q.2

/-- **The reader is natural** from the line of the code beside the carrier to the carrier. -/
theorem hom_codeReaderMat (ρ : F.Reader P s₀) :
    CodeFamily.Carrier.Hom ((F.lineCarrier s₀).tensor P) P (codeReaderMat ρ) := by
  intro t a c
  rw [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
  ext y' ⟨x, y⟩
  have h := congrFun (congrFun (ρ.natural t a c x) y') y
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, codeReaderMat, Matrix.of_apply] at h ⊢
  rw [h]
  simp only [CodeFamily.lineCarrier, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun y2 _ => ?_
  ring

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- The opened readers at the slots stacked over the copies. -/
def stackedReader (ρ : F.Reader P s₀) : Matrix (Fin k × Y) (Fin k × (Fin (F.slotCount sort s₀) × Y)) ℂ :=
  Matrix.of fun a b => carrierSlotReader R P ρ b.2.1 a (b.1, b.2.2)

set_option maxHeartbeats 1000000 in
/-- **The opened readers at the slots, read through the merges, are the opened reader** (Lemma 15.16). -/
theorem merge_reader_eq (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (ρ : F.Reader P s₀) :
    stackedReader R ρ * rtensorMat (codeMergeMat R s₀) Y = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ codeReaderMat ρ := by
  set H := fun (a : Fin (F.slotCount sort s₀)) (x : F.X s₀) => rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ a x)
  have hmul : ∀ a x' x k' k₀, ∑ k1, H a x' k' k1 * H a x k1 k₀ = if x' = x then H a x k' k₀ else 0 := by
    intro a x' x k' k₀
    have h := congrFun (congrFun (slotIdem_mul_points R s₀ a x' x) k') k₀
    rw [Matrix.mul_apply] at h
    rw [h]
    by_cases hx : x' = x
    · simp only [hx, ite_true]
      rfl
    · simp only [hx, ite_false, Matrix.zero_apply]
  have hsum : ∀ x k' k₀, ∑ a, H a x k' k₀ = if k' = k₀ then 1 else 0 := by
    intro x k' k₀
    have h := congrFun (congrFun (sum_slotIdem R full s₀ x) k') k₀
    rw [Matrix.sum_apply] at h
    rw [h, Matrix.one_apply]
  have hN : ∀ (a : Fin k × Fin (F.slotCount sort s₀)) (b : Fin k × F.X s₀),
      codeMergeMat R s₀ a b = H a.2 b.2 a.1 b.1 := fun _ _ => rfl
  have hR : ∀ (a : Fin (F.slotCount sort s₀)) (p q : Fin k × Y),
      carrierSlotReader R P ρ a p q = ∑ x, H a x p.1 q.1 * ρ.proj x p.2 q.2 := by
    intro a p q
    simp [carrierSlotReader, actionReader, Matrix.sum_apply, H]
  clear_value H
  ext ⟨k', y'⟩ ⟨k₀, x, y⟩
  simp only [stackedReader, rtensorMat, hN, hR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, codeReaderMat, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  calc ∑ k1, ∑ a, ∑ x3, H a x3 k' k1 * ρ.proj x3 y' y * H a x k1 k₀
      = ∑ a, ∑ x3, ρ.proj x3 y' y * ∑ k1, H a x3 k' k1 * H a x k1 k₀ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x3 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k1 _ => ?_
        ring
    _ = ∑ a, ρ.proj x y' y * H a x k' k₀ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hmul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = _ := by
        rw [← Finset.mul_sum, hsum, mul_comm]

end SymPlGH.Evaluation.Odd.Fine
