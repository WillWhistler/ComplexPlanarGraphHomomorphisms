module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotImageCentral
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Coarse traces at a block from a block mask (Lemma 15.17)

Lemma 15.17 (the traces of the selected pieces against the blocks of the reference).

When a head piece `X` and a block projection `G` are commuting orthogonal projections and the trace of `G X` is
`d · c · tr E` with a mask coefficient `c ∈ {0, 1}`, the piece meets the block only if `c = 1`, and then the trace is
`d · tr E` (`trace_of_mask_of_ne_zero`): a commuting product of orthogonal projections with trace `0` vanishes
(`orthProj_mul_eq_zero_of_trace`). With the block masks of `cellHeadPiece_traces_col` (tested against the single
block `E_α`, `blockSum_single`), this is the coarse trace premise `hcoarseL` of the composite counts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open scoped ComplexOrder Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **A commuting product of two orthogonal projections with trace `0` vanishes.** -/
theorem orthProj_mul_eq_zero_of_trace {G X : Matrix n n ℂ} (hG : IsOrthProjection G) (hX : IsOrthProjection X)
    (hc : G * X = X * G) (ht : (G * X).trace = 0) : G * X = 0 := by
  have hh : (G * X)ᴴ = G * X := by rw [conjTranspose_mul, hX.hermitian, hG.hermitian, hc]
  have hi : (G * X) * (G * X) = G * X := by
    calc G * X * (G * X) = G * (X * G) * X := by simp only [Matrix.mul_assoc]
      _ = G * (G * X) * X := by rw [hc]
      _ = G * X := by rw [← Matrix.mul_assoc, hG.idempotent, Matrix.mul_assoc, hX.idempotent]
  have e : ((G * X)ᴴ * (G * X)).trace = 0 := by rw [hh, hi, ht]
  exact (Matrix.trace_conjTranspose_mul_self_eq_zero_iff).1 e

/-- **The coarse trace at a block from a mask coefficient**: if `tr(G X) = d (c tr E)` with `c ∈ {0, 1}` and `G X ≠ 0`
for commuting orthogonal projections, then `tr(G X) = d tr E`. -/
theorem trace_of_mask_of_ne_zero {G X : Matrix n n ℂ} (hG : IsOrthProjection G) (hX : IsOrthProjection X)
    (hc : G * X = X * G) (d c tE : ℂ) (hcm : c = 0 ∨ c = 1) (htr : (G * X).trace = d * (c * tE))
    (hne : G * X ≠ 0) : (G * X).trace = d * tE := by
  rcases hcm with h | h
  · exact absurd (orthProj_mul_eq_zero_of_trace hG hX hc (by rw [htr, h, zero_mul, mul_zero])) hne
  · rw [htr, h, one_mul]

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- **A block mask tested against one block**: `tr((Σ p_β E_β) E_α) = p_α tr E_α`. -/
theorem blockSum_single (p : Fin X.refUnits.blocks → ℂ) (α : Fin X.refUnits.blocks) :
    ((∑ β, p β • X.blockE β) * ∑ β, (Pi.single α (1 : ℂ) : Fin X.refUnits.blocks → ℂ) β • X.blockE β).trace =
      p α * (X.blockE α).trace := by
  have e : (∑ β, (Pi.single α (1 : ℂ) : Fin X.refUnits.blocks → ℂ) β • X.blockE β) = X.blockE α := by
    rw [Finset.sum_eq_single α (fun β _ hb => by
      rw [Pi.single_apply, ite_eq_right_iff.2 (fun h => absurd h hb), zero_smul]) (by simp),
      Pi.single_eq_same, one_smul]
  rw [e, X.blockSum_mul_blockE, Matrix.trace_smul, smul_eq_mul]

/-- One block beside the identity, as a block combination beside the identity. -/
theorem single_blockE_kron {W : Type} [Fintype W] [DecidableEq W] (α : Fin X.refUnits.blocks) :
    (∑ β, (Pi.single α (1 : ℂ) : Fin X.refUnits.blocks → ℂ) β • (X.blockE β ⊗ₖ (1 : Matrix W W ℂ))) =
      X.blockE α ⊗ₖ (1 : Matrix W W ℂ) := by
  rw [Finset.sum_eq_single α (fun β _ hb => by
      rw [Pi.single_apply, ite_eq_right_iff.2 (fun h => absurd h hb), zero_smul]) (by simp),
    Pi.single_eq_same, one_smul]

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
