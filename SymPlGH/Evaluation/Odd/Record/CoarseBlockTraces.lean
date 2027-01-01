module

public import SymPlGH.Evaluation.Odd.Record.FramePieceCountsOrth
public import SymPlGH.Evaluation.Odd.Record.CoarseMaskTrace
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The coarse traces of the head pieces at a block from their block masks (Lemma 15.17)

Lemma 15.17 (the head pieces `E_c Θ_i` are commuting orthogonal projections in the frame),
Lemma 15.17 (the traces of the selected pieces against the blocks of the reference).

The block projection `G = E_α ⊗ 1` and a head piece `E_c Θ_i` are commuting orthogonal projections: `E_α` is a
self-adjoint idempotent left multiplication, and the cuts and the opened readers commute with the left
multiplications. So when the traces of the head piece against the block combinations are those of one `0/1` block
mask, `tr((Σ c_β E_β ⊗ 1) E_c Θ_i) = d_B tr((Σ p_β E_β)(Σ c_β E_β))`, the piece meets `E_α` only at `p_α = 1`, and
then `tr((E_α ⊗ 1) E_c Θ_i) = d_B tr E_α` (`ExtendedReaders.HeadCuts.hcoarseL_of_masks`): the coarse trace premise
of the composite counts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd} {E : X.ExtendedReaders}

open scoped Notation.WY Notation.Θ

/-- **A block projection beside the identity is an orthogonal projection.** -/
theorem blockE_kron_isOrthProjection (a : Fin 2) (α : Fin X.refUnits.blocks) :
    IsOrthProjection (X.blockE α ⊗ₖ (1 : Matrix (WY a) (WY a) ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, X.blockE_mul, ite_eq_left rfl, Matrix.one_mul]
  · rw [Matrix.conjTranspose_kronecker, blockE_herm, Matrix.conjTranspose_one]

namespace ExtendedReaders.HeadCuts

variable (H : E.HeadCuts)

/-- **A head piece is an orthogonal projection** (Lemma 15.17). -/
theorem piece_isOrthProjection (a : Fin 2) (p : Fin (E.rs a).n × H.Cut a) :
    IsOrthProjection (H.cut a p.2 * Θ a p.1) := by
  refine ⟨?_, H.piece_herm a p⟩
  have e := H.piece_orth a p p
  rw [ite_eq_left rfl] at e
  exact e

end ExtendedReaders.HeadCuts

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
