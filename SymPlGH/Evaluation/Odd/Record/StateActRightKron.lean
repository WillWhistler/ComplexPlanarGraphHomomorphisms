module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyRightColumns
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyMirrorPositions
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyDichotomy
/-!
# The action of a state from the right through a map acting as the identity on the reference, in Kronecker form
(Lemmas 15.17 and 15.16)

Lemma 15.17,
Lemma 15.16 (the contraction of a block against a letter by caps).

The action of a state `c` of `H` on a letter `a` from the right through `G : [a] ++ H → [a]` is read in the chart as
`U(G) U(1_a ⊗ c)` (`RecordDatum.wordMatChart_stateActRight`), and `U(1_a ⊗ c)` is the loop of `U(c)` through the passage
of the reference through `a`. A state is the sum of its slices beside the coordinate columns of its word
(`RecordDatum.unitValC_state_eq_sum_slices`). When `G` acts as the identity on the reference, `U(G) = 1_R ⊗ K` (a
contraction by caps, the cap pattern being a parameter), and the slices of `c` pass `a` in Kronecker form,
`c⁻¹ (1 ⊗ S_z) c = ∑_t B'_(z t) ⊗ Q_(z t)`, the action is `∑_(z, t) B'_(z t) ⊗ K (Q_(z t) ⊗ E_z)`
(`RecordDatum.wordMatChart_stateActRight_kron`). This reads the plain right action of a block on a letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Loop

variable {Λ Y W W' : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
  [Fintype W'] [DecidableEq W']

/-- **The loop of a sum of Kronecker products with rectangular second factors**: if
`c⁻¹ (1 ⊗ B_w) c = ∑_t B'_(w t) ⊗ Q_(w t)`, the loop of `∑_w B_w ⊗ P_w` is `∑_(w, t) B'_(w t) ⊗ (Q_(w t) ⊗ P_w)`. -/
theorem loopC_sum_kron_rect (P : RefPassage Λ Y ℂ) {ι : Type} [Fintype ι] (B : ι → Matrix Λ Λ ℂ)
    (Q : ι → Matrix W' W ℂ) {κ : ι → Type} [∀ w, Fintype (κ w)] (B' : ∀ w, κ w → Matrix Λ Λ ℂ)
    (Q' : ∀ w, κ w → Matrix Y Y ℂ) (hB : ∀ w, RecordDatum.rightCutMat P (B w) = ∑ t, B' w t ⊗ₖ Q' w t) :
    loopC P (∑ w, B w ⊗ₖ Q w) = ∑ wt : (Σ w, κ w), B' wt.1 wt.2 ⊗ₖ (Q' wt.1 wt.2 ⊗ₖ Q wt.1) := by
  ext ⟨r, y', w'⟩ ⟨b, y, w⟩
  rw [loopC_apply, Matrix.sum_apply, Fintype.sum_sigma]
  have h : ∀ w0, ∑ t, (B' w0 t ⊗ₖ (Q' w0 t ⊗ₖ Q w0)) (r, (y', w')) (b, (y, w)) =
      RecordDatum.rightCutMat P (B w0) (r, y') (b, y) * Q w0 w' w := by
    intro w0
    rw [hB w0, Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [kroneckerMap_apply, mul_assoc]
  rw [Finset.sum_congr rfl fun w0 _ => h w0]
  simp only [rightCutMat_apply, Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul]
  symm
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y₁ _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun s' _ => ?_)
  refine Finset.sum_congr rfl fun w0 _ => ?_
  ring

end Loop

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
