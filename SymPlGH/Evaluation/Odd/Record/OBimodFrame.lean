module

public import SymPlGH.Evaluation.Odd.Record.FullPowerRep
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjoint
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootTwist

@[expose] public section

attribute [local simp] Function.swap

/-!
# Opened bimodule maps read on the regular frame (Lemmas 13.19, 13.25 and 15.17)

Lemma 13.19 (the opening of a word: the left multiplications of the reference and its right action
through the passage of the word), Lemma 15.17 (an actual bimodule projection on `F_R(T)`).

When the product of a record datum is read in `ℂ` as a product `m'` and the passage of the reference through a word
`u` as a matrix `c`, the value at the unit of an opened bimodule map of `u`, read in `ℂ`, commutes with the basis left
multiplications of `m'` beside the word (`OBimod.basisLeftMul_comm`) and with the basis right actions through `c`
(`OBimod.basisRightAct_comm`): the hypotheses of the full-power representative of Lemma 15.17.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
  {m' : Matrix R.Reg (R.Reg × R.Reg) ℂ} (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m' i (a, b))

include hm in
/-- The left multiplication by a basis point of the reference, read in `ℂ`. -/
theorem leftMulR_single_map (a : R.Reg) :
    (leftMulR (R.regAlgebra laws) (Pi.single a 1)).map L.complexEmbedding = basisLeftMul m' a := by
  ext i b
  simp only [Matrix.map_apply, leftMulR, basisLeftMul, Matrix.of_apply, regAlgebra, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hm]

include hm in
/-- The right multiplication by a basis point of the reference, read in `ℂ`. -/
theorem rightMulR_single_map (a : R.Reg) :
    (rightMulR (R.regAlgebra laws) (Pi.single a 1)).map L.complexEmbedding = basisRightMul m' a := by
  ext i b
  simp only [Matrix.map_apply, rightMulR, basisRightMul, Matrix.of_apply, regAlgebra, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hm]

include hm in
/-- **An opened bimodule map commutes with the basis left multiplications**, read in `ℂ`. -/
theorem OBimod.basisLeftMul_comm {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f) (a : R.Reg) :
    (basisLeftMul m' a ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ)) *
        (atUnit (R.regAlgebra laws) f).map L.complexEmbedding =
      (atUnit (R.regAlgebra laws) f).map L.complexEmbedding *
        (basisLeftMul m' a ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) := by
  have h := congrArg (Matrix.map · L.complexEmbedding) (hf.2.1 (Pi.single a 1))
  simp only [Matrix.map_mul] at h
  rw [kronOne_map, kronOne_map, leftMulR_single_map laws hm] at h
  exact h

include hm in
/-- **An opened bimodule map of a word commutes with the basis right actions through the passage of the word**, read
in `ℂ`, the passage of the reference through the word read as `c`. -/
theorem OBimod.basisRightAct_comm {u : List (Fin R.letters)} {f : R.OMap u u} (hf : R.OBimod laws f)
    {c : Matrix (WordIdx R.letterDim u × R.Reg) (R.Reg × WordIdx R.letterDim u) ℂ}
    (hc : (wordPassage (R.refPassage laws) u).c.map L.complexEmbedding = c) (a : R.Reg) :
    (atUnit (R.regAlgebra laws) f).map L.complexEmbedding * basisRightAct m' c a =
      basisRightAct m' c a * (atUnit (R.regAlgebra laws) f).map L.complexEmbedding := by
  have hcinv : (wordPassage (R.refPassage laws) u).cinv.map L.complexEmbedding = cᴴ := by
    rw [R.unitary_word laws u, ← hc]
    ext i j
    simp [RecordDatum.adj, Matrix.conjTranspose_apply, laws.conj_embedding, RCLike.star_def]
  have h := congrArg (Matrix.map · L.complexEmbedding) (hf.2.2 (Pi.single a 1))
  simp only [passRightAct, Matrix.map_mul] at h
  rw [oneKron_map, hcinv, hc, rightMulR_single_map laws hm] at h
  exact h

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
