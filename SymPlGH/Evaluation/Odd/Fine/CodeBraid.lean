module

public import SymPlGH.Evaluation.Odd.Fine.CodeLaws
public import SymPlGH.Evaluation.Frames.CableBraid
public import SymPlGH.Core.TwoCurrentChartProjection

/-!
# The braid relations of the fine codes (Lemma 15.16)

Lemma 15.16 (every cabled passage through a word satisfies the braid
relations; cabled and restricted to the code ranges, they give the braid relations of the codes;
every pure and mixed braid relation of the family holds).

From the half-braid of three fine strands (`FineCodeData.braid`), cabling the first strand into its
pair and compressing it to the atoms of its code gives the half-braid of a code with two strands;
inverting the crossing exchanges the roles of the two passing objects, so the second strand is
cabled and compressed in the same way; cabling the carrier into its pair and compressing it to the
atoms gives the half-braid of three fine codes (`cross_braid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- The passage of a code through a pair slides along the atom chart of the pair. -/
theorem pass_pair_slide (s t : Bool) :
    successiveCarrierPassage (d.pass s t) (d.pass s t) * ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ d.B t) =
      (d.B t ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) * d.cross s t := by
  have u := d.pass_unitary s t
  have h := successiveCarrierPassage_unitary (d.pass s t) (d.pass s t) u.1 u.2 u.1 u.2
  have r := restrictBetweenCurrentCharts_of_projection (d.B t) (d.B t) (d.B_isometry t) (d.B_isometry t)
    _ h.1 (d.pass_support s t)
  have eq : d.cross s t = restrictBetweenCurrentCharts (d.B t) (d.B t)
      (successiveCarrierPassage (d.pass s t) (d.pass s t)) := by
    rw [cross, restrictProbePassage_eq_compression, restrictBetweenCurrentCharts, Matrix.mul_assoc]
  rw [eq]
  exact r.1

/-- The half-braid of a code with two strands. -/
theorem pass_braid (s t u : Bool) : ProbeHalfBraid (d.pass s t) (d.pass s u) (d.exch t u) := by
  have hb := Frames.ProbeHalfBraid.jointPass (d.braid s t u) (d.braid s t u)
  exact ProbeHalfBraid.compress_probes hb (d.B s) (1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ)
    (d.B_isometry s) (by rw [Matrix.conjTranspose_one, Matrix.one_mul]) (d.pass_forward s u)
    (MatrixPassNatural.one _) (d.pass_forward s t)

/-- The half-braid of two codes with a strand. -/
theorem pass_pass_braid (s t u : Bool) : ProbeHalfBraid (d.cross s t) (d.pass s u) (d.pass t u) := by
  have u₁ := d.pass_unitary s t
  have h1 := ProbeHalfBraid.inverse_cross (d.pass_braid s t u) u₁.1 u₁.2
  have h2 := Frames.ProbeHalfBraid.jointPass h1 h1
  have v := successiveCablePassage_unitary (d.pass s t)ᴴ (d.pass s t)ᴴ
    (by rw [Matrix.conjTranspose_conjTranspose]; exact u₁.2) (by rw [Matrix.conjTranspose_conjTranspose]; exact u₁.1)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact u₁.2) (by rw [Matrix.conjTranspose_conjTranspose]; exact u₁.1)
  have h3 := ProbeHalfBraid.inverse_cross (show ProbeHalfBraid (successiveCablePassage (d.pass s t)ᴴ (d.pass s t)ᴴ)
      (successiveCablePassage (d.exch t u) (d.exch t u)) (d.pass s u) from h2) v.1 v.2
  have h4 : ProbeHalfBraid (successiveCarrierPassage (d.pass s t) (d.pass s t)) (d.pass s u)
      (successiveCablePassage (d.exch t u) (d.exch t u)) := h3
  exact ProbeHalfBraid.compress_probes h4 (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) (d.B t)
    (by rw [Matrix.conjTranspose_one, Matrix.one_mul]) (d.B_isometry t) (MatrixPassNatural.one _)
    (d.pass_forward t u) (d.pass_pair_slide s t)

/-- **The braid relations of the fine codes** (Lemma 15.16 cabled and restricted to the codes). -/
theorem cross_braid (s t u : Bool) : ProbeHalfBraid (d.cross s t) (d.cross s u) (d.cross t u) := by
  have h := ProbeHalfBraid.successiveCarrier (d.pass_pass_braid s t u) (d.pass_pass_braid s t u)
  exact ProbeHalfBraid.restrict h (d.B u) (d.B_isometry u) (d.pass_block_slide s u) (d.pass_block_slide t u)

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
