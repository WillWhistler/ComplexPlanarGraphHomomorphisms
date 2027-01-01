module

public import SymPlGH.Paper.Section15PiecesChartGramCore

/-!
# Realisability of the closed chart Gram

The action beside a wire, the intervening operator and the adjoint action
compose on the doubled wire. Closing that wire preserves realisability.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

/-- Reassociate three wires and act on the last two. -/
theorem chartActBeside_realisable
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {U H Y : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]
    {A : WordChart R U} {W : WordChart R H} {Z : WordChart R Y}
    (hA : A.Realisable A 1) (hW : W.Realisable W 1) (hZ : Z.Realisable Z 1)
    {B : Matrix Y (H × Y) ℂ} {c : ℂ} (hB : (W.tensor Z).Realisable Z (c • B)) :
    ((A.tensor W).tensor Z).Realisable (A.tensor Z) (c • chartActBeside U B) := by
  refine ((WordChart.Realisable.assocR hA hW hZ).comp (hA.tensor hB)).of_eq ?_
  rw [Matrix.kronecker_smul, Matrix.smul_mul, mul_coordRelabel, Equiv.symm_symm]
  rfl

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

local notation "DW" => KindCharts.legString (shoreKindCharts M) [false, true]
local notation "Y₂" => strType q [false, true]

include conj keep positive in
/-- Closing the doubled wire of the chart Gram gives a realisable map up to a nonzero scalar. -/
theorem chartClosedGram_realisable
    {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    {A : WordChart (FramedCyclicPresentation.localPalette D period) U}
    {W : WordChart (FramedCyclicPresentation.localPalette D period) H}
    (hA : A.Realisable A 1) (hW : W.Realisable W 1)
    {B : Matrix Y₂ (H × Y₂) ℂ} {F : Matrix (U × Y₂) (U × Y₂) ℂ}
    (hB : ∃ c : ℂ, c ≠ 0 ∧ (W.tensor DW).Realisable DW (c • B))
    (hF : ∃ c : ℂ, c ≠ 0 ∧ (A.tensor DW).Realisable (A.tensor DW) (c • F)) :
    ∃ c : ℂ, c ≠ 0 ∧ (A.tensor W).Realisable (A.tensor W) (c • chartClosedGram B F) := by
  obtain ⟨b, hb, hact⟩ := hB
  obtain ⟨f, hf, hop⟩ := hF
  have ht := chartActBeside_realisable hA hW (legString_wire (M := M) C positive [false, true]) hact
  have hg := ht.comp (hop.comp (ht.adjoint C conj keep))
  refine ⟨b * (f * star b), mul_ne_zero hb (mul_ne_zero hf (star_ne_zero.mpr hb)),
    (ptrR_realisable M conj keep positive (hA.tensor_one hW) hg).of_eq ?_⟩
  simp only [chartClosedGram, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    ptrR_smul', smul_smul]

end SymPlGH.Paper.Section15Steps

