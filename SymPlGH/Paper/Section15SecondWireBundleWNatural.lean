module

public import SymPlGH.Paper.Section15SecondWireBundleW
public import SymPlGH.Paper.Section15PassingNatAt

/-!
# Lemma 15.43, (15.passingnat) at the place: the maps of `𝔉₀` pass the cut passages of the bundles

The cut passages of the objects of the bundles through a string of legs returning to the place (`bundleCutPass`)
commute with every map of `𝔉₀` between the objects (15.passingnat, for the wire `T` cut at the place), in particular
at the single leg `Vᵛ`.

* `bundleCutPass_natural`: `c_{X', T} (f ⊗ 1) = (1 ⊗ f) c_{X, T}` for `f ∈ 𝔉₀`;
* `bundleCutPass_natural_of_smul`: the same for a map with a nonzero multiple in `𝔉₀`.

Paper: Lemma 15.43, (PS1)–(PS3), (15.passingnat); Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Bundle

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The maps of `𝔉₀` commute with the cut passages of the bundles** (15.passingnat at the place): for `f ∈ 𝔉₀`
from the object of `B` to that of `B'`, `c_{X', T} (f ⊗ 1) = (1 ⊗ f) c_{X, T}` at every string of legs `T`. -/
theorem bundleCutPass_natural
    (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f) (T : List Bool) :
    bundleCutPass M xfer roots conj keep positive d hpc B' T * (f ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ f) * bundleCutPass M xfer roots conj keep positive d hpc B T :=
  F0Map.cutComp_natural xfer roots conj keep positive hpc hf
    ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T)

/-- **A map with a nonzero multiple in `𝔉₀` commutes with the cut passages of the bundles.** -/
theorem bundleCutPass_natural_of_smul
    (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map B.X B'.X (c • f)) (T : List Bool) :
    bundleCutPass M xfer roots conj keep positive d hpc B' T * (f ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ f) * bundleCutPass M xfer roots conj keep positive d hpc B T := by
  obtain ⟨c, hc, hcf⟩ := hf
  have h := bundleCutPass_natural M xfer roots conj keep positive d hpc B B' hcf T
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul] at h
  exact smul_right_injective _ hc h

end Bundle

end SymPlGH.Paper.Section15Steps
