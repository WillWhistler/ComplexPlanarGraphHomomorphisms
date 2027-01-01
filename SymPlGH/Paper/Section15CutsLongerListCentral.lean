module

public import SymPlGH.Paper.Section15CutsLongerListCarrier
public import SymPlGH.Paper.Section15BundlesJointNumbering
public import SymPlGH.Paper.Section13CompletionActions

/-!
# Lemma 15.72(iii): the passage test for a central element is the agreement of its two actions

For a carrier `V` of a family of codes and a central element `z` of the algebra `𝒩` of numberings, the passage
`p_V` of the regular frame through `V` is natural for the left multiplication `L_z` exactly when the two actions of
`z` on `𝒩 ⊗ V` agree (`agree_iff_passNatural`): the right action is `p_V^* (1 ⊗ R_z) p_V`, and `R_z = L_z`. For a
bundle, the agreement on the whole numbered bundle is the agreement on the part at every place
(`bundle_agree_iff_places`): the place projections `Θ_c` of Lemma 15.67 are orthogonal and sum to `1`.

* `agree_iff_passNatural`: **the two actions of a central `z` agree exactly when `p_V` is natural for `L_z`**;
* `zero_iff_places`: a matrix on `𝒩 ⊗ B̲` vanishes exactly when it vanishes on the range of every `Θ_c`;
* `bundle_agree_iff_places`: **the passage test at a bundle is the agreement at every place**.

Paper: Lemmas 13.19, 15.67; Lemma 15.72(iii); step 15.p.9.cuts.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (FrobCode FrobPassLaws FrobCodeFamily FrobMixedCrossing)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **The two actions of a central element agree exactly when the passage is natural for it** (Lemma 13.19):
for a carrier `V` and `z` central in `𝒩` (`L_z = R_z`), the right action `p_V^* (1 ⊗ R_z) p_V` of `z` on
`𝒩 ⊗ V` is its left action `L_z ⊗ 1` exactly when `p_V (L_z ⊗ 1) = (1 ⊗ L_z) p_V`. -/
theorem agree_iff_passNatural {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
    (R : Cd.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) (z : Fin k → ℂ)
    (hz : leftMulR (frobRegAlg R) z = rightMulR (frobRegAlg R) z) :
    SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
        leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ) ↔
      MatrixPassNatural (R.carrierPass V) (R.carrierPass V) (leftMulR (frobRegAlg R) z) := by
  have hR : SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
      (R.carrierPass V)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ leftMulR (frobRegAlg R) z) * R.carrierPass V := by
    rw [← SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
      (frobRefPass R V) (passLeft_of_passMul (frobRegAlg R) (frobRefPass R V) (frobRefPass_productLaw R V))
      (frobRefPass_unit R V) z, hz]
    rfl
  obtain ⟨hu1, hu2⟩ := R.carrierPass_unitary V
  rw [hR]
  unfold MatrixPassNatural
  constructor
  · intro h
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu2, Matrix.one_mul]
  · intro h
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, hu1, Matrix.one_mul]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {positive : 0 < q} {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}

/-- **A matrix on the numbered bundle vanishes exactly when it vanishes on the part at every place** (Lemma 15.67):
the place projections `Θ_c` sum to `1`. -/
theorem zero_iff_places (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (Cs : (jointFamily lxfer W).Coords) {k : ℕ}
    (R : Cs.FrameResolution k) (O : SymPlGH.Evaluation.Odd.OuterOpening (shoreFamily M))
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (Δ : Matrix (Fin k × B.L) (Fin k × B.L) ℂ) :
    Δ = 0 ↔ ∀ l r, O.sort l = false → O.sort r = true →
      Δ * (Codes.FrameChain.frameChainOf (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O R).realizeMat
        (numTheta O.res (partBim M xfer roots conj keep positive d B) l r) = 0 := by
  have full := (shoreFamily M).card_pt_of_full O.sort O.full
  obtain ⟨-, -, hsum⟩ := realizedTheta_facts O.res (partBim M xfer roots conj keep positive d B)
    (Codes.FrameChain.frameChainOf (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O R)
    (shoreFamily_mixedLiteral M) full
  constructor
  · intro h l r _ _
    rw [h, Matrix.zero_mul]
  · intro h
    rw [← Matrix.mul_one Δ, ← hsum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun r hr => ?_
    exact h l r (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2

/-- **The passage test at a bundle is the agreement of the two actions at every place** (Lemma 15.72(iii)):
for `z` central in `𝒩`, the passage of the regular frame through the bundle `B̲` is natural for `L_z` exactly
when, on the range of the part `Θ_c` at every place `c`, the right action of `z` is its left action. -/
theorem bundle_agree_iff_places (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (Cs : (jointFamily lxfer W).Coords) {k : ℕ}
    (R : Cs.FrameResolution k) (O : SymPlGH.Evaluation.Odd.OuterOpening (shoreFamily M))
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (z : Fin k → ℂ)
    (hz : leftMulR (frobRegAlg R) z = rightMulR (frobRegAlg R) z) :
    MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer W B)) (R.carrierPass (bundleJointCarrier lxfer W B))
        (leftMulR (frobRegAlg R) z) ↔
      ∀ l r, O.sort l = false → O.sort r = true →
        (SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (bundleJointCarrier lxfer W B)) z -
            leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
          (Codes.FrameChain.frameChainOf (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O R).realizeMat
            (numTheta O.res (partBim M xfer roots conj keep positive d B) l r) = 0 := by
  rw [← agree_iff_passNatural R (bundleJointCarrier lxfer W B) z hz, ← sub_eq_zero]
  exact zero_iff_places lxfer W Cs R O B _

end SymPlGH.Paper.Section15Steps
