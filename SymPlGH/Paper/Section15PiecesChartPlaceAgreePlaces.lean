module

public import SymPlGH.Paper.Section15PiecesChartSummandAtPlace
public import SymPlGH.Paper.Section15PiecesChartPlaceAgree

/-!
# The two places of a cut piece are one place, read with the lifts at the places (Lemma 15.72, Step 8)

Under `e` the summands numbered `i` and `j` lie in the lifts at places `c` and `c′` (`CutSummandAtPlace`). The cut
pair `Q` of the two summands is then fixed by `(Θ′_c ⊗ 1) Θ′_{c′}^{after}`, the product over `𝒩` of the two parts.
When the places differ the bundled product vanishes on that product (the products of two lifts at different places
are orthogonal to the part where the labels are equal, (11c)), so the domain projection of the chart is zero, and no
cut piece is active on the pair.

* `zeroAlgPairCut_thetaPair`: `Q = ((Θ′_c ⊗ 1) Θ′_{c′}^{after}) Q`;
* `chartDomainProj_eq_zero_of_places_ne`: at two different places the domain projection of the chart is zero;
* `cutSummand_places_eq_of_active`: **the two places are one place** for an active pair;
* `zeroAlgFirstCut_ne_zero_of_active`: a summand of an active pair is not zero under `e`;
* `cutSummand_common_place_of_active`: **every active pair lies at one common place** (`hpt′`).

Paper: Lemma 15.72 (Step 8: the two places are one place; the product over `𝒩` of the two numbered summands, cut by
`e`, lies wholly in the part where the labels are equal); Lemma 15.67; (11c); (15.bundlesum).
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

open Matrix
open scoped Kronecker

section Bundle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "HA" => (zeroAlgCode M xfer roots conj keep positive d hpc).H

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WU" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ΘA" => zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R

/-- **The product over `𝒩` of the parts at the places `c = (l, r)` and `c′ = (l′, r′)`** on `𝒩 ⊗ 𝔄̲ ⊗ 𝔄̲`:
`Θ′_c` on the first factor, `Θ′_{c′}` on the second, carried past the first by the passage of `𝒩` through `𝔄̲`. -/
def zeroAlgThetaPair (O : OuterOpening (shoreFamily M)) (l r l' r' : Fin (O.n + 2)) :
    Matrix ((Fin k × HA) × HA) ((Fin k × HA) × HA) ℂ :=
  (ΘA O l r ⊗ₖ (1 : Matrix HA HA ℂ)) * afterBundle R (BA) (ΘA O l' r')

/-- **The bundled product vanishes on the product of two lifts at different places** (the print, Step 8, with (11c):
the product over `𝒩` of two lifts at different places is orthogonal to the part where the labels are equal): the
balance `U^*` of `𝔄̲ ⊗_𝒪 𝔄̲` kills `(Θ′_c ⊗ 1) Θ′_{c′}^{after}` for `c ≠ c′`. -/
def ThetaPairBalanceVanishes (O : OuterOpening (shoreFamily M)) : Prop :=
  ∀ l r l' r', O.sort l = false → O.sort r = true → O.sort l' = false → O.sort r' = true → (l, r) ≠ (l', r') →
    (WU)ᴴ * (zeroAlgThetaPair M xfer roots conj keep positive d lxfer hpc R O l r l' r').submatrix
      (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) = 0

set_option maxHeartbeats 1600000 in
/-- **The cut pair is fixed by the product of the parts at the places of its summands**. -/
theorem zeroAlgPairCut_thetaPair (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ) {l r l' r' : Fin (O.n + 2)}
    (hi : CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e i l r)
    (hj : CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e j l' r') :
    HMul.hMul (zeroAlgThetaPair M xfer roots conj keep positive d lxfer hpc R O l r l' r')
        (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j) =
      zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j := by
  have hQ1 : HMul.hMul (ΘA O l r ⊗ₖ (1 : Matrix HA HA ℂ))
      (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j) =
        zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j := by
    have hdef : zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j =
        (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ (1 : Matrix HA HA ℂ)) *
          afterBundle R (BA) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j) := rfl
    rw [hdef, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    unfold CutSummandAtPlace at hi
    rw [hi]
  have hQ2 : HMul.hMul (afterBundle R (BA) (ΘA O l' r'))
      (zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j) =
        zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j := by
    rw [zeroAlgPairCut_eq_after M xfer roots conj keep positive d lxfer hpc R hc he i j, ← Matrix.mul_assoc,
      ← afterBundle_mul]
    unfold CutSummandAtPlace at hj
    rw [hj]
  unfold zeroAlgThetaPair
  rw [Matrix.mul_assoc, hQ2, hQ1]

set_option maxHeartbeats 1600000 in
/-- **At two different places the domain projection of the chart is zero.** -/
theorem chartDomainProj_eq_zero_of_places_ne (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (hπ : ThetaPairBalanceVanishes M xfer roots conj keep positive d lxfer hpc R O)
    (i j : Cs.X centreSortJ) {l r l' r' : Fin (O.n + 2)} (hl : O.sort l = false) (hr : O.sort r = true)
    (hl' : O.sort l' = false) (hr' : O.sort r' = true)
    (hi : CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e i l r)
    (hj : CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e j l' r') (hne : (l, r) ≠ (l', r')) :
    chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j = 0 := by
  have hT := zeroAlgPairCut_thetaPair M xfer roots conj keep positive d lxfer hpc R O hc he i j hi hj
  unfold chartDomainProj
  rw [← hT, ← Matrix.submatrix_mul_equiv _ _ _ (zeroAlgPairSplit M xfer roots conj keep positive d hpc),
    ← Matrix.mul_assoc, hπ l r l' r' hl hr hl' hr' hne, Matrix.zero_mul, Matrix.zero_mul]

set_option maxHeartbeats 1600000 in
/-- **The two places are one place** (Lemma 15.72, Step 8): if, under `e`, the summands numbered `i` and `j` lie in
the lifts at the places `(l, r)` and `(l′, r′)`, and the chart of an operator `G` cut by `e` is not zero on the part
of `e (𝒩 ⊗ 𝖠₀^♮)` at the two summands, then the places agree. -/
theorem cutSummand_places_eq_of_active (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (hπ : ThetaPairBalanceVanishes M xfer roots conj keep positive d lxfer hpc R O)
    (i j : Cs.X centreSortJ) {l r l' r' : Fin (O.n + 2)} (hl : O.sort l = false) (hr : O.sort r = true)
    (hl' : O.sort l' = false) (hr' : O.sort r' = true)
    (hi : CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e i l r)
    (hj : CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e j l' r')
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ}
    (hact : ∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a ≠ 0) :
    (l, r) = (l', r') := by
  by_contra hne
  obtain ⟨a, ha, hne0⟩ := hact
  have hz := chartDomainProj_eq_zero_of_places_ne M xfer roots conj keep positive d lxfer hpc R O hc he hπ i j hl hr
    hl' hr' hi hj hne
  unfold chartDomain at ha
  rw [hz] at ha
  obtain ⟨v, rfl⟩ := ha
  apply hne0
  change pieceChartN M xfer roots conj keep positive d lxfer hpc R e G ((0 : Matrix _ _ ℂ) *ᵥ v) = 0
  rw [Matrix.zero_mulVec, map_zero]

set_option maxHeartbeats 1600000 in
/-- **A summand of an active pair is not zero under `e`**: if `(L_e ⊗ 1) 𝔭_i` or `(L_e ⊗ 1) 𝔭_j` vanishes, so does
the cut pair, hence the domain of the chart. -/
theorem zeroAlgFirstCut_ne_zero_of_active {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (i j : Cs.X centreSortJ)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ}
    (hact : ∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a ≠ 0) :
    zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ≠ 0 ∧
      zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e j ≠ 0 := by
  have key : zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j ≠ 0 := by
    intro hQ
    obtain ⟨a, ha, hne0⟩ := hact
    unfold chartDomain chartDomainProj at ha
    rw [hQ] at ha
    obtain ⟨v, rfl⟩ := ha
    apply hne0
    change pieceChartN M xfer roots conj keep positive d lxfer hpc R e G
      ((((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)ᴴ *
        (0 : Matrix ((Fin k × HA) × HA) ((Fin k × HA) × HA) ℂ).submatrix
          (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)) *ᵥ v) = 0
    have h00 : (0 : Matrix ((Fin k × HA) × HA) ((Fin k × HA) × HA) ℂ).submatrix
        (zeroAlgPairSplit M xfer roots conj keep positive d hpc) (zeroAlgPairSplit M xfer roots conj keep positive d hpc) = 0 := by
      ext a b; rfl
    rw [h00, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec, map_zero]
  refine ⟨fun h0 => key ?_, fun h0 => key ?_⟩
  · change (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ (1 : Matrix HA HA ℂ)) *
      afterBundle R (BA) (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j) = 0
    rw [h0, Matrix.zero_kronecker, Matrix.zero_mul]
  · rw [zeroAlgPairCut_eq_after M xfer roots conj keep positive d lxfer hpc R hc he i j, h0]
    have : afterBundle R (BA) (0 : Matrix (Fin k × HA) (Fin k × HA) ℂ) = 0 := by
      unfold afterBundle
      rw [Matrix.kronecker_zero]
      have h00 : (0 : Matrix ((BA).L × Fin k × HA) ((BA).L × Fin k × HA) ℂ).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _) = (0 : Matrix (((BA).L × Fin k) × HA) (((BA).L × Fin k) × HA) ℂ) := by
        ext a b; rfl
      rw [h00, Matrix.mul_zero, Matrix.zero_mul]
    rw [this, Matrix.zero_mul]

set_option maxHeartbeats 1600000 in
/-- **Every active pair lies at one common place** (Lemma 15.72, Step 8; `hpt′`): read at `e` in a special fibre
algebra `F` whose graded-simple summands all have the dimension `d`, with the parts `Θ′_c` compressing to even
bimodule maps of `F` (the lifts are ideals) and every nonzero numbered summand cut by `e` compressing to the
multiplication by an even central element of trace `d`; and with the bundled product vanishing on the product of two
lifts at different places. Then for every pair `i, j` on which the chart of `G` cut by `e` is not zero, both summands
lie in the lift at one place `(l, r)`. -/
theorem cutSummand_common_place_of_active (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (hπ : ThetaPairBalanceVanishes M xfer roots conj keep positive d lxfer hpc R O)
    {A : SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra} (hsp : A.m * A.mᴴ = 1) {dim : ℕ} (hd0 : 0 < dim)
    (hd : ∀ (Z : A.EvenBlocks) l, Z.k l = dim) (W : Matrix (Fin k × HA) (Fin A.N) ℂ) (hW : Wᴴ * W = 1)
    (hWe : W * Wᴴ = zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e)
    (hθ : ∀ l r, O.sort l = false → O.sort r = true →
      (∀ x y, (Wᴴ * ΘA O l r * W) *ᵥ A.mul x y = A.mul ((Wᴴ * ΘA O l r * W) *ᵥ x) y) ∧
      (∀ x y, (Wᴴ * ΘA O l r * W) *ᵥ A.mul x y = A.mul x ((Wᴴ * ΘA O l r * W) *ᵥ y)) ∧
      A.γ * (Wᴴ * ΘA O l r * W) = (Wᴴ * ΘA O l r * W) * A.γ)
    (hsum : ∀ i : Cs.X centreSortJ, zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ≠ 0 →
      ∃ p : Fin A.N → ℂ, Wᴴ * zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i * W = A.leftMat p ∧
        A.EvenCentral p ∧ A.τ p = dim)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} :
    ∀ i j : Cs.X centreSortJ, (∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a ≠ 0) →
    ∃ l r, O.sort l = false ∧ O.sort r = true ∧
      CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e i l r ∧
        CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e j l r := by
  intro i j hact
  obtain ⟨h0i, h0j⟩ := zeroAlgFirstCut_ne_zero_of_active M xfer roots conj keep positive d lxfer hpc R hc he i j hact
  obtain ⟨p, hpW, hp, hτ⟩ := hsum i h0i
  obtain ⟨p', hpW', hp', hτ'⟩ := hsum j h0j
  obtain ⟨l, r, hl, hr, hi⟩ := exists_cutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O hc hsp hd0 hd
    W hW hWe hθ i hpW hp hτ h0i
  obtain ⟨l', r', hl', hr', hj⟩ := exists_cutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O hc hsp hd0
    hd W hW hWe hθ j hpW' hp' hτ' h0j
  have heq := cutSummand_places_eq_of_active M xfer roots conj keep positive d lxfer hpc R O hc he hπ i j hl hr hl' hr'
    hi hj hact
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ heq
  exact ⟨l, r, hl, hr, hi, hj⟩

end Bundle

end SymPlGH.Paper.Section15Steps
