module

public import SymPlGH.Paper.Section15PiecesChartSummandAtPoint
public import SymPlGH.Paper.Section15Lemma1572WholeListPrinted
public import SymPlGH.Paper.Section15StepsBundlesPairEqual
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15StepsBundlesEqualRealisable
public import SymPlGH.Paper.Section15StepsBundlesPlacePartFront
public import SymPlGH.Paper.Section15BundlesRealizedPlaces

/-!
# A numbered summand at `e` in the lift at one place (Lemma 15.72, Step 8)

With the numbering adjoined, the bundle of the grade-zero algebra is the orthogonal sum, over the places `c` of the
coarse numbering, of the lifts `Θ′_c (𝒩 ⊗ 𝔄̲)` (15.bundlesum; Lemma 15.67). A numbered summand, cut by `e`, lies in the
lift at the place `c` when `Θ′_c` fixes it.

* `zeroAlgTheta`: the part `Θ′_c` of `𝒩 ⊗ 𝔄̲` at the place `c = (l, r)`, realised in `𝒩`;
* `CutSummandAtPlace`: **the summand numbered `i`, cut by `e`, lies in the lift at the place `c`**.

Paper: Lemma 15.72 (Step 8: under `e` each numbered summand lies in the lift at one place); Lemma 15.67;
(15.bundlesum).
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

include lxfer in
/-- **The equal labels act alike on the lift at the first numbers** (Lemma 15.45 (10a), Lemma 15.58): `Δ` is a
realisable central projection of `𝒪 ⊗ 𝒪′`, so its two actions on `X^♮₁` agree. Read through the longer lift, a label
of `𝒪′` that passes a vector of the bundle enters with the left label of the vector and leaves with its right label. -/
theorem bundleFirst_equalLabels_alike
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    B.first.Λ.bim.l (Corner.pairEqualLabels M) = B.first.Λ.bim.r (Corner.pairEqualLabels M) :=
  (Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d (pairPlace₁ M hpc) B.first).1 _
    (realisableCentralProjection_equalLabels M xfer roots conj keep positive)

/-- **The lift at a place reads the right label through the passage, at the coarse numbering** (the right-module half
of (15.bundleplace); the print, Step 8: a coarse label that passes a vector of the bundle enters with its left label
and leaves with its right label): on the part `Θ_c` of `𝒩_O ⊗ B̲` at the place `c = (l, r)`, the right action of the
place projection `R_{γ_l(e_a) γ_r(e_b)}` of the coarse numbering, carried through the passage of the numbering
through `B̲`, is the right action of the point `(a, b)` of `𝒪` on `B̲`. -/
def CoarseThetaReadsRight (O : OuterOpening (shoreFamily M))
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) : Prop :=
  ∀ (l r : Fin (O.n + 2)) (a : (shoreFamily M).X false) (b : (shoreFamily M).X true),
    O.sort l = false → O.sort r = true →
    HMul.hMul (numTheta O.res (partBim M xfer roots conj keep positive d B) l r)
        (((shoreFamily M).compPass (bundleCodeCarrier M xfer roots conj keep positive d B) O.sort O.res.ι)ᴴ *
          ((1 : Matrix B.L B.L ℂ) ⊗ₖ (O.res.slotRight ⟨true, b⟩ r * O.res.slotRight ⟨false, a⟩ l)) *
          (shoreFamily M).compPass (bundleCodeCarrier M xfer roots conj keep positive d B) O.sort O.res.ι) =
      HMul.hMul (numTheta O.res (partBim M xfer roots conj keep positive d B) l r)
        ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
          (show Matrix B.L B.L ℂ from B.base.Λ.bim.r (bundlePoint (F := shoreFamily M) a b)))

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The part `Θ′_c` of `𝒩 ⊗ 𝔄̲` at the place `c = (l, r)` of the coarse numbering** (Lemma 15.67): the projection
`Θ_c` of the bundle of the grade-zero algebra, realised in the algebra `𝒩` of numberings of the family. -/
def zeroAlgTheta (O : OuterOpening (shoreFamily M)) (l r : Fin (O.n + 2)) :
    Matrix (Fin k × HA) (Fin k × HA) ℂ :=
  (Codes.FrameChain.frameChainOf (shoreFamily M) (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc))
    (bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)) Cs O R).realizeMat
    (numTheta O.res (partBim M xfer roots conj keep positive d (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
      l r)

/-- **The summand numbered `i`, cut by `e`, lies in the lift at the place `c = (l, r)`**: `Θ′_c` fixes
`(L_e ⊗ 1) 𝔭_i` (the print, Step 8: a graded-simple summand lies in one of the lifts, which are ideals). -/
def CutSummandAtPlace (O : OuterOpening (shoreFamily M)) (e : Fin k → ℂ) (i : Cs.X centreSortJ)
    (l r : Fin (O.n + 2)) : Prop :=
  HMul.hMul (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r)
      (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i) =
    zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i

end Bundle

end SymPlGH.Paper.Section15Steps
