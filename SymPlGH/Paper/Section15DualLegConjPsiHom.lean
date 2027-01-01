module

public import SymPlGH.Paper.Section15DualLegBundleFree
public import SymPlGH.Paper.Section15SecondWireConjString

/-!
# Lemma 15.68 for `J′`: the lift past `V`, cut at the place by the map of rule (L3), is natural

For every bundle, the insertion `placeCutV = W (p_c ⊗ ·) = l(p_c) w` of the object into its lift at the place, for the
map `W` of rule (L3) (`bundlePlaceW`), is natural for the coarse codes (`bundlePlaceW_code`), and so is the lift carried
past `V` and cut at the place, read on the realisation and in the string of the object (`bundlePsiZ_hom`); in
particular `Ψ′` of the bundle of the pairs of `J′` (`secondPsiZ_hom`).

Paper: Lemma 15.68; Lemma 15.43, (L3); Lemma 15.57; Lemma 15.17(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Bundle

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]

/-- **The insertion of the object of a bundle into its lift at the place is natural for the coarse codes**:
`placeCutV = W (p_c ⊗ ·)` for the map `W` of rule (L3). -/
theorem bundlePlaceW_code (c : Bool) :
    CommutesPass (objCodePass M xfer roots conj keep positive d B c)
      ((bundleCodeCarrier M xfer roots conj keep positive d B).pass c)
      (placeCutV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B)) := by
  unfold placeCutV bundlePlaceW
  rw [placeIso_place]
  have hl : CommutesPass ((bundleCodeCarrier M xfer roots conj keep positive d B).pass c)
      ((bundleCodeCarrier M xfer roots conj keep positive d B).pass c) (B.base.Λ.bim.l pc) :=
    (commutesPass_iff_block _ _ _).2 (bundleLeft_hom M xfer roots conj keep positive d B (hpc := hpc) c)
  have hw := cornerW_code M xfer roots conj keep positive d B (secondWireCapConst M hpc) (hpc := hpc) c _
    (cutCompAt_code M xfer roots conj keep positive d B c [false])
  exact (hw.passComp hl).passComp hl

/-- **The lift of a bundle carried past `V` and cut at the place by the map of rule (L3), read on the realisation and
in the string of the object, is a map of carriers** for the coarse codes. -/
theorem bundlePsiZ_hom :
    CodeFamily.Carrier.Hom ((legStrCar M (realPow (wordLen B.X.word))).tensor (legStrCar M [true]))
      ((legStrCar M [true]).tensor (wordCarrier M d B.X.word))
      (HMul.hMul (α := Matrix (Gm × stringWire d B.X.word) (Gm × B.X.Xo) ℂ)
        (β := Matrix (Gm × B.X.Xo) ((G × strType q (realPow (wordLen B.X.word))) × Gm) ℂ)
        (γ := Matrix (Gm × stringWire d B.X.word) ((G × strType q (realPow (wordLen B.X.word))) × Gm) ℂ)
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ B.X.incl)
        (HMul.hMul (α := Matrix (Gm × B.X.Xo) (B.base.Λ.L × Gm) ℂ)
          (β := Matrix (B.base.Λ.L × Gm) ((G × strType q (realPow (wordLen B.X.word))) × Gm) ℂ)
          (γ := Matrix (Gm × B.X.Xo) ((G × strType q (realPow (wordLen B.X.word))) × Gm) ℂ)
          (psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B))
          ((bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)))) :=
  psiZ_hom_of M xfer roots conj keep positive d B _ _ _ (bundlePlaceW_code M xfer roots conj keep positive d B)
    (bundleIncl_code M xfer roots conj keep positive d B)

end Bundle

section SecondWire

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BJ" => pairLoopsBundle M xfer roots conj keep positive d hpc false

set_option quotPrecheck false in
set_option hygiene false in
local notation "TJ" => pairRealStr M xfer roots conj keep positive d hpc false

/-- **`Ψ′` of the bundle of `J′` is a map of carriers** `(𝒪 ⊗ T_{J′}) ⊗ (𝒪 ⊗ V) → (𝒪 ⊗ V) ⊗ W′` for the coarse codes. -/
theorem secondPsiZ_hom :
    CodeFamily.Carrier.Hom ((legStrCar M TJ).tensor (legStrCar M [true]))
      ((legStrCar M [true]).tensor (wordCarrier M d (pairWord false)))
      (secondPsiZ M xfer roots conj keep positive d hpc) :=
  psiZ_hom_of M xfer roots conj keep positive d (BJ) _ _ _
    (placeCutV_secondWire_code M xfer roots conj keep positive d hpc)
    (bundleIncl_code M xfer roots conj keep positive d (BJ))

end SecondWire

end SymPlGH.Paper.Section15Steps
