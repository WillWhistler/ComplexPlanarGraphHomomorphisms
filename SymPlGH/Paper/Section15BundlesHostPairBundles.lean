module

public import SymPlGH.Paper.Section15BundlesHostPair
public import SymPlGH.Paper.Section15BundlesPairLegsAnchored
public import SymPlGH.Paper.Section15BundlesPairLegsSuccessive

/-!
# The bundles pass the place and the legs naturally for the host maps of the cell (Lemmas 15.17 and 15.57)

For an actual map `g` over the alphabet of the cell whose map of strings `f_g` (`cellHost_stringMap`) is anchored
(`AnchoredStringMap`: an idempotent, or anchored by a vector which the lift of the bundle at the first numbers passes
unchanged with `1 ⊗ f_g` applied), the successive passage of a bundle through the place `𝒪` and the legs of the base
words commutes with `f_g` (`bundleHost_successiveNatural`): `f_g` is a map of the carriers of the coarse codes
(`cellHost_stringMap_hom`), so the lift at the first numbers carries `1 ⊗ f_g`
(`bundlePairLegs_natural_of_anchored`), and the passage is the successive one (`bundlePairLegsPass_successive`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.M.X.palette.rightOrder}
  {xfer : FineToLocal D period Y.M.X hl hr}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {positive : 0 < q} {d : FineCodeData Y.M.X S.charts.right S.charts.left}
  {pc : (shoreFamily Y.M).Tup bundleSort → ℂ} {hpc : IsPlace Y.M bundleSort pc}
  (lxfer : LocalToFine D period Y.M.X hl hr)
  (B : BundleData (M := Y.M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.EActY

include lxfer in
/-- **A bundle passes the place and the legs naturally for an anchored host map** (Lemmas 15.17 and 15.57). -/
theorem bundleHost_successiveNatural {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual)
    {o : Option (Matrix ((shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword U)))
      ((shoreFamily Y.M).Tup bundleSort) ℂ)}
    (hf : AnchoredStringMap Y.M (cellLegs ((AlphY).rword U)) (cellLegs ((AlphY).rword W)) (cellHost_stringMap Y g) o)
    (hp : ∀ g₀, o = some g₀ → ∃ gh : Matrix ((shoreFamily Y.M).Tup bundleSort4 × strType q (cellLegs ((AlphY).rword U)))
        ((shoreFamily Y.M).Tup bundleSort4) ℂ,
      (∀ η, gh * listLeft (shoreFamily Y.M) bundleSort4 η = adjLeft (shoreFamily Y.M) bundleSort4 η * gh) ∧
      (∀ η, gh * listRight (shoreFamily Y.M) bundleSort4 η =
        adjRight (shoreFamily Y.M) bundleSort4 ((shoreKindCharts Y.M).strCarrier (cellLegs ((AlphY).rword U))) η * gh) ∧
      pairHat bundleSort (cellHost_stringMap Y g) * gh ≠ 0 ∧
      LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d B) (cellLegs ((AlphY).rword U)) gh ∧
      LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d B) (cellLegs ((AlphY).rword W))
        (pairHat bundleSort (cellHost_stringMap Y g) * gh)) :
    successiveCarrierPassage
        ((shoreFamily Y.M).framePassage (bundleCodeCarrier Y.M xfer roots conj keep positive d B) bundleSort)ᴴ
        (bundlePassB Y.M xfer roots conj keep positive d B (cellLegs ((AlphY).rword W))) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ cellHost_stringMap Y g) =
      (cellHost_stringMap Y g ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        successiveCarrierPassage
          ((shoreFamily Y.M).framePassage (bundleCodeCarrier Y.M xfer roots conj keep positive d B) bundleSort)ᴴ
          (bundlePassB Y.M xfer roots conj keep positive d B (cellLegs ((AlphY).rword U))) := by
  rw [← bundlePairLegsPass_successive, ← bundlePairLegsPass_successive]
  exact bundlePairLegs_natural_of_anchored lxfer B hf (cellHost_stringMap_hom Y hg) hp

end SymPlGH.Paper.Section15Steps
