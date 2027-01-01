module

public import SymPlGH.Paper.Section15StepsBundlesCoarseWirePass
public import SymPlGH.Paper.Section15StepsBundlesCoarseActions
public import SymPlGH.Paper.Section15StepsBundlesWire
public import SymPlGH.Paper.Section15StepsBundlesTauReal
public import SymPlGH.Paper.Section15StepsBundlesLongerListsLemma

/-!
# Section 15.11, Lemma 15.57 ((11b) The bundle): the bundle is a wire, it passes the strings of legs, and the coarse
# label wires pass it

For an object `X` of grade zero, its bundle `X̲` is its lift over `𝒪 = 𝒞_L ⊗ 𝒞_R` at the place of `𝒪`, on the range of
an isometry `i` onto the projection of the lift (`bundleLift`). At the passages of Lemma 15.39:

* it is a wire passing every string of legs by a realisable unitary `R̲_{X,T}`, made letter by letter and commuting with
  the lifts `f̲` of the maps of `𝔉₀` (`Corner.bundle_strings_statement`);
* the coarse label wires pass it: the code `b` passes `X̲` by the passage `τ` of one further number of the kind `b`
  through the lift (`bundleTau`), a realisable unitary satisfying the conditions (13.passage); these passages are the
  passages of a carrier of the coarse codes (`bundleCarrierOf`: unitary magic passages with the braid relations);
* the left actions of the two coarse label wires on `X̲` are natural for these passages (the hypotheses of Lemma 15.59).

* `bundleLift`, `bundleReal`, `bundleTau`;
* `bundle_wire_coarse`: **Lemma 15.57**, the bundle as a wire, its passages through the strings of legs, and the
  passages of the coarse label wires through it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The bundle** of an object of grade zero: its lift over `𝒪` at the place, on the range of an isometry `i` onto
the projection of the lift, with its passages through the strings of legs. -/
abbrev bundleLift (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])) :
    Lifted X :=
  longerBaseLift M xfer roots conj keep positive d (N := 0) bundleSort hpc X i hi hii

/-- **The realisation of the bundle**, read out of the string of the object by the readouts at the place. -/
abbrev bundleReal (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])) :
    Matrix ((shoreFamily M).Tup bundleSort × strType q (realPow (wordLen X.word))) L ℂ :=
  realOf (placeReadout M d bundleSort pc (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc))
    (bundleLift M xfer roots conj keep positive d hpc X i hi hii)

/-- **The passage of the code `b` through the bundle**: the passage `τ` of one further number of the kind `b` through
the lift. -/
abbrev bundleTau (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true]))) L ℂ) (b : Bool) :
    Matrix (L × (shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b] × L) ℂ :=
  longTau M (n := 0) bundleSort ![b] (longerPassN M xfer roots conj keep positive d (n := 0) bundleSort ![b] hpc X) i

set_option maxHeartbeats 1000000 in
/-- **Lemma 15.57 ((11b) The bundle), the bundle as a wire, its passages through the strings of legs and the passages
of the coarse label wires through it.** For an object `X` of grade zero and every isometry `i` onto the projection of
its lift over `𝒪` at the place:
(i) the bundle `X̲` is a wire passing every string of legs by a realisable unitary `R̲_{X,T}`, made letter by letter and
commuting with the lifts of the maps of `𝔉₀` (`Corner.bundle_strings_statement`);
(ii) for each kind `b`, the code `b` passes `X̲` by `τ_b`, a unitary that satisfies the conditions (13.passage) for the
product of the further list, is realisable read through the realisation `ρ_X` of the bundle, and is the passage of the
code `b` in the carrier `bundleCarrierOf` (unitary magic passages with the braid relations);
(iii) the left actions of the coarse classes of rows and of columns on `X̲` are natural for these passages. -/
theorem bundle_wire_coarse (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])) :
    Corner.bundle_strings_statement M xfer roots conj keep positive d hpc
        (bundleLift M xfer roots conj keep positive d hpc X i hi hii) ∧
      (∀ b : Bool,
        (bundleTau M xfer roots conj keep positive d hpc X i b * (bundleTau M xfer roots conj keep positive d hpc X i b)ᴴ = 1 ∧
          (bundleTau M xfer roots conj keep positive d hpc X i b)ᴴ * bundleTau M xfer roots conj keep positive d hpc X i b = 1) ∧
        (MatrixPassNatural unitCarrierPassage (bundleTau M xfer roots conj keep positive d hpc X i b)
            (furtherUnitCol ((shoreFamily M).Tup ![b])) ∧
          MatrixPassNatural (successiveCablePassage (bundleTau M xfer roots conj keep positive d hpc X i b)
              (bundleTau M xfer roots conj keep positive d hpc X i b))
            (bundleTau M xfer roots conj keep positive d hpc X i b) ((shoreFamily M).frameMul ![b])) ∧
        (((shoreKindCharts M).listChart ![b]).tensor (((shoreKindCharts M).listChart bundleSort).tensor
            ((shoreKindCharts M).legString (realPow (wordLen X.word))))).Realisable
          ((((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow (wordLen X.word)))).tensor
            ((shoreKindCharts M).listChart ![b]))
          (((bundleReal M xfer roots conj keep positive d hpc X i hi hii) ⊗ₖ
              (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
            bundleTau M xfer roots conj keep positive d hpc X i b *
            ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ
              (bundleReal M xfer roots conj keep positive d hpc X i hi hii)ᴴ)) ∧
        bundleTau M xfer roots conj keep positive d hpc X i b =
          ((bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc X
              ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) i hi hii).pass b).submatrix
            (Prod.map id (oneTupEquiv b)) (Prod.map (oneTupEquiv b) id)) ∧
      Carrier.Hom (((shoreFamily M).lineCarrier false).tensor
          (bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc X
            ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) i hi hii))
        (bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc X
          ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) i hi hii)
        (labelAct (coarseActL (bundleLift M xfer roots conj keep positive d hpc X i hi hii).Λ.bim)) ∧
      Carrier.Hom (((shoreFamily M).lineCarrier true).tensor
          (bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc X
            ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) i hi hii))
        (bundleCarrierOf M xfer roots conj keep positive d (n := 0) bundleSort hpc X
          ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) i hi hii)
        (labelAct (coarseActR (bundleLift M xfer roots conj keep positive d hpc X i hi hii).Λ.bim)) := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have hk : ∀ b : Bool, (GradeZeroRange.longer M d ![b] X (fun T => Corner.bothSidesFP (N := 1 + (0 + 1)) M xfer roots
      conj keep positive d (CodeFamily.appendSort ![b] bundleSort) (isPlace_appended M bundleSort ![b] hpc)
        (padded T))).KeepsAll :=
    fun b => GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d (n := 0) bundleSort ![b] hpc X
  refine ⟨Corner.bundle_strings M xfer roots conj keep positive d hR hC hpc _, fun b => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact longer_tau_unitary M xfer roots conj keep positive d (n := 0) bundleSort ![b] _ hpc X (hk b) i hi hii
  · exact longer_tau_passage M xfer roots conj keep positive d (n := 0) bundleSort ![b] _ hpc X (hk b) i hi hii
  · exact longTau_realisable_place M xfer roots conj keep positive d (n := 0) (Pt := 0) bundleSort ![b] hpc X
      (longerHostHyps M xfer roots conj keep positive d (N := 0) bundleSort hpc X)
      (bundleLift M xfer roots conj keep positive d hpc X i hi hii) i hi hii rfl
  · exact bundleCarrierOf_pass M xfer roots conj keep positive d (n := 0) bundleSort hpc X _ i hi hii b
  · exact bundle_coarseActL_hom (M := M) (d := d) X.iso hi hii _ _
  · exact bundle_coarseActR_hom (M := M) (d := d) X.iso hi hii _ _

end SymPlGH.Paper.Section15Steps
