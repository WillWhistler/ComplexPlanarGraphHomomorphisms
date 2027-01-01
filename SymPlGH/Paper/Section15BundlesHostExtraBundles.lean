module

public import SymPlGH.Paper.Section15BundlesNewCodes
public import SymPlGH.Paper.Section15BundlesHostExtra
public import SymPlGH.Paper.Section15BundlesLegsCons
public import SymPlGH.Paper.Section15StepsBundlesLongerStringsAssembled

/-!
# The bundles pass the carrier of an extra word of the cell by their passages through its string of legs
(Lemmas 15.17, 15.57 and 15.67)

At the new codes of the bundles (`bundleNewCodes`), the carrier of the extra word of a word over the alphabet of the
cell passes a bundle by `R̲_{X,T}` through the string `T` of the legs of the word, on the coordinates of its base word
(`bundleNewCodes_extraPass`): the letters `W`, `Wᵛ` are passed through their legs `V`, `Vᵛ` (`bundlePassW`), and the
passage through a string is made leg by leg (`bundlePass_cons`, `bundlePass_nil`, by (L1)).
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.M.X.palette.rightOrder}
  (xfer : FineToLocal D period Y.M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData Y.M.X S.charts.right S.charts.left)
  {pc : (shoreFamily Y.M).Tup bundleSort → ℂ} (hpc : IsPlace Y.M bundleSort pc)
  (lxfer : LocalToFine D period Y.M.X hl hr) (hper : 2 < period)

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY

/-- The leg of the kept grade of a letter of the cell is the leg of the letter. -/
theorem keptLeg_wireGrade (hper : 2 < period) (b : Bool) : keptLeg (wireGrade period b) = !b := by
  cases b
  · show (!decide ((1 % period) = period - 1)) = true
    rw [Nat.mod_eq_of_lt (by omega)]
    simp
    omega
  · show (!decide (period - 1 = period - 1)) = false
    simp

include hper in
/-- **A bundle passes the carrier of an extra word of the cell by its passage through the string of legs of the word**
(Lemmas 15.17, 15.57 and 15.67), on the coordinates of the base word. -/
theorem bundleNewCodes_extraPass
    {Cd : (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper).family.Coords} {k' : ℕ}
    (R' : Cd.FrameResolution k')
    {pts : ∀ c, SortPoints R'.toSlotFrame ((bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper).letterSort c)}
    {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R'.toSlotFrame
      (R'.carrierLetters (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper).charged)
      (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper).letterSort (pointReaders R'.toSlotFrame pts rdr))
    (E : X.ExtendedReaders) (t : PartCIndex) (U : Detectors.Alpha.AWords (LObjY)) :
    (RNatCell.cellExtraCarrier Y (bundleNewCodes Y.M xfer roots conj keep positive d hpc lxfer hper) R' X E
        ((AlphY).rword U)).pass (Sum.inr t) =
      reindexCarrierPassage (cellBaseStrEquiv Y U).symm
        (bundlePassB Y.M xfer roots conj keep positive d (partCFamily Y.M xfer roots conj keep positive d hpc t).B
          (cellLegs ((AlphY).rword U))) := by
  have hM := shoreFamily_mixedLiteral (M := Y.M)
  have hR := Corner.stringPass_capConcat Y.M (transfer_finitePowerRays Y.M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place Y.M xfer roots conj keep positive
  have hL1 := Corner.bothSides_rule_L1 Y.M xfer roots conj keep positive d hR hC hpc
    (partCFamily Y.M xfer roots conj keep positive d hpc t).B.base
  rw [RNatCell.cellExtraCarrier_pass_listCable,
    listCable_wireKept_of_cons _ (fun T => bundlePassB Y.M xfer roots conj keep positive d
      (partCFamily Y.M xfer roots conj keep positive d hpc t).B T) ?_
      (fun b T => bundlePass_cons hM _ hL1 b T) (bundlePass_nil hM _ hL1),
    reindexCarrierPassage_reindexCarrierPassage]
  · rfl
  · intro b
    rw [FrobNewCodes.wireLetter_pass]
    show reindexCarrierPassage (legEquiv (keptLeg (wireGrade period b)))
        (bundlePassB Y.M xfer roots conj keep positive d (partCFamily Y.M xfer roots conj keep positive d hpc t).B
          [keptLeg (wireGrade period b)]) = _
    rw [keptLeg_wireGrade hper b]

end SymPlGH.Paper.Section15Steps
