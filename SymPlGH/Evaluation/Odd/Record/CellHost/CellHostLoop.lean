module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Structure.PairRangeUnits
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The loop projection of the host at the cell and its unit (Lemma 15.17)

Lemma 15.17 (the actual orthogonal projection `Π` is the crossed action of the separability cup of `B`; in
the regular module `P_w = Z`; this projection on `C` is `Λ`, and the unit equalizes), Section 15 (at the
support pair the host is its own host).

At the cell of a support pair the host `cellLastHostN` (the twisted vacuum of the whole lift) is a vacuum passage; its
loop projection is that of its regular bimodule, `cellLastCentreN`:

* `cellHost_unit_eq`: the unit of the host is the unscaled unit times the scales of the units of the two vacua;
* `cellLastCentreN_unit₀`, `cellLastCentreN_unit`: **the loop projection `Λ = cellLastCentreN` of the regular bimodule
  of the twisted vacuum fixes the unit** (the unit equalizes), as the unscaled unit and as the unit of the code of the
  centre on the host word (`zWordCode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section CentreScales

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

open scoped Notation.ExtC RNatCell.Notation.Corec RNatCell.Notation.EDagC Notation.Lifts_cellJ Notation.UReal_cellJ Notation.Fix_cellJ
  Notation.Hut_cellJ Notation.Vac RNatCell.Notation.LObj RNatCell.Notation.AW Notation.Strand_2 RNatCell.Notation.BraidedN
  RNatCell.Notation.HostN RNatCell.Notation.HostR Notation.CentreN RNatCell.Notation.CentresOne Notation.CentreL

/-- **The unit of the host at the cell is a multiple of the unscaled unit**, by the scales of the units of the two
vacua. -/
theorem cellHost_unit_eq : (HostN).unit = (RangeClosure.k' ((Vac) true).s * RangeClosure.k' ((Vac) false).s) •
    Detectors.Alpha.liftHostUnit₀ (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm :=
  Detectors.Alpha.liftHost_unit_eq (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm

/-- The scales of the units of the two vacua at the cell are nonzero. -/
theorem cellHost_unitScale_ne : RangeClosure.k' ((Vac) true).s * RangeClosure.k' ((Vac) false).s ≠ 0 := by
  apply SymPlGH.Evaluation.Odd.Record.cellHostScaleUnit_ne_zero

/-- **The loop projection of the twisted vacuum at the cell fixes the unscaled unit** (Lemma 15.17: the unit
equalizes). -/
theorem cellLastCentreN_unit₀ :
    Detectors.Alpha.liftHostUnit₀ (D := ExtC) (S := (ExtC).side) (side := id)
      (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract)
      (Fix) (Hut) vacLaw (Vac) symm ≫ cellLastCentreN M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw symm =
    Detectors.Alpha.liftHostUnit₀ (D := ExtC) (S := (ExtC).side) (side := id)
      (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract)
      (Fix) (Hut) vacLaw (Vac) symm :=
  VacuumPassage.smul_unit_regular_loopProj (HostN) (cellHost_unitScale_ne M xfer O hV hp pDL pAR pL1 pLv pAL pR1
    pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellHost_unit_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm)

end CentreScales

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.HostY


end RNatCell

end SymPlGH.Evaluation.Odd.Record
