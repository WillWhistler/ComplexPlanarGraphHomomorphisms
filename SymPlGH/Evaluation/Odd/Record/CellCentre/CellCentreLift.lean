module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPassage
public import SymPlGH.Evaluation.Odd.Structure.CentreCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The code of the centre of the uncut host of the cell and its natural inclusion (Lemma 15.17)

Lemma 15.17 (the code `Z` of the centre of the vacuum, with the product multiplied by
`d_B^(1/2)` and the unit divided by `d_B^(1/2)`; the neutral generators include the
anchored ranges on them kept by their own chains, and the bundle of a lifted code is an even braided-commutative
special dagger Frobenius algebra), Section 15 (the structural maps lift naturally for the passages through `W` and
`Wᵛ` and for the other neutral lifts), Lemma 15.17 (the reading of the diagonal: the inclusion from the
whole centre code into the vacuum is natural by the checking rule).

At the cell of the last pair of slots, the code of the centre is the anchored range on the uncut host of the cell
(`cellLastHostN`) cut by its centre projection `Z = cellLastCentreN`, a range vacuum of block dimension one
(`cellCentreLift`, from `VacuumPassage.centreCode` with the one block dimension and the column of the components of the
identity, `LiftCentres.column_one` and `LiftCentres.centre_adjoint_one`). Its passages are forced:

* the inclusion of the centre is natural for the passage of the host through every word (`cellCentre_natural`, from the
  passage laws `cellHost_passageLaws` and `RangeCentre.PassageLaws.centre`);
* the restriction `(Z ⊗ 1) P_T` of the passage of the host through a word `T` satisfies the passage laws of the code
  (`cellCentreLift_passageLaws`), in particular through the wire letters `W` and `Wᵛ`;
* on the passed side, `Z` is natural for the passages of the two strands and of the host through every word
  (`cellCentre_natural_strand`, `cellCentre_natural_host`): the strands pass the product, the unit and the self-passage
  of the host (`BraidedStrands.strand_natural_hostMul`, `strand_natural_hostUnit`, `strand_natural_cablePass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The passed side at a twisted host -/

namespace SymPlGH.Evaluation.Odd.Chains.BraidedStrands

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {A : Bool → FrobeniusAlgebra d}
  {τ : (A false).obj ⊗ (A true).obj ⟶ (A true).obj ⊗ (A false).obj} (B : BraidedStrands A τ)

/-- **Each strand passes the centre projection of the twisted host** (Section 15, naturality for the other neutral
lifts): the strand passes the product, the unit and the self-passage of the host
(`strand_natural_hostMul`, `strand_natural_hostUnit`, `strand_natural_cablePass`), hence their separability
projection (`DetectorPassage.natural_sepMorW`). -/
theorem strand_natural_centre (symm : B.toStrandPassages.Symm) (p : Bool) :
    (B.X p).Natural (B.vacuumPassage symm).regular.loopProj :=
  DetectorPassage.natural_sepMorW (B.strand_natural_hostMul p) (B.strand_natural_hostUnit p)
    (B.strand_natural_cablePass p B.host.obj)

/-- **The host passes its own centre projection on the passed side.** -/
theorem hostDetector_natural_centre (symm : B.toStrandPassages.Symm) :
    B.hostDetector.Natural (B.vacuumPassage symm).regular.loopProj :=
  B.hostDetector_natural (B.strand_natural_centre symm)

end SymPlGH.Evaluation.Odd.Chains.BraidedStrands

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Symmetric (sepMorW)
open scoped Kronecker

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
  RNatCell.Notation.HostN RNatCell.Notation.HostR Notation.CentreN RNatCell.Notation.CentresOne

/-- **The code of the centre of the uncut host of the cell** (Lemma 15.17; the anchored range on the host
word kept by its chains): the range vacuum on the centre projection `Z` of the host, with the product
`√d_B (Z ⊗ Z) m Z`, the unit `√d_B⁻¹ η`, the self-passage `(Z ⊗ Z) s (Z ⊗ Z)` and block dimension one, `d_B` the one
block dimension of the components of the identity. -/
noncomputable def cellCentreLift : Structure.RangeCentre (AW) (HostN).obj :=
  (HostN).centreCode (CentresOne).dB (CentresOne).dB_pos (CentresOne).centre_adjoint_one (CentresOne).column_one

open scoped Notation.CentreL

/-- The projection of the lifted centre is the natural projection. -/
theorem cellCentreLift_e : (CentreL).e = (CentreN) :=
  VacuumPassage.centreCode_e _ _ _ _ _

/-- **The inclusion of the centre is natural for the passage of the host through every word** (Lemma 15.17 and
Section 15, the inclusion from the whole centre code into the vacuum is natural by the checking
rule): `(Z ⊗ 1) P_T = P_T (1 ⊗ Z)`. -/
theorem cellCentre_natural (T : Detectors.Alpha.AWords (LObj)) :
    ((CentreN) ▷ T) ≫ (BraidedN).hostDetector.pass T = (BraidedN).hostDetector.pass T ≫ (T ◁ (CentreN)) :=
  (cellHost_passageLaws M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    vacLaw symm T).centre

/-- **The centre projection is natural for the passage of the host through every word on the passed side.** -/
theorem cellCentre_natural_host : (BraidedN).hostDetector.Natural (CentreN) :=
  (BraidedN).hostDetector_natural_centre (cellLastStrandsSymm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
    conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw symm)

end SymPlGH.Evaluation.Odd.Record
