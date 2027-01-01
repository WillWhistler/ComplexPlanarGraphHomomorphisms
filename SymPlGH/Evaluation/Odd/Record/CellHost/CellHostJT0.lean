module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostJIdent
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Evaluation.Odd.Record.FineCutGradeVacuum
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The total-zero law and the copies of the centre on the word of the two probes (Lemma 15.17)

Lemma 15.17 (`Λ_0 = Z`), Lemma 15.17.

On the word `P_t P_f` of the two probes (`cellProbeWord`, read as the host `Q ⊗ P`), with the vacuum `e` of the host,
its product `μ`, the total-zero projection `T₀` and the projection `Λ` onto the crossed commutant as maps of words:

* `cellT0W_vacLeft`, `cellT0W_vacRight`: **the vacuum laws of `T₀` on the outer letters** as maps of words, from the
  readings at the cell (`cellT0_vacLeft_cell`, `cellT0_vacRight_cell`);
* `cellCopyW_lambda`, `cellCopyW_vac`: **a state of the twisted vacuum fixed by the projection onto its centre,
  carried to the host by the inclusion of the vacuum letters, is fixed by `Λ` and by the vacuum `e`**.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Symmetric (sepMorW)
open scoped Kronecker

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped RNatCell.Notation.EDagC

without_info_trees
open scoped RNatCell.Notation.EActC

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.Vac

without_info_trees
open scoped RNatCell.Notation.LObj

without_info_trees
open scoped RNatCell.Notation.BraidedN

without_info_trees
open scoped RNatCell.Notation.HostN

without_info_trees
open scoped Notation.CentreN

without_info_trees
open scoped RNatCell.Notation.AW

without_info_trees
open scoped Notation.IncC

without_info_trees
open scoped RNatCell.Notation.VacE

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.muC

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.Incl

without_info_trees
open scoped Notation.Ev

without_info_trees
open scoped RNatCell.Notation.Vp

without_info_trees
open scoped RNatCell.Notation.Lam

without_info_trees
open scoped Notation.Mul₀

without_info_trees
open scoped Notation.Unit₀

without_info_trees
open scoped Notation.PW_cellHost

without_info_trees
open scoped Notation.ιU

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.QCn

without_info_trees
open scoped Notation.QQ

without_info_trees
open scoped RNatCell.Notation.T0c

without_info_trees
open scoped Notation.matC

without_info_trees
open scoped Notation.EvW

without_info_trees
open scoped Notation.MulW

without_info_trees
open scoped Notation.T0W

without_info_trees
open scoped RNatCell.Notation.LamW

without_info_trees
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
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

/-! ### The total-zero law as maps of words -/

/-- The vacuum of the host as a map of the word of the two probes. -/
abbrev cellVacW : (PW) ⟶ (PW) := InducedCategory.homMk (Ev)

/-- The product of the host as a map of words. -/
abbrev cellMulW : (PW) ⊗ (PW) ⟶ (PW) := InducedCategory.homMk (muC)

/-- The total-zero projection as a map of words. -/
abbrev cellT0W : (PW) ⊗ (PW) ⟶ (PW) ⊗ (PW) := InducedCategory.homMk (T0c)

/-- The projection onto the crossed commutant of the host as a map of words. -/
abbrev cellLambdaW : (PW) ⟶ (PW) := InducedCategory.homMk (Lam)

/-! ### The copies of the centre in the host -/

/-- The inclusion of the vacuum letters is fixed by the vacuum of the host. -/
theorem cellJVacIncl_vac : (Incl) ≫ (Ev) = (Incl) := by
  have hp1 := cellJVacIncl_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw
  have hi := cellVacIncl_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  exact (congrArg (fun z => (Incl) ≫ z) hp1).symm.trans (by rw [← Category.assoc, hi, Category.id_comp])

end SymPlGH.Evaluation.Odd.Record
