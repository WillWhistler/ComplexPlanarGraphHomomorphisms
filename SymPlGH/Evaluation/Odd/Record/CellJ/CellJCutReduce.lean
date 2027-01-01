module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutRange
public import SymPlGH.Evaluation.Odd.Structure.RangeCutLaws
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The laws of the comparison code on the cut range from the laws of `J′` and the end cuts (Lemma 15.17)

Lemma 15.17 (the ordinary end cuts select its diagonal part: multiplication on either
side by a block unit preserves loops by the two module laws, so on opened copies these are commuting
orthogonal projections, and their product is one actual orthogonal projection; so the relation restricts
to J).

At the cell of the last pair of slots:

* `CellJPrimeLaws`, `cellJPrimeLaws_of`: the laws of the range `J′` before the end cuts (self-adjoint idempotent holding
  the unit, product associative with a two-sided unit), read from the carriers of a fine cut;
* `cJCutRange_eq`: the cut range is `(D ⊗ D) J′` when the end cuts commute with the projection onto `X_t ⊗ X_f`;
* `cellJCutLaws_of`: **the laws `CellJCutLaws` from those of `J′`, the end cut facts (a self-adjoint idempotent
  commuting with `J′` and with `X_t ⊗ X_f`, fixing the unit), the closure of the cut range under the product, the Gram
  and the Frobenius identity on the cut range** (`Structure.cut_idem`, `Structure.cutMul_assoc`, …).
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
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Real_cellJ

without_info_trees
open scoped Notation.Retr

without_info_trees
open scoped Notation.URet

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped Notation.PFam

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.muC

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.Incl_cellJ

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.Symm

without_info_trees
open scoped Notation.Rg

without_info_trees
open scoped Notation.dBc

without_info_trees
open scoped Notation.JCR_2

without_info_trees
open scoped Notation.JCM_2

without_info_trees
open scoped Notation.JUnitC

without_info_trees
open scoped Notation.JMulC

without_info_trees
open scoped Notation.RawC

without_info_trees
open scoped Notation.DC

without_info_trees
open scoped Notation.hLr

without_info_trees
open scoped Notation.hLc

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
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

/-- **The laws of the range `J′` before the end cuts** (Lemma 15.17): a self-adjoint idempotent holding the unit, with
  the
product associative and the unit a two-sided unit on its range. -/
structure CellJPrimeLaws : Prop where
  idem : (Rg) ≫ (Rg) = (Rg)
  adj : (EDagC).adjoint (Rg) = (Rg)
  unit : (JUnitC) ≫ (Rg) = (JUnitC)
  assoc : ((JMulC) ▷ ((Co) ⊗ (Co))) ≫ (JMulC) =
    (α_ ((Co) ⊗ (Co)) ((Co) ⊗ (Co)) ((Co) ⊗ (Co))).hom ≫ (((Co) ⊗ (Co)) ◁ (JMulC)) ≫ (JMulC)
  unit_mul : (λ_ ((Co) ⊗ (Co))).inv ≫ ((JUnitC) ▷ ((Co) ⊗ (Co))) ≫ (JMulC) = (Rg)
  mul_unit : (ρ_ ((Co) ⊗ (Co))).inv ≫ (((Co) ⊗ (Co)) ◁ (JUnitC)) ≫ (JMulC) = (Rg)

/-- **The laws of `J′` at the cell**, read from the carriers of a fine cut of the conjugate-mirror datum. -/
theorem cellJPrimeLaws_of (c : FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hc : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) :
    CellJPrimeLaws M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
      hVe hpe hVz where
idem := cJRange_idem_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz c (hLr hv) (hLc c)
adj := cJRange_adjoint_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz c (hLr hv) (hLc c)
unit := cJUnit_range_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz c (hLr hv) (hLc c)
assoc := hc.elim fun _ h => cJMul_assoc_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
      l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c (hLr hv) (hLc c) h.1 h.2
unit_mul := hc.elim fun _ h => cJUnit_mul_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c (hLr hv) (hLc c) h.1 h.2
mul_unit := hc.elim fun _ h => mul_cJUnit_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c (hLr hv) (hLc c) h.1 h.2

without_info_trees
variable {ι : Type} [Fintype ι]

end SymPlGH.Evaluation.Odd.Record
