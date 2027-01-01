module

public import SymPlGH.Evaluation.Odd.Record.R.RNatRecord
public import SymPlGH.Evaluation.Odd.Record.RecStates
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The native states of the words of the chain of a support pair (Section 44)

Section 44 (every vector of the row spaces is in the span of native diagrams at the given
boundary, since `A` there is ambient and each column is a restricted actual map up to scale evaluated at the
unit of its line; the ambient arrows are the spans of the native diagrams).

At the matrices of a support pair, on the words of the chain with the projection letters, the native states are the
member states of the record placement at the reference beside the record words (`recStates`):

* `famNatRec_palette`: **the column of every expression of the table is a native state** when the record matrices of
  the leaves are realized, the twisted cups of the letters being realized states (`famStateMem_twistedCupRec`);
* `famNatRec_map`: **the realizations of the actual maps carry the native states along**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Word
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

variable (L : ExactFieldPresentation) {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
  {D : FramedProductData P R₀} {period : ℕ}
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
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)
  (h_vv : V * Vᴴ = 1)

open scoped Notation.Fm Notation.Act Notation.Tlf Notation.SN Notation.mN Notation.hN Notation.ExtN Notation.GW_2
  Notation.rlN Notation.ExtAct

/-- **The native states of the words of the chain of a support pair** (Section 44): the member states of the record
placement at the reference beside the record words. -/
abbrev famNatRec : ∀ w : List Bool, Submodule ℂ (((GW).obj ((ExtN).wordObj w)).bim.ι → ℂ) :=
  recStates (mN) rnatRecLetter (hN)

/-- **The column of every expression of the table of a support pair is a native state of its word** (Section 44) when
the record matrices of the leaves are realized: the twisted cups of the letters are realized states
(`famStateMem_twistedCupRec`). -/
theorem famNatRec_palette {mm : ℕ} {ll : Fin mm → SlotPerm (S.outer.slotCount O.sort)} {lw : Fin mm → List Bool}
    {lst : ∀ i, BimCat.lineObj (cornerRefFrobenius hV) ((Tlf).aut (ll i)) ⟶ (GW).obj ((ExtN).wordObj (lw i))}
    (hleaf : ∀ i, (SN).Realized O.sort O.res (.prod .ref (.word [])) (.prod .ref (.word (recWord rnatRecLetter (lw i))))
      (recM (mN) (Tlf) rnatRecLetter (hN) (Pair.LineExpr.leaf (T := (Tlf).lineData mm ll lw lst) i)))
    {g : SlotPerm (S.outer.slotCount O.sort)} (e : Pair.LineExpr ((Tlf).lineData mm ll lw lst) g) :
    BimCat.mat e.ev *ᵥ BimCat.unitVec (cornerRefFrobenius hV) ∈
      famNatRec L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ e.wd :=
  col_mem_recStates (mN) rnatRecLetter (hN) (Tlf) (outerCode_mul xfer S.charts roots)
    (outerCode_cross xfer S.charts S.hL S.hR) (outerCode_unit xfer S.charts roots)
    (fun u => Fine.PaletteFrameData.toPlacement_passMem _ _ _ _ _ O.sort
      (baseFrameData_slotPasses (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
        xfer C positive conj keep roots) u)
    h_vv (fun h => local_adjoint C conj keep h) hleaf
    (famStateMem_twistedCupRec L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ h_vv) e

/-- **The realizations of the actual maps of the words of the chain of a support pair carry the native states
along** (Section 44). -/
theorem famNatRec_map {T T' : List Bool} (f : (ExtN).wordObj T ⟶ (ExtN).wordObj T') (hf : f ∈ (ExtAct).actual)
    (v : ((GW).obj ((ExtN).wordObj T)).bim.ι → ℂ)
    (hv : v ∈ famNatRec L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ T) :
    BimCat.mat ((GW).map f) *ᵥ v ∈
      famNatRec L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ T' :=
  recStates_map (mN) rnatRecLetter (hN) f hf v hv

end SymPlGH.Evaluation.Odd.Record
