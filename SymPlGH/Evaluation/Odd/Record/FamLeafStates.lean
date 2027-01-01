module

public import SymPlGH.Evaluation.Odd.Record.FamEncodings
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLeafStates
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The realized leaves of the table of a support pair (Section 44)

See Section 44.

* `famSlotState_mem`: **the states `π_g^* η` of `K ⊗ K` are realized states of the record placement of a support
  pair** (`stateMem_slotState` at the outer codes);
* `famSlotLeaves_realized`: **the record matrices of the slot leaves of the table of a support pair are realized**,
  for columns of the leaf rows that are realized states of the record placement in the coordinates of the record: the
  hypothesis `hleaf` of `famWords_amb` and `famWords_tup` at the slot leaves of the table (`realized_recM_slotLeaves`,
  with the states `famSlotState_mem`).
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
open SymPlGH.Decision.Branch (CycCode)
open SymPlGH.Decision.Compile.Bal.OddCol (OddLeafRow leafWordD)
open scoped Kronecker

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
  (h_vv : V * Vᴴ = 1)
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Tlf Notation.mN Notation.hN Notation.SN Notation.GW Notation.ExtN

/-- **The states `π_g^* η` of `K ⊗ K` are realized states of the record placement of a support pair** (Section 44):
the adjoint of `π_g` on the unit of the reference, by the products, exchanges, units and adjoints of the outer codes. -/
theorem famSlotState_mem (g : SlotPerm (S.outer.slotCount O.sort)) :
    (SN).StateMem O.sort O.res (.prod .ref .ref)
      (Matrix.of fun p (_ : WordIdx (rnatDatum L M xfer O).letterDim []) => O.res.slotCoeff g p.1 p.2) :=
  stateMem_slotState (S := SN) (R := O.res) (sort := O.sort) (outerCode_mul xfer S.charts roots)
    (outerCode_cross xfer S.charts S.hL S.hR) (outerCode_unit xfer S.charts roots)
    (fun h => local_adjoint C conj keep h) g

/-- **The record matrices of the slot leaves of the table of a support pair are realized** (Section 44), for
columns of the leaf rows that are realized states of the record placement in the coordinates of the record: the
hypothesis `hleaf` of `famWords_amb` and `famWords_tup` at the slot leaves of the table, the leaf at the line of `g`
being the slot part of `π_g^* η` (`famSlotState_mem`) on the column of its row (`realized_recM_slotLeaves`). -/
theorem famSlotLeaves_realized (cc : CycCode) [NeZero cc.2.2.1]
    (vc : ∀ ρ : Option (OddLeafRow cc), ((GW).obj ((ExtN).wordObj (leafWordD cc ρ))).bim.ι → ℂ)
    (hcol : ∀ ρ, (SN).StateMem O.sort O.res (.prod .ref (.word (recWord rnatRecLetter (leafWordD cc ρ))))
      (recVec (mN) rnatRecLetter (hN) (leafWordD cc ρ) (vc ρ)))
    (i : Fin (famLeafM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ cc)) :
    (SN).Realized O.sort O.res (.prod .ref (.word []))
      (.prod .ref (.word (recWord rnatRecLetter (leafWordD cc
        (famLeafGrp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ cc i)))))
      (recM (mN) (Tlf) rnatRecLetter (hN) (Pair.LineExpr.leaf (T := (Tlf).lineData _
        (famLeafLine M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ cc)
        (fun i => leafWordD cc
          (famLeafGrp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ cc i))
        (Pair.TwistLines.slotLeaves (Tlf) (slotUnit O.res hV) (slotUnit_twist O.res hV h_vv) (Option (OddLeafRow cc))
          (leafWordD cc) vc)) i)) :=
  realized_recM_slotLeaves (mN) (Tlf) rnatRecLetter (hN) (outerCode_mul xfer S.charts roots)
    (outerCode_cross xfer S.charts S.hL S.hR)
    (fun u => Fine.PaletteFrameData.toPlacement_passMem _ _ _ _ _ O.sort
      (baseFrameData_slotPasses (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer
        C positive conj keep roots) u)
    (fun h => local_adjoint C conj keep h) (slotUnit O.res hV) (slotUnit_twist O.res hV h_vv) (Option (OddLeafRow cc))
    (leafWordD cc) vc (fun g => O.res.slotCoeff g) (fun _ => rfl)
    (famSlotState_mem L M xfer O positive conj keep roots) hcol i

end SymPlGH.Evaluation.Odd.Record
