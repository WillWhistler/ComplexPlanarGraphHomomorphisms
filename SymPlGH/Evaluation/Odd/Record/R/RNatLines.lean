module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamActual
public import SymPlGH.Evaluation.Odd.Fine.TwistCarrier
public import SymPlGH.Evaluation.Odd.Fine.CornerSlotUnit
public import SymPlGH.Decision.Spaces.Pair.TwistLines
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The twisted lines of the slot permutations over the words of a support pair (Lemma 13.27 and Section 44)

Section 44 (the slot permutations `g` within each sort give `L_g = ₁K_{α_g}` and `π_g = m(1 ⊗ α_g)` by Lemma 13.27; the
table of columns on the lines), Lemma 13.27 (the slot action on the corner and on the opened carriers).

At the matrices of a support pair, on the chain datum of a cell `c₀` with the projection letters, at a full corner
(`V Vᴴ = 1`):

* `famLetterTwist`: **the twisted unitaries of the letters `W`, `Wᵛ`** of the words of the family under a slot
  permutation: the slot action on the opened wire and on its genuine dual;
* `famTwistLines`: **the twisted lines of the slot permutations** over the words of the family, the slot action on the
  corner composing as the permutations (`cornerSlotAut_mul`);
* `famLineData`: **the line data of the table** with the slot parts of given realized columns as leaves: the leaf of a
  column at the line of `g` is its slot part for `π_g^* η` (`slotUnit`, twisted by `slotUnit_twist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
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
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Ext

/-- **The twisted unitaries of the letters `W`, `Wᵛ`** of the words of the family under a slot permutation `g`
Lemma 13.27: the slot action on the opened wire and on its genuine dual. -/
def famLetterTwist (g : SlotPerm (S.outer.slotCount O.sort)) : ∀ b : Bool,
    BimCat.TwistIso (cornerSlotAut O.res hV h_vv g)
      (Words.real (ReadWords.extRead (Act) (Fm).toShores.read) ((Ext).letter b))
      (Words.real (ReadWords.extRead (Act) (Fm).toShores.read) ((Ext).letter b))
  | false => (twistCarrier O.res hV hp h_vv g M.L1 pL1).u
  | true => (twistCarrier O.res hV hp h_vv g M.L1 pL1).u.dual

/-- **The twisted lines of the slot permutations** over the words of the family (Lemma 13.27 and Section 44):
`L_g = ₁K_{α_g}` with the slot action on the corner, the twisted unitaries of the letters (`famLetterTwist`). -/
def famTwistLines :
    Pair.TwistLines (Ext) (ReadWords.functor (ReadWords.extRead (Act) (Fm).toShores.read)) where
  Gl := SlotPerm (S.outer.slotCount O.sort)
  mul g h := g * h
  aut g := cornerSlotAut O.res hV h_vv g
  aut_mul g h := cornerSlotAut_mul O.res hV h_vv g h
  twist g b := famLetterTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ g b

end SymPlGH.Evaluation.Odd.Record
