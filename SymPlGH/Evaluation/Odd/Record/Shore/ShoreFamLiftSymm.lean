module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwistL
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwistR
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellSymm
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The symmetry of the crossings of a total-zero lift with itself and with a lift of the other sort (Section 44)

Lemmas 15.16 and 13.27: a slot
permutation within each sort carries any slot of sort `true` to the slot `r₀` of the cell and any slot of sort `false`
to the slot `l₀` of the cell, and it carries the crossings of the total-zero lifts at these slots to the crossings at
the slots of the cell, where the symmetry holds (`famCell_liftSymm`).

* `cellPairSwap`, `cellPairSwap_slotL`, `cellPairSwap_slotR`: the slot permutation exchanging a slot `j` of sort
  `true` with `r₀` and a slot `l` of sort `false` with `l₀`;
* `famLiftSymm_same`: **`c_(X,X) c_(X,X) = 1` for every total-zero lift of the family**;
* `famLiftSymm_mixed`: **`c_(Y,X) c_(X,Y) = 1` for total-zero lifts of shores of different sorts.**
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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

/-- **The slot permutation exchanging a slot `j` of sort `true` with the slot `r₀` of the cell and a slot `l` of sort
`false` with the slot `l₀` of the cell.** -/
def cellPairSwap (j : Fin (M.outerFamily.slotCount O.sort true)) (l : Fin (M.outerFamily.slotCount O.sort false)) :
    SlotPerm (S.outer.slotCount O.sort) :=
  Function.update (Function.update (1 : SlotPerm (S.outer.slotCount O.sort)) true (Equiv.swap j r₀)) false
    (Equiv.swap l l₀)

/-- The cell pair swap sends the slot `j` of the true sort to the slot `r₀`. -/
theorem cellPairSwap_slotL (j : Fin (M.outerFamily.slotCount O.sort true))
    (l : Fin (M.outerFamily.slotCount O.sort false)) :
    slotPerm O.sort (cellPairSwap M O l₀ r₀ j l) (M.outerFamily.slotAt O.sort true j) =
      M.outerFamily.slotAt O.sort true r₀ := by
  rw [CodeFamily.slotPerm_slotAt]
  simp [cellPairSwap]

/-- The cell pair swap sends the slot `l` of the false sort to the slot `l₀`. -/
theorem cellPairSwap_slotR (j : Fin (M.outerFamily.slotCount O.sort true))
    (l : Fin (M.outerFamily.slotCount O.sort false)) :
    slotPerm O.sort (cellPairSwap M O l₀ r₀ j l) (M.outerFamily.slotAt O.sort false l) =
      M.outerFamily.slotAt O.sort false l₀ := by
  rw [CodeFamily.slotPerm_slotAt]
  simp [cellPairSwap]

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

open scoped Notation.Ext Notation.Sides Notation.FReal Notation.Real_2

set_option hygiene false in
local notation "Lifts" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
    (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
    (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) (ofLex x)

open scoped Notation.TwL Notation.TwR_2 Notation.Sym

set_option hygiene false in
local notation "CellLL" => famCellSymm_inl_inl M @xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw h_vv c₀

set_option hygiene false in
local notation "CellLR" => famCellSymm_inl_inr M @xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw h_vv c₀

set_option hygiene false in
local notation "CellRL" => famCellSymm_inr_inl M @xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw h_vv c₀

set_option hygiene false in
local notation "CellRR" => famCellSymm_inr_inr M @xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw h_vv c₀

set_option hygiene false in
local notation "xL" => (toLex (.inl r₀) : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL))

set_option hygiene false in
local notation "xR" => (toLex (.inr l₀) : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL))

/-- Every shore of the family is a left shore or a mirror shore. -/
theorem shore_cases (k : Fin (Fm).hR ⊕ Fin (Fm).hL) : (∃ j, k = .inl j) ∨ ∃ l, k = .inr l := by
  cases k with
  | inl j => exact Or.inl ⟨j, rfl⟩
  | inr l => exact Or.inr ⟨l, rfl⟩

include h_vv l₀ hl₀ r₀ hr₀ in
/-- **`c_(X,X) c_(X,X) = 1` for every total-zero lift of the family** (Lemmas 15.16 and 13.27): the slot exchange
carrying the slot of the lift to the slot of the cell of its sort carries its crossing with itself to the crossing of
the lift at the cell with itself. -/
theorem famLiftSymm_same (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) :
    Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) x x ≫
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) x x = 𝟙 _ :=
  (shore_cases M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (ofLex x)).elim
    (fun h => h.elim fun j hx => (Sym) (cellSwap M O r₀ j) (x := x) (x' := xL) (y := x) (y' := xL)
      ((TwL) (cellSwap M O r₀ j) j r₀ (cellSwap_slot M O r₀ j) x (xL) hx rfl)
      ((TwL) (cellSwap M O r₀ j) j r₀ (cellSwap_slot M O r₀ j) x (xL) hx rfl) ((CellLL) lxfer law))
    (fun h => h.elim fun l hx => (Sym) (cellSwapR M O l₀ l) (x := x) (x' := xR) (y := x) (y' := xR)
      ((TwR) (cellSwapR M O l₀ l) l l₀ (cellSwapR_slot M O l₀ l) x (xR) hx rfl)
      ((TwR) (cellSwapR M O l₀ l) l l₀ (cellSwapR_slot M O l₀ l) x (xR) hx rfl) ((CellRR) lxfer law))

include h_vv l₀ hl₀ r₀ hr₀ in
/-- **`c_(Y,X) c_(X,Y) = 1` for total-zero lifts of shores of different sorts** (Lemmas 15.16 and 13.27): the slot
permutation exchanging the slots of the two lifts with the slots of the cell carries their crossings to the crossings
of the lifts at the cell. -/
theorem famLiftSymm_mixed (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) (x y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL))
    (hxy : (ofLex x).isLeft ≠ (ofLex y).isLeft) :
    Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) x y ≫
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) y x = 𝟙 _ :=
  (shore_cases M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (ofLex x)).elim
    (fun h => h.elim fun j hx => (shore_cases M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (ofLex y)).elim
      (fun h' => h'.elim fun _ hy => absurd (by simp [hx, hy]) hxy)
      (fun h' => h'.elim fun l' hy => (Sym) (cellPairSwap M O l₀ r₀ j l') (x := x) (x' := xL) (y := y) (y' := xR)
        ((TwL) (cellPairSwap M O l₀ r₀ j l') j r₀ (cellPairSwap_slotL M O l₀ r₀ j l') x (xL) hx rfl)
        ((TwR) (cellPairSwap M O l₀ r₀ j l') l' l₀ (cellPairSwap_slotR M O l₀ r₀ j l') y (xR) hy rfl)
        ((CellLR) lxfer law)))
    (fun h => h.elim fun l hx => (shore_cases M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (ofLex y)).elim
      (fun h' => h'.elim fun j' hy => (Sym) (cellPairSwap M O l₀ r₀ j' l) (x := x) (x' := xR) (y := y) (y' := xL)
        ((TwR) (cellPairSwap M O l₀ r₀ j' l) l l₀ (cellPairSwap_slotR M O l₀ r₀ j' l) x (xR) hx rfl)
        ((TwL) (cellPairSwap M O l₀ r₀ j' l) j' r₀ (cellPairSwap_slotL M O l₀ r₀ j' l) y (xL) hy rfl)
        ((CellRL) lxfer law))
      (fun h' => h'.elim fun _ hy => absurd (by simp [hx, hy]) hxy))

end SymPlGH.Evaluation.Odd.Record
