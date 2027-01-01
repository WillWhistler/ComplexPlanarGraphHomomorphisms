module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsMergedAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEmbReadFix
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortCodeFactor
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreHBr
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The merged code of a code at the sorts at every position pair (Lemma 15.17)

Lemma 15.17 (the code realized in the opened word of its letters), Lemma 15.17 (the merges made
one pair at a time), Lemma 13.27 (the slot actions).

* `RNatCell.sortCode_readE_fix`: the reading at the cell of the projection of a code fixes the isometry of the code
  on its range, read through the pins as the points of a pair (`cellLastRead_mul_rangeIso`,
  `cellLastRead_fix_of_cols`);
* `RNatCell.sorts_mergedCode_pair`: **at the pair of the cell, the transported projection of a code at the sorts
  beside the lift fixes the merged inclusion of the code** (`stepOne_cellPair_read` at the projection,
  `codeFactor_fix_algebra`);
* `RNatCell.sorts_mergedCode_at`: **at every position pair `d`, the `α`-conjugate of the transported projection fixes
  the merged inclusion of the code at `d`** ( `A_d J_d = J_d`; `Fine.mergedFix_of_conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY


variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (L : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))

open scoped Notation.BXY Notation.IS

set_option hygiene false in
local notation "QT[" t "]" => (show Matrix (BXY × IS[t]) (IS[t] × BXY) ℂ from cellOwnPass Y (fun t => (sc t).K)
  (fun t => (sc t).Pw) hper (fun t => (sc t).Hd) L (cellLiftLetter Y x) t)

open scoped Notation.QS_EmS_etc Notation.WuS Notation.ΨS Notation.LtS Notation.AD

set_option maxHeartbeats 2000000 in
/-- **The reading at the cell of the projection of a code fixes the isometry of the code on its range**, read
through the pins as the points of a pair (Lemma 15.17). -/
theorem sortCode_readE_fix (c : CellSortCode Y) :
    ((CRY) c.e).submatrix (Prod.map (pinEquiv Y).symm id) (Prod.map (pinEquiv Y).symm id) *
        (ofEquiv (CellWordCode.keptPairCoords (Y := Y) (U := c.U)) * c.K.embR) =
      ofEquiv (CellWordCode.keptPairCoords (Y := Y) (U := c.U)) * c.K.embR := by
  have hR := cellLastRead_mul_rangeIso Y c.K c.K.he c.K.e_idem
  have hfix := cellLastRead_fix_of_cols Y c.e _ hR
    (ofEquiv (CellWordCode.keptPairCoords (Y := Y) (U := c.U)) * c.K.embR)
    (1 : Matrix (Fin c.K.code.P.rank) (Fin c.K.code.P.rank) ℂ) (by
      intro f₀ w h
      rw [embR_keptPair_apply]
      have e1 := congrFun (congrFun (Matrix.mul_one (Matrix.of fun q a => c.K.rangeIso q a :
        Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) c.U)) (Fin c.K.code.P.rank) ℂ))
        ((pairTupEquivAt (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)) f₀, w)) h
      rw [Matrix.mul_apply] at e1
      exact e1.symm)
  have hP : ∀ a : S.outer.X false × S.outer.X true,
      (pairTupEquivAt (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)).symm
        ((pinEquiv Y).symm a) = a := by
    intro a
    rw [pinEquiv_symm_apply]
    exact Equiv.symm_apply_apply _ a
  ext ⟨p, w⟩ h
  have e := congrFun (congrFun hfix ((pinEquiv Y).symm p, w)) h
  rw [Matrix.mul_apply, cellPairRead_apply, hP] at e
  rw [Matrix.mul_apply, ← e]
  refine Fintype.sum_equiv ((pinEquiv Y).symm.prodCongr (Equiv.refl _)) _ _ fun q => ?_
  rw [Matrix.submatrix_apply]
  simp only [Prod.map, id, Equiv.prodCongr_apply, Equiv.refl_apply]
  rw [cellPairRead_apply, hP]

/-- **At the pair of the cell, the transported projection of a code at the sorts beside the lift fixes the merged
inclusion of the code** (Lemma 15.17). -/
theorem sorts_mergedCode_pair (x : Bool) (t : RNatSort) :
    openWhiskerRight (BXY) ((CTY) (sc t).e) *
      (((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eS[t]) * EmS[t]) ⊗ₖ
          (1 : Matrix (BXY) (BXY) ℂ))).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × BXY) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eS[t]) * EmS[t]) ⊗ₖ
          (1 : Matrix (BXY) (BXY) ℂ))).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × BXY) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id := by
  cases t
  · have hMR := stepOne_cellPair_read Y (g := (sc .grade).e) (sc .grade).K.he
    have hv := sortCode_readE_fix Y (sc .grade)
    have h := codeFactor_fix_algebra (Xc := BXY) _ _ _ _ hMR hv
    exact h
  · have hMR := stepOne_cellPair_read Y (g := (sc .centre).e) (sc .centre).K.he
    have hv := sortCode_readE_fix Y (sc .centre)
    have h := codeFactor_fix_algebra (Xc := BXY) _ _ _ _ hMR hv
    exact h
  · rename_i j
    have hMR := stepOne_cellPair_read Y (g := (sc (.comp j)).e) (sc (.comp j)).K.he
    have hv := sortCode_readE_fix Y (sc (.comp j))
    have h := codeFactor_fix_algebra (Xc := BXY) _ _ _ _ hMR hv
    exact h

/-- **The merged code of a code at the sorts at every position pair** (Lemma 15.17): `A_d J_d = J_d` with `A_d` the
`α`-conjugate of the transported projection of the code beside the lift. -/
theorem sorts_mergedCode_at (x : Bool) (t : RNatSort) (d : PositionPair S.outer Y.O) :
    ((AD[d] ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ)) * openWhiskerRight (BXY) ((CTY) (sc t).e) *
        ((AD[d])ᴴ ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ))) *
      (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eS[t]) * EmS[t]) ⊗ₖ
          (1 : Matrix (BXY) (BXY) ℂ))).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × BXY) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eS[t]) * EmS[t]) ⊗ₖ
          (1 : Matrix (BXY) (BXY) ℂ))).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × BXY) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id := by
  have h0 := sorts_mergedCode_pair Y hper sc x t
  have hst := stepOne_slotTwist S.outer Y.O (pairSwap Y (cellPair₀ Y) d) d (cellPair₀ Y)
    (pairSwap_slot_false Y (cellPair₀ Y) d) (pairSwap_slot_true Y (cellPair₀ Y) d)
  have hα : (AD[d])ᴴ * AD[d] = 1 := mul_eq_one_comm.mp (Y.O.res.α_unitary _)
  have key := Fine.mergedFix_of_conj (T := Fin Y.O.k) (P := S.outer.X false × S.outer.X true)
    (Yo := WuS[t] × BXY) (AD[d]) hα (stepOne S.outer Y.O d) (stepOne S.outer Y.O (cellPair₀ Y)) hst
    ((ofEquiv (eS[t]) * EmS[t]) ⊗ₖ (1 : Matrix (BXY) (BXY) ℂ)) (fun q => ((q.1, q.2.1), q.2.2))
    (openWhiskerRight (BXY) ((CTY) (sc t).e)) h0
  exact key

end RNatCell

end SymPlGH.Evaluation.Odd.Record
