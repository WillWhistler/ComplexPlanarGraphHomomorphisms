module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsCompare
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTrInterchange
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A carried word between the words of two codes beside the lift, read on the coordinates of the codes
(hW of the carried-code comparison; Lemma 15.17)

See Lemma 15.17.

* `whiskerT_read`: **the transport of a map of the words in the wire of the realization lists of two codes beside
  the realization word of the lift, read on the coordinates of the codes beside the lift, is the transport of the
  map read through the casts of the coordinates, beside the lift**.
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

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.WAY Notation.TT Notation.TxW Notation.RRc Notation.CCc Notation.BXc

variable {c c' : Y.CellSortCode}

open scoped Notation.RHc Notation.WTl Notation.CSc_CLx

set_option maxHeartbeats 1600000 in
/-- The coordinates of a code beside the lift, read in the base word of the words in the wire. -/
theorem rhc_eq (x : Bool) (c : Y.CellSortCode) :
    RHc c x = (Equiv.refl (Fin Y.O.k)).prodCongr (((CSc c).prodCongr (CLx x)).trans
      ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))).symm) := by
  have hE := wireAppend_cast_equiv Y (Y.sortList_rword c).symm (Y.liftWire_rword x).symm (Y.rword_sortL c x)
  rw [← hE]
  rfl

set_option maxHeartbeats 1600000 in
/-- **A map of the words in the wire of two codes beside the realization word of the lift, read on the coordinates
of the codes beside the lift**, is the transport of the map read through the casts, beside the lift. -/
theorem whiskerT_read (x : Bool) (f : ((RY).wire (Y.sortList c')).obj ⟶ ((RY).wire (Y.sortList c)).obj) :
    ((CTY) (f ▷ TxW x)).submatrix (RHc c x) (RHc c' x) =
      openWhiskerRight (BXc x) (((CTY) f).submatrix (Prod.map id (CSc c)) (Prod.map id (CSc c'))) := by
  have tr := cellTransport_whiskerRight_reix Y f (TxW x) (cellTransport_id_wire Y ((RY).evalTree (TT x)).property)
  have e1 := (congrArg (fun M => M.submatrix (RHc c x) (RHc c' x)) tr).trans
    ((congrArg₂ (fun r s => Matrix.submatrix (reix ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c')).obj)
        ((AlphY).rword (TxW x))) ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x)))
        (openWhiskerRight _ ((CTY) f))) r s)
      (congrArg DFunLike.coe (rhc_eq Y x c)) (congrArg DFunLike.coe (rhc_eq Y x c'))).trans
      (Matrix.submatrix_submatrix (openWhiskerRight _ ((CTY) f))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj)
          ((AlphY).rword (TxW x))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c')).obj)
          ((AlphY).rword (TxW x))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (((CSc c).prodCongr (CLx x)).trans
          ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (((CSc c').prodCongr (CLx x)).trans
          ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c')).obj) ((AlphY).rword (TxW x))).symm))))
  have hr : ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj)
      ((AlphY).rword (TxW x)))) ∘ ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (((CSc c).prodCongr (CLx x)).trans
        ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))).symm)) =
      Prod.map id (Prod.map (CSc c) (CLx x)) := by
    funext ⟨a, u, b⟩
    simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq, Equiv.trans_apply,
      Equiv.apply_symm_apply]
  have hs : ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c')).obj)
      ((AlphY).rword (TxW x)))) ∘ ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (((CSc c').prodCongr (CLx x)).trans
        ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c')).obj) ((AlphY).rword (TxW x))).symm)) =
      Prod.map id (Prod.map (CSc c') (CLx x)) := by
    funext ⟨a, u, b⟩
    simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq, Equiv.trans_apply,
      Equiv.apply_symm_apply]
  have e2 := congrArg₂ (fun r s => (openWhiskerRight _ ((CTY) f)).submatrix r s) hr hs
  have e3 := openWhiskerRight_submatrix ((CTY) f) (CSc c) (CSc c') (CLx x)
  exact e1.trans (e2.trans e3)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
