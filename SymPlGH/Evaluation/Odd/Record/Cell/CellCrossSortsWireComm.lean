module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsComm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The carried word between two codes commutes with the transported identities of the lift (hb of the comparison)
(Lemmas 15.17 and 13.25)

See Lemmas 15.17 and 13.25.

* `isBimMat_cast`: a bimodule matrix between the words of two realization lists read through casts of equal lists;
* `wire_tdw_comm`: **hb of the carried-code comparison**: at a pair `d`, the transported identity of the lift moved
  past the word of `c` after the slot conjugate of the read transported word `w_i ▷ T` from `c'` to `c` is that slot
  conjugate after the transported identity of the lift moved past the word of `c'` (`D_g W = W D_J`).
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

open scoped Notation.RHc Notation.WTl Notation.CSc_CLx Notation.passcY Notation.WuC Notation.DWY

/-- A bimodule matrix between the base words of two realization lists, read through casts of equal lists. -/
theorem isBimMat_cast {l₁ l₁' l₂ l₂' : List Bool} (h₁ : l₁ = l₁') (h₂ : l₂ = l₂')
    (G : Matrix (Fin Y.O.k × WTl l₂) (Fin Y.O.k × WTl l₁) ℂ)
    (hG : OpenedCarrierData.IsBimMat ((DWY) ((BWY) ((ExtCY).wordObj l₁))) ((DWY) ((BWY) ((ExtCY).wordObj l₂))) G) :
    OpenedCarrierData.IsBimMat ((DWY) ((BWY) ((ExtCY).wordObj l₁'))) ((DWY) ((BWY) ((ExtCY).wordObj l₂')))
      (G.submatrix (Prod.map id (Equiv.cast (congrArg (fun l => WTl l) h₂.symm)))
        (Prod.map id (Equiv.cast (congrArg (fun l => WTl l) h₁.symm)))) := by
  subst h₁ h₂
  exact hG

set_option maxHeartbeats 3200000 in
/-- **hb of the carried-code comparison**: `D_g W = W D_J` at a pair `d`, for a map `w_i` of the
words in the wire from `c'` to `c`. -/
theorem wire_tdw_comm (x : Bool) (d : PositionPair S.outer Y.O)
    (wi : ((RY).wire (Y.sortList c')).obj ⟶ ((RY).wire (Y.sortList c)).obj) :
    (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y (copyWordAt Y d c.U))) Y.O.sort Y.O.res.ι)
        (copyTransport Y (𝟙 (copyLiftLetter Y x)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c.U).symm.prodCongr (liftBaseEquiv Y x).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c.U).symm.prodCongr (liftBaseEquiv Y x).symm)) *
      ((Y.O.res.α (cellExch Y d) ⊗ₖ (1 : Matrix (WuC c × BXc x) (WuC c × BXc x) ℂ)) *
        ((CTY) (wi ▷ TxW x)).submatrix (RHc c x) (RHc c' x) *
        ((Y.O.res.α (cellExch Y d))ᴴ ⊗ₖ (1 : Matrix (WuC c' × BXc x) (WuC c' × BXc x) ℂ))) =
    ((Y.O.res.α (cellExch Y d) ⊗ₖ (1 : Matrix (WuC c × BXc x) (WuC c × BXc x) ℂ)) *
        ((CTY) (wi ▷ TxW x)).submatrix (RHc c x) (RHc c' x) *
        ((Y.O.res.α (cellExch Y d))ᴴ ⊗ₖ (1 : Matrix (WuC c' × BXc x) (WuC c' × BXc x) ℂ))) *
      (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y (copyWordAt Y d c'.U))) Y.O.sort Y.O.res.ι)
        (copyTransport Y (𝟙 (copyLiftLetter Y x)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c'.U).symm.prodCongr (liftBaseEquiv Y x).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c'.U).symm.prodCongr (liftBaseEquiv Y x).symm)) := by
  have tg := tdw_cell Y x d c.U
  have tj := tdw_cell Y x d c'.U
  have wr := whiskerT_read Y x wi
  have hG := isBimMat_cast Y (Y.sortList_rword c') (Y.sortList_rword c) ((CTY) wi) (openedTr_self Y wi).1
  have hH := (openedTr_self Y (𝟙 (cellLiftLetter Y x))).1
  have i := Fine.slotConj_rtensor_ltensor Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY)
    (cellExch Y d) _ hG ((CTY) (𝟙 (cellLiftLetter Y x))) hH
  have hk : ∀ {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
      (M : Matrix (Fin Y.O.k × Yb) (Fin Y.O.k × Ya) ℂ),
      (Y.O.res.α (cellExch Y d) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M *
        ((Y.O.res.α (cellExch Y d))ᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      kronConj (Y.O.res.α (cellExch Y d)) M :=
    fun M => by unfold kronConj; rw [conjTranspose_kronecker, conjTranspose_one]
  have hr : ∀ {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
      (M : Matrix (Fin Y.O.k × Yb) (Fin Y.O.k × Ya) ℂ), openWhiskerRight (BXc x) M = rtensorMat M (BXc x) :=
    fun M => by
      ext ⟨a, u, l⟩ ⟨a', u', l'⟩
      simp only [openWhiskerRight, rtensorMat, Matrix.of_apply, Matrix.one_apply]
  have W' := (hk (((CTY) (wi ▷ TxW x)).submatrix (RHc c x) (RHc c' x))).trans
    (congrArg (kronConj (Y.O.res.α (cellExch Y d))) (wr.trans (hr _)))
  exact (congrArg₂ (· * ·) tg W').trans (i.symm.trans (congrArg₂ (· * ·) W'.symm tj.symm))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
