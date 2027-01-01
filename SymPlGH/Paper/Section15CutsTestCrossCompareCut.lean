module

public import SymPlGH.Paper.Section15CutsTestCrossCompareHost
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandCable
public import SymPlGH.Util.KernelRefl

/-!
# The transported cut of a strand moved past the word of a code (Lemma 15.17)

Lemma 15.17 (the copies over the position pairs), Lemma 13.25 (the tensor rules), for a strand with word `A` carried
to the position pair of the cell as a word `Z` (coordinates `eZ`, a cast) with a cut `e'` whose transport reads as the
transport of a cut `ec` of `A`:

* `strandTd_cell`: **the transported cut `D` moved past the word of a code at a pair `d` is the transported cut of
  `A` moved past the word of the code at the cell**;
* `strandTd_idem`: `D D = D`;
* `strandCodeAt_tdw_comm`: `A D = D A` for the `α_d`-conjugate `A` of the transported image of an endomorphism of the
  word of the code beside `A`;
* `strandWire_tdw_comm`: `D_c W = W D_c'` for a map `W` of the words in the wire of two codes;
* `strandRtd_fix_conj`: the right rule of the transported identity of the word of the code at `d` fixes the
  `α_d`-conjugate of the transported image of an endomorphism of the word of the code beside `A`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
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
  Notation.EDagY Notation.AWY Notation.RY Notation.BWY Notation.EWY Notation.WTY Notation.WAY Notation.WuC
  Notation.ALc Notation.ARc Notation.WTl Notation.passcY Notation.DWY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.AXd

variable (A : Detectors.Alpha.AWords (LObjY)) {Z : Detectors.Alpha.AWords (FObjY)}
  (hZ : copyBase Y Z = (CBaseY) A)
  (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
  (heZ : eZ = Equiv.cast (congrArg (Fine.wordTy (YB)) hZ))
  (e' : Z ⟶ Z) (ec : A ⟶ A)
  (hcut : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) ec)

set_option hygiene false in
local notation "TA" => ((RY).evalTree (WireTree.ofList ((AlphY).rword A))).obj

set_option hygiene false in
local notation "BA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "RHA" c:max => (Equiv.prodAssoc _ _ _).symm.trans (Y.strandRRc c A)

set_option hygiene false in
local notation "CSc" c:max => Equiv.cast (congrArg (fun l => WTl l) (Y.sortList_rword c).symm)

variable {c c' : Y.CellSortCode}

include hZ heZ hcut in
set_option maxHeartbeats 1600000 in
/-- **The transported cut of a strand moved past the word of a code at a pair, on the coordinates of the cell**, is
the transported cut of the word of the strand moved past the word of the code at the cell. -/
theorem strandTd_cell (c : Y.CellSortCode) (d : PositionPair S.outer Y.O) :
    Y.strandHostTD c eZ e' d =
      ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) c.U)) Y.O.sort Y.O.res.ι) ((CTY) ec) := by
  have h1 : copyBase Y (copyWordAt Y d c.U) = (CBaseY) c.U := copyBase_atPair Y d c.U
  have t := tde_cast' Y h1 hZ (copyBaseEquiv Y d c.U) eZ rfl heZ (copyTransport Y e')
  exact t.trans (congrArg (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) c.U)) Y.O.sort Y.O.res.ι))
    hcut)

include hZ heZ hcut in
set_option maxHeartbeats 1600000 in
/-- **The transported cut of a strand moved past the word of a code is idempotent**, for a cut with an idempotent transport. -/
theorem strandTd_idem (hi0 : copyTransport Y e' * copyTransport Y e' = copyTransport Y e') (c : Y.CellSortCode) (d : PositionPair S.outer Y.O) :
    (Y.strandHostTD c eZ e' d : Matrix (Fin Y.O.k × (WuC c × BA)) (Fin Y.O.k × (WuC c × BA)) ℂ) *
      Y.strandHostTD c eZ e' d = Y.strandHostTD c eZ e' d := by
  have t := Y.strandTd_cell A hZ eZ heZ e' ec hcut c d
  have hc := Y.O.res.compPass_unitary' (Fine.wordCar (PcY) ((CBaseY) c.U))
  have hi : (CTY) ec * (CTY) ec = (CTY) ec :=
    (congrArg₂ (· * ·) hcut.symm hcut.symm).trans ((Matrix.submatrix_mul_equiv (copyTransport Y e')
      (copyTransport Y e') ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)).trans
      ((congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)) hi0).trans hcut))
  have hm := ltensorMat_mul (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) c.U)) Y.O.sort Y.O.res.ι) hc.2
    ((CTY) ec) ((CTY) ec)
  rw [t]
  exact hm.symm.trans (congrArg (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) c.U)) Y.O.sort
    Y.O.res.ι)) hi)

include hZ heZ hcut in
set_option maxHeartbeats 1600000 in
/-- **`A D = D A`**: at a pair `d`, the `α_d`-conjugate of the transported image of an endomorphism `e` of the word of
a code beside `A` commutes with the transported cut of the strand moved past the word of the code at `d`. -/
theorem strandCodeAt_tdw_comm (c : Y.CellSortCode) (d : PositionPair S.outer Y.O) (e : c.U ⟶ c.U) :
    ((AXd d) ⊗ₖ (1 : Matrix (WuC c × BA) (WuC c × BA) ℂ)) * openWhiskerRight (BA) ((CTY) e) *
        ((AXd d)ᴴ ⊗ₖ (1 : Matrix (WuC c × BA) (WuC c × BA) ℂ)) * Y.strandHostTD c eZ e' d =
      Y.strandHostTD c eZ e' d * (((AXd d) ⊗ₖ (1 : Matrix (WuC c × BA) (WuC c × BA) ℂ)) *
        openWhiskerRight (BA) ((CTY) e) * ((AXd d)ᴴ ⊗ₖ (1 : Matrix (WuC c × BA) (WuC c × BA) ℂ))) := by
  have t := Y.strandTd_cell A hZ eZ heZ e' ec hcut c d
  have hr : openWhiskerRight (BA) ((CTY) e) = rtensorMat ((CTY) e) (BA) := by
    ext ⟨a, u, l⟩ ⟨a', u', l'⟩
    simp only [openWhiskerRight, rtensorMat, Matrix.of_apply, Matrix.one_apply]
  have hk : ((AXd d) ⊗ₖ (1 : Matrix (WuC c × BA) (WuC c × BA) ℂ)) * openWhiskerRight (BA) ((CTY) e) *
      ((AXd d)ᴴ ⊗ₖ (1 : Matrix (WuC c × BA) (WuC c × BA) ℂ)) =
      kronConj (AXd d) (rtensorMat ((CTY) e) (BA)) := by
    rw [hr]
    unfold kronConj
    rw [conjTranspose_kronecker, conjTranspose_one]
  rw [t, hk]
  exact Fine.slotConj_rtensor_ltensor Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY)
    (cellExch Y d) ((CTY) e) (openedTr_self Y e).1 ((CTY) ec) (openedTr_self Y ec).1

include hZ heZ hcut in
set_option maxHeartbeats 3200000 in
/-- **`D_c W = W D_c'`** at a pair `d`, for a map `w_i` of the words in the wire from `c'` to `c`, beside `A`. -/
theorem strandWire_tdw_comm (d : PositionPair S.outer Y.O)
    (wi : ((RY).wire (Y.sortList c')).obj ⟶ ((RY).wire (Y.sortList c)).obj) :
    Y.strandHostTD c eZ e' d *
      (((AXd d) ⊗ₖ (1 : Matrix (WuC c × BA) (WuC c × BA) ℂ)) *
        ((CTY) (wi ▷ TA)).submatrix (RHA c) (RHA c') *
        ((AXd d)ᴴ ⊗ₖ (1 : Matrix (WuC c' × BA) (WuC c' × BA) ℂ))) =
    (((AXd d) ⊗ₖ (1 : Matrix (WuC c × BA) (WuC c × BA) ℂ)) *
        ((CTY) (wi ▷ TA)).submatrix (RHA c) (RHA c') *
        ((AXd d)ᴴ ⊗ₖ (1 : Matrix (WuC c' × BA) (WuC c' × BA) ℂ))) * Y.strandHostTD c' eZ e' d := by
  have tg := Y.strandTd_cell A hZ eZ heZ e' ec hcut c d
  have tj := Y.strandTd_cell A hZ eZ heZ e' ec hcut c' d
  have wr := Y.strandWhiskerT_read A (c := c) (c' := c') wi
  have hG := isBimMat_cast Y (Y.sortList_rword c') (Y.sortList_rword c) ((CTY) wi) (openedTr_self Y wi).1
  have hH := (openedTr_self Y ec).1
  have i := Fine.slotConj_rtensor_ltensor Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY)
    (cellExch Y d) _ hG ((CTY) ec) hH
  have hk : ∀ {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
      (M : Matrix (Fin Y.O.k × Yb) (Fin Y.O.k × Ya) ℂ),
      (Y.O.res.α (cellExch Y d) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M *
        ((Y.O.res.α (cellExch Y d))ᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      kronConj (Y.O.res.α (cellExch Y d)) M :=
    fun M => by unfold kronConj; rw [conjTranspose_kronecker, conjTranspose_one]
  have hr : ∀ {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
      (M : Matrix (Fin Y.O.k × Yb) (Fin Y.O.k × Ya) ℂ), openWhiskerRight (BA) M = rtensorMat M (BA) :=
    fun M => by
      ext ⟨a, u, l⟩ ⟨a', u', l'⟩
      simp only [openWhiskerRight, rtensorMat, Matrix.of_apply, Matrix.one_apply]
  have W' := (hk (((CTY) (wi ▷ TA)).submatrix (RHA c) (RHA c'))).trans
    (congrArg (kronConj (Y.O.res.α (cellExch Y d))) (wr.trans (hr _)))
  exact (congrArg₂ (· * ·) tg W').trans (i.symm.trans (congrArg₂ (· * ·) W'.symm tj.symm))

set_option maxHeartbeats 1600000 in
/-- **The right rule of the transported identity of the word of a code at `d` fixes the `α_d`-conjugate of the
transported image of every endomorphism of the word of the code, beside `A`** (Lemma 15.17). -/
theorem strandRtd_fix_conj (c : Y.CellSortCode) (d : PositionPair S.outer Y.O) (e : c.U ⟶ c.U) :
    (Fine.rtensor (copyBase Y Z) (copyTransport Y (𝟙 (copyWordAt Y d c.U)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c.U).symm.prodCongr eZ.symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c.U).symm.prodCongr eZ.symm)) *
      (((AXd d) ⊗ₖ (1 : Matrix (WuC c × BA) (WuC c × BA) ℂ)) * openWhiskerRight (BA) ((CTY) e) *
        ((AXd d)ᴴ ⊗ₖ (1 : Matrix (WuC c × BA) (WuC c × BA) ℂ))) =
      ((AXd d) ⊗ₖ (1 : Matrix (WuC c × BA) (WuC c × BA) ℂ)) * openWhiskerRight (BA) ((CTY) e) *
        ((AXd d)ᴴ ⊗ₖ (1 : Matrix (WuC c × BA) (WuC c × BA) ℂ)) := by
  have hC := carriedAt_id_word Y d c.U
  unfold CarriedAt at hC
  have hid := (cellTransport_comp (g := e) (h := @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ c.U)).symm.trans
    (congrArg (CTY) (Category.comp_id e))
  have hR := rtensor_sub_eq_owr (copyBase Y Z) (copyTransport Y (𝟙 (copyWordAt Y d c.U)))
    (copyBaseEquiv Y d c.U).symm eZ.symm
  exact rule_fix_conj _ _ _ _ _ hR hC (alpha_cellExch_adj_mul Y d) hid

end RNatCell

end SymPlGH.Evaluation.Odd.Record
