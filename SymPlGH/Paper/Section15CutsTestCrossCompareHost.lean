module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortBridgeTest
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsJCutJ
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableK
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The host side of the comparison at independent positions, beside an arbitrary word (Lemma 15.17)

Lemma 15.17 (the host cable of a code through a word on the range of the code is the passage of its lift word), for an
arbitrary word `A` over the alphabet of the cell in place of the letter of a vacuum lift, the coordinates of the word
of a code beside `A` read through the realization lists:

* `strandSortProjT_read`: the transported projection of a code beside the word of the realization list of `A`, read
  on the coordinates of the code beside `A`, is the transported projection of the code beside `A`;
* `strandSortG1_lift_mat`, `strandHostAt_code_lift`: **the host cable of a code through `A` after the projection of the
  code is the passage of its lift word after it** (`G A = H A`), conjugated by `α`;
* `strandSortConjT_read`, `strandRangeAt_self`: the range of the lift word fixes the projection of the code beside `A`;
* `strandWhiskerT_read`, `strandHostAt_transport`, `strandCodeAt_carry`, `strandRangeAt_carry`: the transports along
  carried words of the passages of the lift words, the projections and the ranges.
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
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.WAY Notation.WuC Notation.ALc Notation.ARc Notation.WTl

variable (A : Detectors.Alpha.AWords (LObjY))

set_option hygiene false in
local notation "TTA" => WireTree.ofList ((AlphY).rword A)

set_option hygiene false in
local notation "TA" => ((RY).evalTree (WireTree.ofList ((AlphY).rword A))).obj

set_option hygiene false in
local notation "BA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "RRA" c:max => (Equiv.prodAssoc _ _ _).trans ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.cast
  (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.strandRword_sortL A c)))).symm.trans
    (cellAppendEquiv Y (c).U A)).symm)

set_option hygiene false in
local notation "CCA" c:max => (Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.cast (congrArg (fun Z : EWY => WTY Z)
    (congrArg (ExtCY).wordObj (Y.strandRword_sortR A c)))).symm.trans (cellAppendEquiv Y A (c).U)).symm

set_option hygiene false in
local notation "RHA" c:max => (Equiv.prodAssoc _ _ _).symm.trans (RRA c)

set_option hygiene false in
local notation "HFA" L:max c:max => (((CTY) (((L).U (TTA)).hom))ᴴ.submatrix (RRA c) (CCA c))ᴴ.submatrix id
  (Equiv.prodAssoc _ _ _).symm

set_option hygiene false in
local notation "LtA" c:max => (((CTY) (Y.strandSortG1 A c))ᴴ.submatrix (RRA c) (CCA c))ᴴ.submatrix id
  (Equiv.prodAssoc _ _ _).symm

set_option hygiene false in
local notation "CSc" c:max => Equiv.cast (congrArg (fun l => WTl l) (Y.sortList_rword c).symm)

set_option hygiene false in
local notation "CLA" => Equiv.cast (congrArg (fun l => WTl l) (Y.strandWire_rword A).symm)

variable {c c' : Y.CellSortCode}

/-! ### The projection of a code beside `A` -/

/-- `cellTransport_whiskerRight_reix` at the projection of a code beside the word of the realization list of `A`. -/
theorem strandSortProjT_tr :
    (CTY) ((Y.sortProj c).hom ▷ (TA)) = reix ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj)
        ((AlphY).rword (TA))) ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TA)))
      (openWhiskerRight _ ((CTY) (Y.sortProj c).hom)) :=
  cellTransport_whiskerRight_reix Y (Y.sortProj c).hom (TA) (cellTransport_id_wire Y ((RY).evalTree (TTA)).property)

/-- The coordinates of a code beside `A`, read in the base words of the realization lists. -/
theorem strandRha_eq (c : Y.CellSortCode) :
    RHA c = (Equiv.refl (Fin Y.O.k)).prodCongr (((CSc c).prodCongr (CLA)).trans
      ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TA))).symm) := by
  have hE := wireAppend_cast_equiv Y (Y.sortList_rword c).symm (Y.strandWire_rword A).symm (Y.strandRword_sortL A c)
  rw [← hE]
  rfl

set_option maxHeartbeats 1600000 in
/-- **A map of the words in the wire of two codes beside the word of the realization list of `A`, read on the
coordinates of the codes beside `A`**, is the transport of the map read through the casts, beside `A`. -/
theorem strandWhiskerT_read (f : ((RY).wire (Y.sortList c')).obj ⟶ ((RY).wire (Y.sortList c)).obj) :
    ((CTY) (f ▷ TA)).submatrix (RHA c) (RHA c') =
      openWhiskerRight (BA) (((CTY) f).submatrix (Prod.map id (CSc c)) (Prod.map id (CSc c'))) := by
  have tr := cellTransport_whiskerRight_reix Y f (TA) (cellTransport_id_wire Y ((RY).evalTree (TTA)).property)
  have e1 := (congrArg (fun M => M.submatrix (RHA c) (RHA c')) tr).trans
    ((congrArg₂ (fun r s => Matrix.submatrix (reix ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c')).obj)
        ((AlphY).rword (TA))) ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TA)))
        (openWhiskerRight _ ((CTY) f))) r s)
      (congrArg DFunLike.coe (Y.strandRha_eq A c)) (congrArg DFunLike.coe (Y.strandRha_eq A c'))).trans
      (Matrix.submatrix_submatrix (openWhiskerRight _ ((CTY) f))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj)
          ((AlphY).rword (TA))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c')).obj)
          ((AlphY).rword (TA))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (((CSc c).prodCongr (CLA)).trans
          ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TA))).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (((CSc c').prodCongr (CLA)).trans
          ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c')).obj) ((AlphY).rword (TA))).symm))))
  have hr : ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj)
      ((AlphY).rword (TA)))) ∘ ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (((CSc c).prodCongr (CLA)).trans
        ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TA))).symm)) =
      Prod.map id (Prod.map (CSc c) (CLA)) := by
    funext ⟨a, u, b⟩
    simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq, Equiv.trans_apply,
      Equiv.apply_symm_apply]
  have hs : ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c')).obj)
      ((AlphY).rword (TA)))) ∘ ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (((CSc c').prodCongr (CLA)).trans
        ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c')).obj) ((AlphY).rword (TA))).symm)) =
      Prod.map id (Prod.map (CSc c') (CLA)) := by
    funext ⟨a, u, b⟩
    simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq, Equiv.trans_apply,
      Equiv.apply_symm_apply]
  have e2 := congrArg₂ (fun r s => (openWhiskerRight _ ((CTY) f)).submatrix r s) hr hs
  have e3 := openWhiskerRight_submatrix ((CTY) f) (CSc c) (CSc c') (CLA)
  exact e1.trans (e2.trans e3)

set_option maxHeartbeats 1600000 in
/-- **The transported projection of a code on the word of its realization list beside the word of the realization
list of `A`, read in the coordinates of the code beside `A`, is the transported projection of the code beside `A`.** -/
theorem strandSortProjT_read (c : Y.CellSortCode) :
    ((CTY) ((Y.sortProj c).hom ▷ (TA))).submatrix (RHA c) (RHA c) = openWhiskerRight (BA) ((CTY) c.e) := by
  have w := Y.strandWhiskerT_read A (c := c) (c' := c) (Y.sortProj c).hom
  have h6 := congrArg (fun M => openWhiskerRight (BA)
    (M.submatrix (Prod.map id (CSc c)) (Prod.map id (CSc c)))) (sortProj_tr Y (c := c))
  have h7 : openWhiskerRight (BA)
      ((reix (Equiv.cast (congrArg (fun w : EWY => Fine.wordTy (YB) ((BWY) w))
        ((Y.sortWire_rword c).symm.trans (Y.sortWire_aread c).symm)))
      (Equiv.cast (congrArg (fun w : EWY => Fine.wordTy (YB) ((BWY) w))
        ((Y.sortWire_aread c).trans (Y.sortWire_rword c)).symm)) ((CTY) c.e)).submatrix
        (Prod.map id (CSc c)) (Prod.map id (CSc c))) = openWhiskerRight (BA) ((CTY) c.e) := by
    congr 1
    ext ⟨a, u⟩ ⟨a', u'⟩
    simp [Equiv.cast_apply]
  exact w.trans (h6.trans h7)

set_option maxHeartbeats 1600000 in
/-- **The transported projection of a code on the word of its realization list, conjugated by the realization of its
word, beside `A`, read in the coordinates of the code beside `A`, is the transported endomorphism beside `A`.** -/
theorem strandSortConjT_read (c : Y.CellSortCode) (e : c.U ⟶ c.U) :
    ((CTY) ((Y.sortConjW c e).hom ▷ (TA))).submatrix (RHA c) (RHA c) = openWhiskerRight (BA) ((CTY) e) := by
  have w := Y.strandWhiskerT_read A (c := c) (c' := c) (Y.sortConjW c e).hom
  have h6 := congrArg (fun M => openWhiskerRight (BA)
    (M.submatrix (Prod.map id (CSc c)) (Prod.map id (CSc c)))) (sortConj_tr Y e)
  have h7 : openWhiskerRight (BA)
      ((reix (Equiv.cast (congrArg (fun w : EWY => Fine.wordTy (YB) ((BWY) w))
        ((Y.sortWire_rword c).symm.trans (Y.sortWire_aread c).symm)))
      (Equiv.cast (congrArg (fun w : EWY => Fine.wordTy (YB) ((BWY) w))
        ((Y.sortWire_aread c).trans (Y.sortWire_rword c)).symm)) ((CTY) e)).submatrix
        (Prod.map id (CSc c)) (Prod.map id (CSc c))) = openWhiskerRight (BA) ((CTY) e) := by
    congr 1
    ext ⟨a, u⟩ ⟨a', u'⟩
    simp [Equiv.cast_apply]
  exact w.trans (h6.trans h7)

/-! ### The host cable through `A` on the range of the code -/

/-- **The host cable of a code through the word of the realization list of `A`, after the projection of the code, is
the passage of its lift word after the projection** (Lemma 15.17; `G A = H A`). -/
theorem strandSortG1_lift (L : Y.CellLiftData c) :
    ((Y.sortProj c).hom ▷ (TA)) ≫ Y.strandSortG1 A c = ((Y.sortProj c).hom ▷ (TA)) ≫ (L.U (TTA)).hom :=
  (congrArg ((Y.sortProj c ▷ (RY).evalTree (TTA)).hom ≫ ·) (Y.sortCutCab_conjW c (TTA))).symm.trans
    (congrArg (fun f => f.hom) (sortCut_lift Y L (TTA)))

set_option maxHeartbeats 1600000 in
/-- **The host cable of a code through `A` after its projection, in the coordinates of the code beside `A`**
(Lemma 15.17): the reindexed transported host cable after the transported projection of the code beside `A` is the
reindexed transported passage `L.U` of the lift word after it. -/
theorem strandSortG1_lift_mat (L : Y.CellLiftData c) :
    LtA c * openWhiskerRight (BA) ((CTY) c.e) = HFA L c * openWhiskerRight (BA) ((CTY) c.e) := by
  have k1 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Y.sortProj c).hom ▷ (TA)) (Y.strandSortG1 A c)
  have k2 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Y.sortProj c).hom ▷ (TA)) (L.U (TTA)).hom
  have h := k1.symm.trans ((congrArg (CTY) (Y.strandSortG1_lift A L)).trans k2)
  exact form_mul_of _ _ _ _ _ _ _ h (Y.strandSortProjT_read A c)

set_option maxHeartbeats 1600000 in
/-- **The host cable through `A` after the code projection is the passage of the lift word after it, conjugated by
`α`.** -/
theorem strandHostAt_code_lift (L : Y.CellLiftData c) (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ)
    (hα : αᴴ * α = 1) :
    (ALc α (BA × WuC c)) * LtA c * (ARc α (WuC c × BA)) *
        ((ALc α (WuC c × BA)) * openWhiskerRight (BA) ((CTY) c.e) * (ARc α (WuC c × BA))) =
      (ALc α (BA × WuC c)) * HFA L c * (ARc α (WuC c × BA)) *
        ((ALc α (WuC c × BA)) * openWhiskerRight (BA) ((CTY) c.e) * (ARc α (WuC c × BA))) :=
  conj_mul_conj_of α hα _ _ _ (Y.strandSortG1_lift_mat A L)

set_option maxHeartbeats 1600000 in
/-- **The range of the lift word fixes the projection of the code beside `A`**: `A_Q A = A`. -/
theorem strandRangeAt_self (L : Y.CellLiftData c) (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) (hα : αᴴ * α = 1) :
    ((ALc α (WuC c × BA)) * ((CTY) ((L).Q.hom ▷ TA)).submatrix (RHA c) (RHA c) * (ARc α (WuC c × BA))) *
        ((ALc α (WuC c × BA)) * openWhiskerRight (BA) ((CTY) c.e) * (ARc α (WuC c × BA))) =
      (ALc α (WuC c × BA)) * openWhiskerRight (BA) ((CTY) c.e) * (ARc α (WuC c × BA)) := by
  have hq : (Y.sortProj c).hom ≫ L.Q.hom = (Y.sortProj c).hom := congrArg (fun f => f.hom) L.proj_Q
  have hw : ((Y.sortProj c).hom ▷ TA) ≫ (L.Q.hom ▷ TA) = (Y.sortProj c).hom ▷ TA := by
    rw [← comp_whiskerRight, hq]
  have k := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Y.sortProj c).hom ▷ TA) (L.Q.hom ▷ TA)
  have e : (CTY) (L.Q.hom ▷ TA) * (CTY) ((Y.sortProj c).hom ▷ TA) = (CTY) ((Y.sortProj c).hom ▷ TA) :=
    k.symm.trans (congrArg (CTY) hw)
  have h0 := Matrix.submatrix_mul_equiv ((CTY) (L.Q.hom ▷ TA)) ((CTY) ((Y.sortProj c).hom ▷ TA))
    (RHA c) (RHA c) (RHA c)
  have hr := Y.strandSortProjT_read A c
  have m := (congrArg (HMul.hMul _) hr).symm.trans
    (h0.trans ((congrArg (fun M => M.submatrix (RHA c) (RHA c)) e).trans hr))
  exact (conj_mul2 α hα _ _).symm.trans (congrArg (fun M => (ALc α (WuC c × BA)) * M *
    (ARc α (WuC c × BA))) m)

/-! ### Transport along carried words -/

set_option maxHeartbeats 1600000 in
/-- **The reindexed transported passage of the lift word of a code carried from another code**, beside `A`. -/
theorem strandHostForm_transport (Lg : Y.CellLiftData c) (LJ : Y.CellLiftData c')
    (wo : ((RY).wire (Y.sortList c)).obj ⟶ ((RY).wire (Y.sortList c')).obj)
    (wi : ((RY).wire (Y.sortList c')).obj ⟶ ((RY).wire (Y.sortList c)).obj)
    (h : (LJ.U (TTA)).hom = (wi ▷ TA) ≫ (Lg.U (TTA)).hom ≫ (TA ◁ wo)) :
    HFA LJ c' = ((CTY) (TA ◁ wo)).submatrix (CCA c') (CCA c) * HFA Lg c *
          ((CTY) (wi ▷ TA)).submatrix (RHA c) (RHA c') := by
  have k1 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (wi ▷ TA) ((Lg.U (TTA)).hom ≫ (TA ◁ wo))
  have k2 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Lg.U (TTA)).hom (TA ◁ wo)
  have e := (congrArg (CTY) h).trans (k1.trans (congrArg (· * (CTY) (wi ▷ TA)) k2))
  exact (congrArg (fun M => (Mᴴ.submatrix (RRA c') (CCA c'))ᴴ.submatrix id (Equiv.prodAssoc _ _ _).symm) e).trans
    (form_comp3 _ _ _ _ _ _ _ _ _)

set_option maxHeartbeats 1600000 in
/-- **The carried passage after the conjugation by `α`**, beside `A`. -/
theorem strandHostAt_transport (Lg : Y.CellLiftData c) (LJ : Y.CellLiftData c')
    (wo : ((RY).wire (Y.sortList c)).obj ⟶ ((RY).wire (Y.sortList c')).obj)
    (wi : ((RY).wire (Y.sortList c')).obj ⟶ ((RY).wire (Y.sortList c)).obj)
    (h : (LJ.U (TTA)).hom = (wi ▷ TA) ≫ (Lg.U (TTA)).hom ≫ (TA ◁ wo))
    (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) (hα : αᴴ * α = 1) :
    (ALc α (BA × WuC c')) * HFA LJ c' * (ARc α (WuC c' × BA)) =
      ((ALc α (BA × WuC c')) * ((CTY) (TA ◁ wo)).submatrix (CCA c') (CCA c) *
        (ARc α (BA × WuC c))) * ((ALc α (BA × WuC c)) * HFA Lg c * (ARc α (WuC c × BA))) *
        ((ALc α (WuC c × BA)) * ((CTY) (wi ▷ TA)).submatrix (RHA c) (RHA c') * (ARc α (WuC c' × BA))) :=
  (congrArg (fun M => (ALc α (BA × WuC c')) * M * (ARc α (WuC c' × BA)))
    (Y.strandHostForm_transport A Lg LJ wo wi h)).trans (conj_mul3 α hα _ _ _)

set_option maxHeartbeats 1600000 in
/-- **Carried words fixing the projection of a code fix its transported projection beside `A`**, after the
conjugation by `α`. -/
theorem strandCodeAt_carry
    (wo : ((RY).wire (Y.sortList c)).obj ⟶ ((RY).wire (Y.sortList c')).obj)
    (wi : ((RY).wire (Y.sortList c')).obj ⟶ ((RY).wire (Y.sortList c)).obj)
    (hp : (Y.sortProj c').hom ≫ wi ≫ wo = (Y.sortProj c').hom)
    (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) (hα : αᴴ * α = 1) :
    (ALc α (WuC c' × BA)) * ((CTY) (wo ▷ TA)).submatrix (RHA c') (RHA c) * (ARc α (WuC c × BA)) *
      ((ALc α (WuC c × BA)) * ((CTY) (wi ▷ TA)).submatrix (RHA c) (RHA c') * (ARc α (WuC c' × BA))) *
      ((ALc α (WuC c' × BA)) * openWhiskerRight (BA) ((CTY) c'.e) * (ARc α (WuC c' × BA))) =
    (ALc α (WuC c' × BA)) * openWhiskerRight (BA) ((CTY) c'.e) * (ARc α (WuC c' × BA)) := by
  have hw : ((Y.sortProj c').hom ▷ TA) ≫ (wi ▷ TA) ≫ (wo ▷ TA) = (Y.sortProj c').hom ▷ TA := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, hp]
  have k1 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Y.sortProj c').hom ▷ TA) ((wi ▷ TA) ≫ (wo ▷ TA))
  have k2 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wi ▷ TA) (wo ▷ TA)
  have e := ((congrArg (· * (CTY) ((Y.sortProj c').hom ▷ TA)) k2).symm.trans k1.symm).trans (congrArg (CTY) hw)
  have h0 := sub3_of_eq _ _ _ (RHA c') (RHA c) (RHA c') e
  have hr := Y.strandSortProjT_read A c'
  have h1 := (congrArg (HMul.hMul (_ * _)) hr).symm.trans (h0.trans hr)
  exact (conj_mul3 α hα _ _ _).symm.trans (congrArg (fun M => (ALc α (WuC c' × BA)) * M *
    (ARc α (WuC c' × BA))) h1)

set_option maxHeartbeats 1600000 in
/-- **The carried code range lies in the range of the first code**, beside `A`, after the conjugation by `α`:
`A_Q (W A) = W A`. -/
theorem strandRangeAt_carry
    (wi : ((RY).wire (Y.sortList c')).obj ⟶ ((RY).wire (Y.sortList c)).obj)
    (Qg : ((RY).wire (Y.sortList c)).obj ⟶ ((RY).wire (Y.sortList c)).obj)
    (hq : (Y.sortProj c').hom ≫ wi ≫ Qg = (Y.sortProj c').hom ≫ wi)
    (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) (hα : αᴴ * α = 1) :
    (ALc α (WuC c × BA)) * ((CTY) (Qg ▷ TA)).submatrix (RHA c) (RHA c) * (ARc α (WuC c × BA)) *
        ((ALc α (WuC c × BA)) * ((CTY) (wi ▷ TA)).submatrix (RHA c) (RHA c') * (ARc α (WuC c' × BA)) *
          ((ALc α (WuC c' × BA)) * openWhiskerRight (BA) ((CTY) c'.e) * (ARc α (WuC c' × BA)))) =
      (ALc α (WuC c × BA)) * ((CTY) (wi ▷ TA)).submatrix (RHA c) (RHA c') * (ARc α (WuC c' × BA)) *
          ((ALc α (WuC c' × BA)) * openWhiskerRight (BA) ((CTY) c'.e) * (ARc α (WuC c' × BA))) := by
  have hw : ((Y.sortProj c').hom ▷ TA) ≫ (wi ▷ TA) ≫ (Qg ▷ TA) =
      ((Y.sortProj c').hom ▷ TA) ≫ (wi ▷ TA) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, hq]
  have k1 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Y.sortProj c').hom ▷ TA) ((wi ▷ TA) ≫ (Qg ▷ TA))
  have k2 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wi ▷ TA) (Qg ▷ TA)
  have k3 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Y.sortProj c').hom ▷ TA) (wi ▷ TA)
  have e : (CTY) (Qg ▷ TA) * (CTY) (wi ▷ TA) * (CTY) ((Y.sortProj c').hom ▷ TA) =
      (CTY) (wi ▷ TA) * (CTY) ((Y.sortProj c').hom ▷ TA) :=
    ((congrArg (· * (CTY) ((Y.sortProj c').hom ▷ TA)) k2).symm.trans k1.symm).trans
      ((congrArg (CTY) hw).trans k3)
  have h0 := Matrix.submatrix_mul_equiv ((CTY) (Qg ▷ TA)) ((CTY) (wi ▷ TA)) (RHA c) (RHA c) (RHA c')
  have h0' := Matrix.submatrix_mul_equiv ((CTY) (Qg ▷ TA) * (CTY) (wi ▷ TA))
    ((CTY) ((Y.sortProj c').hom ▷ TA)) (RHA c) (RHA c') (RHA c')
  have h3 := Matrix.submatrix_mul_equiv ((CTY) (wi ▷ TA)) ((CTY) ((Y.sortProj c').hom ▷ TA))
    (RHA c) (RHA c') (RHA c')
  have hr := Y.strandSortProjT_read A c'
  have m := (congrArg (· * _) h0).trans (h0'.trans ((congrArg (fun M => M.submatrix (RHA c) (RHA c')) e).trans
    h3.symm))
  have m2 := (congrArg (HMul.hMul (_ * _)) hr).symm.trans (m.trans (congrArg (HMul.hMul _) hr))
  have c1 := conj_mul3 α hα (((CTY) (Qg ▷ TA)).submatrix (RHA c) (RHA c))
    (((CTY) (wi ▷ TA)).submatrix (RHA c) (RHA c')) (openWhiskerRight (BA) ((CTY) c'.e))
  have c2 := conj_mul2 α hα (((CTY) (wi ▷ TA)).submatrix (RHA c) (RHA c'))
    (openWhiskerRight (BA) ((CTY) c'.e))
  exact (Matrix.mul_assoc _ _ _).symm.trans (c1.symm.trans ((congrArg (fun M => (ALc α (WuC c × BA)) * M *
    (ARc α (WuC c' × BA))) m2).trans c2))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
