module

public import SymPlGH.Evaluation.Odd.Record.LetterPassAt
public import SymPlGH.Evaluation.Odd.Record.NeutralElemLawsAt
public import SymPlGH.Evaluation.Odd.Record.ElemCombStepAt
public import SymPlGH.Evaluation.Odd.Record.CombLaws
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyDuality

/-!
# The element laws of the physical comb from the open-end laws

Lemma 15.24 (the passage coefficients and the return to columns; the action is faithful on the corners).

For an opened action `Wa` with the open-end laws at a member `i` of a family (`PhaseWire.OpenEndLaws`):

* `PhaseWire.actO_ocut`, `PhaseWire.sAct_ocut`: the action of an element commutes with the cut by a central element, so
  an element cut by the member acts with columns cut by it (`PhaseWire.colCut_mul_sAct`); the matrix of an actual state
  absorbs the column cut on its right as well (`PhaseWire.stateMat_mul_colCut`);
* `PhaseWire.sAct_sMul_left`, `PhaseWire.sAct_sMul_right`, `PhaseWire.sAct_projTen`: **the action of a projected tensor
  is the projected action** (OE2, OE2′), the field `proj` of the element laws;
* `PhaseWire.sAct_leaf`: the first letter acts as its letter element, the field `leaf`;
* `PhaseWire.eq_zero_of_cornerEl`: **the action is faithful on corner elements** of a word whose readers the member
  keeps (OE5 and the projected action), the field `faith`;
* `PhaseWire.sAct_sTen_chainOn`: **the split law on chain composites** (OE3 read on matrices), and
  `PhaseWire.sAct_sTen_chainOn_fin` reindexed from the frames of the letter to the members of a letter family whose
  members below the frame count are the frames, with the actions `sXs` and the passage coefficients `sPi` of the family,
  the field `split`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

open VerShared (chainOn_zero_left)
open VerShared (opCoords classAverageOp chainOn)

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) {F : PhaseFamily A}
  {i : F.ι}

/-! ## Cuts -/

/-- **The action of an element commutes with the cut by a central element.** -/
theorem actO_ocut (hW : Wa.Laws) (K : List (Fin V.pieces)) (x : A.St K) {c : R.Reg → L.K} (hc : R.IsCentral c) :
    Wa.actO K (ocut R c x) = ocut R c (Wa.actO K x) := by
  unfold actO
  rw [← ocut_ocast, hW.wact_ocut [] K [] hc, ocut_ocast]

/-- The action of a cut element is the action with its columns cut. -/
theorem sAct_ocut (hW : Wa.Laws) (K : List (Fin V.pieces)) (x : A.St K) {c : R.Reg → L.K} (hc : R.IsCentral c) :
    Wa.sAct K (ocut R c x) = colCut R c (K.map V.base) * Wa.sAct K x := by
  unfold sAct
  rw [actO_ocut Wa hW K x hc, atUnit_ocut]

/-- **The matrix of an actual state absorbs the column cut on its right.** -/
theorem stateMat_mul_colCut (hA : A.Laws) {C : PhaseComp A} {U : List (Fin V.pieces)} (D : C.NMor [] U) :
    PhaseComp.stateMat U D * colCut R C.comp (U.map V.base) = PhaseComp.stateMat U D := by
  have hb := hA.obimod_act U D.1 (C.actual_bimodule _ D.2)
  have h : A.act U D.1 = ocut R C.comp (A.act U D.1) := by
    rw [← hA.act_ocut U C.comp_central, C.actual_cut _ _ _ D.2]
  have e : colCut R C.comp (U.map V.base) = atUnit (R.regAlgebra laws) (ocut R C.comp (oid laws (U.map V.base))) := by
    rw [atUnit_ocut, atUnit_oid_one, Matrix.mul_one]
  show atUnit (R.regAlgebra laws) (A.act U D.1) * colCut R C.comp (U.map V.base) =
    atUnit (R.regAlgebra laws) (A.act U D.1)
  rw [e, ← atUnit_compNode, ← ocomp, ocomp_ocut_right laws C.comp_central _ _ hb.1 hb.2.1, ocomp_oid_right, ← h]

/-! ## Products with actual states -/

/-- **A product with an actual state on the left acts by composition** (OE2). -/
theorem sAct_sMul_left (hW : Wa.Laws) (hO : Wa.OpenEndLaws F i) {K : List (Fin V.pieces)} (D : (F.F i).NMor [] K)
    {z : A.St K} (hz : A.IsOE K z) :
    Wa.sAct K ((F.F i).sMul K D.1 z) = PhaseComp.stateMat K D * Wa.sAct K z := by
  have h := hO.actO_mul_left K D z hz
  rw [← actO_ocut Wa hW _ _ (F.F i).comp_central, ocut_sMul] at h
  unfold sAct
  rw [h, ocomp, atUnit_compNode]

/-- **A product with an actual state on the right acts by composition**, with columns cut by the member (OE2′). -/
theorem sAct_sMul_right (hW : Wa.Laws) (hO : Wa.OpenEndLaws F i) {K : List (Fin V.pieces)} (D : (F.F i).NMor [] K)
    {z : A.St K} (hz : A.IsOE K z) :
    Wa.sAct K ((F.F i).sMul K z D.1) =
      colCut R (F.F i).comp (K.map V.base) * Wa.sAct K z * PhaseComp.stateMat K D := by
  have h := hO.actO_mul_right K D z hz
  rw [← actO_ocut Wa hW _ _ (F.F i).comp_central, ocut_sMul] at h
  unfold sAct
  rw [h, atUnit_ocut, ocomp, atUnit_compNode, Matrix.mul_assoc]

/-- **The action of a projected tensor is the projected action** (Section 15): `act (D (y ⊗ x) D) =
D act (y ⊗ x) D`. -/
theorem sAct_projTen (hA : A.Laws) (hW : Wa.Laws) (hO : Wa.OpenEndLaws F i) {K : List (Fin V.pieces)}
    {b : Fin V.pieces} (D : (F.F i).NMor [] (K ++ [b])) {x : A.St [b]} (hx : A.IsOE [b] x) {y : A.St K}
    (hy : A.IsOE K y) :
    Wa.sAct (K ++ [b]) ((F.F i).projTen D.1 x y) =
      PhaseComp.stateMat (K ++ [b]) D * Wa.sAct (K ++ [b]) (A.sTen y x) * PhaseComp.stateMat (K ++ [b]) D := by
  have hT := PhaseAction.isOE_sTen hA hy hx
  have hZ := PhaseComp.isOE_sMul (C := F.F i) hA _ (PhaseComp.isOE_nmor hA D) hT
  rw [PhaseComp.projTen_apply, sAct_sMul_right Wa hW hO D hZ, sAct_sMul_left Wa hW hO D hT, ← Matrix.mul_assoc,
    colCut_stateMat hA D]

/-- **The first letter of a comb acts as its letter element** (Section 15): the tensor of the identity of the empty word
with a letter element is the letter element cut by the member, whose action the corner absorbs. -/
theorem sAct_leaf (hA : A.Laws) (hW : Wa.Laws) {C : PhaseComp A} {b : Fin V.pieces} (D₀ : C.NMor [] [])
    (hD₀ : D₀ = PhaseComp.NMor.id C []) (D : C.NMor [] [b]) {x : A.St [b]} (hx : A.IsOE [b] x) :
    PhaseComp.stateMat [b] D * Wa.sAct [b] (A.sTen D₀.1 x) * PhaseComp.stateMat [b] D =
      PhaseComp.stateMat [b] D * Wa.sAct [b] x * PhaseComp.stateMat [b] D := by
  subst hD₀
  have e : A.sTen (PhaseComp.NMor.id C []).1 x = ocut R C.comp x := PhaseComp.sTen_id_nil hA x hx.1
  rw [show Wa.sAct [b] (A.sTen (PhaseComp.NMor.id C []).1 x) = Wa.sAct [b] (ocut R C.comp x) from congrArg _ e,
    sAct_ocut Wa hW [b] x C.comp_central, ← Matrix.mul_assoc (PhaseComp.stateMat [b] D), stateMat_mul_colCut hA D]

/-! ## Faithfulness on the corners -/

/-- **The action is faithful on corner elements** (Lemma 15.24; OE5): on a word whose readers the member
keeps, a corner element of the class corner killing every right-linear vector fixed by the corner is zero, since its
action is the projected action. -/
theorem eq_zero_of_cornerEl (hA : A.Laws) (hW : Wa.Laws) (hO : Wa.OpenEndLaws F i) (hAL : (F.F i).ActionLaws)
    {U : List (Fin V.pieces)} (hU : (F.F i).LiveWord U) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : (F.F i).NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) (y : A.St U)
    (hg : ocut R (F.F i).comp (readerWord laws V.reader U) ≠ 0) (hy : (F.F i).CornerEl U D.1 y)
    (h0 : ∀ X, R.RightLinVec laws X → PhaseComp.stateMat U D * X = X → Wa.sAct U y * X = 0) : y = 0 := by
  have hyc : ocut R (F.F i).comp y = y := by
    rw [← hy.2]
    exact ocut_sMul _ _ _
  have hDy := PhaseComp.isOE_sMul (C := F.F i) hA _ (PhaseComp.isOE_nmor hA D) hy.1
  have e : Wa.sAct U y = PhaseComp.stateMat U D * Wa.sAct U y * PhaseComp.stateMat U D := by
    conv_lhs => rw [← hy.2]
    rw [sAct_sMul_right Wa hW hO D hDy, sAct_sMul_left Wa hW hO D hy.1, ← Matrix.mul_assoc, colCut_stateMat hA D]
  have hidem := PhaseComp.stateMat_corner_idem hAL hU cls hcls D hD
  have hSr := (hA.obimod_act U D.1 ((F.F i).actual_bimodule _ D.2)).2.2
  refine hO.faithful U y hy.1 hyc hg fun X hX => ?_
  have hX' : R.RightLinVec laws (PhaseComp.stateMat U D * X) := RightLin.mul hSr hX
  have hfix : PhaseComp.stateMat U D * (PhaseComp.stateMat U D * X) = PhaseComp.stateMat U D * X := by
    rw [← Matrix.mul_assoc, hidem]
  rw [e, Matrix.mul_assoc, Matrix.mul_assoc, h0 _ hX' hfix, Matrix.mul_zero]

/-! ## The split law on chain composites -/

/-- **The split law on chain composites** (Lemma 15.24, the passage coefficients; OE3 read on
matrices): for an open-end element `y` of a word `Aw` transported from the member and cut by it, an open-end letter
element `g` of `b` and a right-linear column `X₁`, `act (y ⊗ g) (X₁ ⋆ X₂) = ∑_t (act y N(Π_t X₁)) ⋆ (act g'_t X₂)`. -/
theorem sAct_sTen_chainOn (hA : A.Laws) (hW : Wa.Laws) (hO : Wa.OpenEndLaws F i) {Aw : List (Fin V.pieces)}
    {b : Fin V.pieces} (htr : (F.trm i Aw).isSome) {y : A.St Aw} (hy : A.IsOE Aw y)
    (hyc : ocut R (F.F i).comp y = y) {g : A.St [b]} (hg : A.IsOE [b] g)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (Aw.map V.base)) (R.Reg × Unit) L.K) (h₁ : R.RightLinVec laws X₁)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × Unit) L.K) :
    Wa.sAct (Aw ++ [b]) (A.sTen y g) * chainOn Aw [b] X₁ X₂ =
      ∑ t, chainOn Aw [b] (Wa.sAct Aw y * renew laws (Aw.map V.base) (Wa.passCoeff Aw b g t * X₁))
        (Wa.sAct [b] (A.frameAt b t) * X₂) := by
  have hc := (F.F i).comp_central
  have hcomp : ∀ {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v),
      atUnit (R.regAlgebra laws) (ocomp laws g f) = atUnit (R.regAlgebra laws) g * atUnit (R.regAlgebra laws) f :=
    fun g f => atUnit_compNode _ g f
  have hX : ∀ (Z₁ : Matrix (R.Reg × WordIdx R.letterDim (Aw.map V.base)) (R.Reg × Unit) L.K)
      (Z₂ : Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × Unit) L.K),
      atUnit (R.regAlgebra laws) (ocast R rfl List.map_append.symm
        (otensor laws (leftExtend (R.regAlgebra laws) Z₁ : R.OMap [] (Aw.map V.base))
          (leftExtend (R.regAlgebra laws) Z₂ : R.OMap [] ([b].map V.base)))) = chainOn Aw [b] Z₁ Z₂ := by
    intro Z₁ Z₂
    rw [atUnit_ocast_right, ← chainComp_eq_atUnit]
    rfl
  -- the tensor with the letter element is cut by the member
  have hTc : ocut R (F.F i).comp (A.sTen y g) = A.sTen y g := by
    conv_rhs => rw [← hyc]
    unfold PhaseAction.sTen
    rw [otensor_ocut_left laws hc, ocut_ocast]
  have key := hO.split Aw b y g hy hg htr X₁ h₁ (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] ([b].map V.base))
    (R.leftLinear_leftExtend laws X₂)
  rw [ocut_ocomp, ← actO_ocut Wa hW _ _ hc, hTc, ocut_sum] at key
  simp only [ocut_ocast, ← otensor_ocut_left laws hc, ocut_ocomp, ← actO_ocut Wa hW _ _ hc, hyc] at key
  have key' := congrArg (atUnit (R.regAlgebra laws)) key
  rw [hcomp, hX, atUnit_sum] at key'
  refine key'.trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [ocomp_leftExtend_state _ (hO.leftLinear_actO Aw y hy),
    ocomp_leftExtend_state _ (hO.leftLinear_actO [b] _ (PhaseAction.isOE_frameAt hA b t)), hX]

/-- **The split law over a letter family** (the field `split` of the element laws): when the members of the family
below the frame count are the frames and the family is at least as large as the frame count of every letter, the action
of `y ⊗ x_g` on `X₁ ⋆ X₂` splits over the members of the family, through the passage coefficients `sPi` and the
actions `sXs` of the family. -/
theorem sAct_sTen_chainOn_fin (hA : A.Laws) (hW : Wa.Laws) (hO : Wa.OpenEndLaws F i) {d : ℕ}
    (xs : (b : Fin V.pieces) → ℕ → A.St [b])
    (hframe : ∀ b (k : Fin d) t, PhaseComp.frameIdx A d b k = some t → xs b k = A.frameAt b t)
    (hd : ∀ b, PhaseComp.nwFrameCount A b ≤ d) {Aw : List (Fin V.pieces)} {b : Fin V.pieces}
    (htr : (F.trm i Aw).isSome) {y : A.St Aw} (hy : A.IsOE Aw y) (hyc : ocut R (F.F i).comp y = y) (g : Fin d)
    (hg : A.IsOE [b] (xs b g)) (X₁ : Matrix (R.Reg × WordIdx R.letterDim (Aw.map V.base)) (R.Reg × Unit) L.K)
    (h₁ : R.RightLinVec laws X₁) (X₂ : Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × Unit) L.K) :
    Wa.sAct (Aw ++ [b]) (A.sTen y (xs b g)) * chainOn Aw [b] X₁ X₂ =
      ∑ k', chainOn Aw [b] (Wa.sAct Aw y * renew laws (Aw.map V.base) (Wa.sPi xs Aw b k' g * X₁))
        (Wa.sXs xs b k' * X₂) := by
  rw [sAct_sTen_chainOn Wa hA hW hO htr hy hyc hg X₁ h₁ X₂]
  symm
  refine PhaseComp.sum_fin_eq_sum_frameIdx b (hd b) _ _ (fun k' t hk => ?_) (fun k' hk => ?_)
  · simp only [sPi, sXs, hk]
    rw [hframe b k' t hk]
  · simp only [sPi, hk]
    rw [Matrix.zero_mul, PhaseComp.renew_zero', Matrix.mul_zero, chainOn_zero_left]

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
