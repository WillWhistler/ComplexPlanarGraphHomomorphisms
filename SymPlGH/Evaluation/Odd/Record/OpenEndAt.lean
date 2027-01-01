module

public import SymPlGH.Evaluation.Odd.Record.PhaseWireAction
public import SymPlGH.Evaluation.Odd.Record.PhaseTablesAt
public import SymPlGH.Evaluation.Odd.Record.PhysicalTensor
public import SymPlGH.Evaluation.Odd.Record.Renew

/-!
# The open-end elements of a word over an abstract action

Lemma 15.24 (at a cut, a spanning list of values in the supported neutral space keeping both end indices,
since a bimodule state at every factor could miss a return through a different block; the passage coefficients; the
return to columns; the action chart is faithful).

Over a neutral side `A` with an opened action of moving wires `Wa`:

* `PhaseAction.St K`: the elements of the word `K`, opened maps from the unit into its neutral word;
  `PhaseAction.IsOE K x`: **open-end elements**, left-linear, right-linear for the transported right action and fixed
  by the neutral projection; their values need not commute with the left action, so both end supports stay free.
* `PhaseAction.sTen`: the tensor product of elements; `PhaseComp.sMul C K`: the product of the neutral algebra of the
  word at a member `C`, cut by the member; `PhaseComp.projTen`: `Y ↦ D (Y ⊗ x) D`.
* `PhaseAction.frameAt b t`: the outgoing frame of the letter `b`, the neutral projection of the coordinate value
  `1 ⊗ ε_t`; `PhaseAction.stIn ν g`: the element `g` beside the physical word `ν`.
* `PhaseWire.actO K x`: the action of an element, the opened action without wires; `PhaseWire.sAct K x` its matrix at
  the unit; on actual states it is the action of the state (`PhaseWire.sAct_nmor`).
* `PhaseWire.passCoeff ν a g t`: **the passage coefficients** of the mover `g` of the letter `a` crossing `ν` at the
  outgoing coordinate `t`, the rows `(·, (·, t))` of the matrix of `rpass ν [a] ∘ (g ⋆ 1)` (Lemma 15.24,
  `p(g_k ⊗_R v) = ∑_l Π_{lk}(v) ⊗_R g'_l`).
* `PhaseWire.OpenEndLaws Wa F i`: **the laws of the action on open-end elements at the member `i` of a family**: the
  action is left-linear and right-linear; a product with an actual state of the member acts by composition; the split
  of the action of `y ⊗ g` on a chain composite through the passage coefficients and the outgoing frames
  (Lemma 15.24); the moving word passes the action of an actual state of the receiving word (Lemma 15.24); and the
  action is faithful on the open-end elements cut by the member on a word whose readers it keeps (Lemma 15.24).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseAction

variable {V : VerShared R laws} (A : PhaseAction V)

/-- **The elements of a word**: opened maps from the unit into its neutral word. -/
abbrev St (K : List (Fin V.pieces)) : Type := R.OMap (A.nw []) (A.nw K)

/-- **An open-end element** (Lemma 15.24: values in the supported neutral space keeping both end
indices): left-linear, right-linear for the transported right action, fixed by the neutral projection; its value need
not commute with the left action. -/
def IsOE (K : List (Fin V.pieces)) (x : A.St K) : Prop :=
  R.LeftLinear x ∧ R.OLin laws x ∧ ocomp laws (A.projWord K) x = x

/-- **The tensor product of two elements.** -/
def sTen {K K' : List (Fin V.pieces)} (x : A.St K) (y : A.St K') : A.St (K ++ K') :=
  ocast R (by rw [A.nw_nil]; rfl) (A.nw_append K K').symm (otensor laws x y)

/-- The coordinate value `1 ⊗ e_t` of the free left module of a word of letters. -/
def unitCoord {w : List (Fin R.letters)} (t : WordIdx R.letterDim w) : R.Reg × WordIdx R.letterDim w → L.K :=
  fun q => R.unit q.1 * if q.2 = t then 1 else 0

/-- **The outgoing frame of a letter**: the neutral projection of the coordinate value `1 ⊗ ε_t` (Lemma 15.24, the
passage coefficients: the columns `P ε_l` of the unit-coordinate vectors). -/
def frameAt (b : Fin V.pieces) (t : WordIdx R.letterDim (A.nw [b])) : A.St [b] :=
  ocast R (by rw [A.nw_nil]) rfl (ocomp laws (A.projWord [b])
    (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [b]))
      (unitCoord t)) : R.OMap [] (A.nw [b])))

/-- **The state input** `g ⋆ 1_{T_ν}`: an element of `μ` beside the physical word `ν`. -/
def stIn (ν : List (Fin V.pieces)) {μ : List (Fin V.pieces)} (g : A.St μ) :
    R.OMap (ν.map V.base) (A.nw μ ++ ν.map V.base) :=
  ocast R (by rw [A.nw_nil]; rfl) rfl (otensor laws g (oid laws (ν.map V.base)))

variable {A}

/-- The state tensor product is additive on the left. -/
theorem sTen_add_left {K K' : List (Fin V.pieces)} (x x' : A.St K) (y : A.St K') :
    A.sTen (x + x') y = A.sTen x y + A.sTen x' y := by
  rw [sTen, otensor_add_left, ocast_add]
  rfl

/-- The state tensor product commutes with scalars on the left. -/
theorem sTen_smul_left {K K' : List (Fin V.pieces)} (c : L.K) (x : A.St K) (y : A.St K') :
    A.sTen (c • x) y = c • A.sTen x y := by
  rw [sTen, otensor_smul_left, ocast_smul]
  rfl

/-- The state tensor product is additive on the right. -/
theorem sTen_add_right {K K' : List (Fin V.pieces)} (x : A.St K) (y y' : A.St K') :
    A.sTen x (y + y') = A.sTen x y + A.sTen x y' := by
  rw [sTen, otensor_add_right, ocast_add]
  rfl

/-- The state tensor product commutes with scalars on the right. -/
theorem sTen_smul_right {K K' : List (Fin V.pieces)} (c : L.K) (x : A.St K) (y : A.St K') :
    A.sTen x (c • y) = c • A.sTen x y := by
  rw [sTen, otensor_smul_right, ocast_smul]
  rfl

/-- The unit reading of states is additive. -/
theorem atUnit_add_st {K : List (Fin V.pieces)} (x x' : A.St K) :
    atUnit (R.regAlgebra laws) (x + x') = atUnit (R.regAlgebra laws) x + atUnit (R.regAlgebra laws) x' := by
  ext p q
  simp [atUnit, mul_add, Finset.sum_add_distrib]

/-- The unit reading of states commutes with scalar multiplication. -/
theorem atUnit_smul_st {K : List (Fin V.pieces)} (c : L.K) (x : A.St K) :
    atUnit (R.regAlgebra laws) (c • x) = c • atUnit (R.regAlgebra laws) x := by
  ext p q
  simp only [atUnit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- Open-end elements are closed under addition. -/
theorem isOE_add {K : List (Fin V.pieces)} {x y : A.St K} (hx : A.IsOE K x) (hy : A.IsOE K y) :
    A.IsOE K (x + y) := by
  refine ⟨fun z => ?_, fun z => ?_, ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_add, hx.1 z, hy.1 z]
  · rw [atUnit_add_st, Matrix.mul_add, Matrix.add_mul, hx.2.1 z, hy.2.1 z]
  · rw [ocomp_add_right, hx.2.2, hy.2.2]

/-- Open-end elements are closed under scalar multiplication. -/
theorem isOE_smul {K : List (Fin V.pieces)} (c : L.K) {x : A.St K} (hx : A.IsOE K x) : A.IsOE K (c • x) := by
  refine ⟨fun z => ?_, fun z => ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, hx.1 z]
  · rw [atUnit_smul_st, Matrix.mul_smul, Matrix.smul_mul, hx.2.1 z]
  · rw [ocomp_smul_right, hx.2.2]

/-- Zero is an open-end element. -/
theorem isOE_zero (K : List (Fin V.pieces)) : A.IsOE K 0 := by
  refine ⟨fun z => by simp, fun z => ?_, ?_⟩
  · have h : atUnit (R.regAlgebra laws) (0 : A.St K) = 0 := by ext p q; simp [atUnit]
    rw [h, Matrix.mul_zero, Matrix.zero_mul]
  · have h := ocomp_smul_right (laws := laws) (0 : L.K) (A.projWord K) (0 : A.St K)
    simpa using h

/-- Open-end elements are closed under linear combinations. -/
theorem isOE_sum {K : List (Fin V.pieces)} {ι : Type} (s : Finset ι) (c : ι → L.K) (z : ι → A.St K)
    (hz : ∀ i ∈ s, A.IsOE K (z i)) : A.IsOE K (∑ i ∈ s, c i • z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isOE_zero (A := A) K
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isOE_add (isOE_smul (c i) (hz i (Finset.mem_insert_self i s)))
      (ih fun j hj => hz j (Finset.mem_insert_of_mem hj))

/-- **The tensor product of open-end elements is open-end.** -/
theorem isOE_sTen (hA : A.Laws) {K K' : List (Fin V.pieces)} {x : A.St K} {y : A.St K'} (hx : A.IsOE K x)
    (hy : A.IsOE K' y) : A.IsOE (K ++ K') (A.sTen x y) := by
  refine ⟨leftLinear_ocast _ _ (leftLinear_otensor laws _ _), olin_ocast _ _ (olin_otensor hx.2.1 hy.2.1), ?_⟩
  unfold sTen
  rw [hA.projWord_append K K', ← ocast_ocomp,
    otensor_ocomp laws _ _ _ _ hx.2.1 (hA.obimod_projWord K').2.1, hx.2.2, hy.2.2]

/-- **The outgoing frames are open-end elements.** -/
theorem isOE_frameAt (hA : A.Laws) (b : Fin V.pieces) (t : WordIdx R.letterDim (A.nw [b])) :
    A.IsOE [b] (A.frameAt b t) := by
  have hP := hA.obimod_projWord [b]
  have hE : R.OLin laws (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws
      (wordPassage (R.refPassage laws) (A.nw [b])) (unitCoord t)) : R.OMap [] (A.nw [b])) :=
    olin_leftExtend_state (RightLinVec.rightLin_extend laws _ _)
  refine ⟨leftLinear_ocast _ _ (R.leftLinear_compNode laws hP.1 _), olin_ocast _ _ (olin_ocomp hP.2.2 hE), ?_⟩
  have hu : ([] : List (Fin R.letters)) = A.nw [] := by rw [A.nw_nil]
  have e : ∀ f : R.OMap [] (A.nw [b]), ocast R hu rfl (ocomp laws (A.projWord [b]) f) =
      ocomp laws (A.projWord [b]) (ocast R hu rfl f) := fun f => ocast_ocomp laws hu rfl rfl _ _
  unfold frameAt
  rw [e, ocomp_assoc, hA.projWord_idem]

end PhaseAction

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V}

variable (C : PhaseComp A) in
/-- **The product of two elements of a word at a member**: the product of the neutral algebra of the word, cut by the
member. -/
def sMul (K : List (Fin V.pieces)) (x y : A.St K) : A.St K :=
  ocomp laws (NMor.wordMul C K).1 (A.sTen x y)

variable {C : PhaseComp A}

/-- The state product is additive on the left. -/
theorem sMul_add_left (K : List (Fin V.pieces)) (x x' y : A.St K) :
    C.sMul K (x + x') y = C.sMul K x y + C.sMul K x' y := by
  rw [sMul, PhaseAction.sTen_add_left, ocomp_add_right]
  rfl

/-- The state product commutes with scalars on the left. -/
theorem sMul_smul_left (K : List (Fin V.pieces)) (c : L.K) (x y : A.St K) :
    C.sMul K (c • x) y = c • C.sMul K x y := by
  rw [sMul, PhaseAction.sTen_smul_left, ocomp_smul_right]
  rfl

/-- The state product is additive on the right. -/
theorem sMul_add_right (K : List (Fin V.pieces)) (x y y' : A.St K) :
    C.sMul K x (y + y') = C.sMul K x y + C.sMul K x y' := by
  rw [sMul, PhaseAction.sTen_add_right, ocomp_add_right]
  rfl

/-- The state product commutes with scalars on the right. -/
theorem sMul_smul_right (K : List (Fin V.pieces)) (c : L.K) (x y : A.St K) :
    C.sMul K x (c • y) = c • C.sMul K x y := by
  rw [sMul, PhaseAction.sTen_smul_right, ocomp_smul_right]
  rfl

variable (C) in
/-- **The projected tensor with a letter element**: `Y ↦ D (Y ⊗ x) D` from the elements of `K` to those of `K ++ [b]`,
products at the member. -/
def projTen {K : List (Fin V.pieces)} {b : Fin V.pieces} (D : A.St (K ++ [b])) (x : A.St [b]) :
    A.St K →ₗ[L.K] A.St (K ++ [b]) where
  toFun Y := C.sMul (K ++ [b]) (C.sMul (K ++ [b]) D (A.sTen Y x)) D
  map_add' Y Y' := by rw [PhaseAction.sTen_add_left, sMul_add_right, sMul_add_left]
  map_smul' c Y := by rw [PhaseAction.sTen_smul_left, sMul_smul_right, sMul_smul_left]; rfl

/-- The projected tensor of `x` and `Y` by `D` is `D (Y ⊗ x) D` in the state product. -/
theorem projTen_apply {K : List (Fin V.pieces)} {b : Fin V.pieces} (D : A.St (K ++ [b])) (x : A.St [b])
    (Y : A.St K) : C.projTen D x Y = C.sMul (K ++ [b]) (C.sMul (K ++ [b]) D (A.sTen Y x)) D := rfl

/-- **Actual states are open-end elements.** -/
theorem isOE_nmor (hA : A.Laws) {K : List (Fin V.pieces)} (y : C.NMor [] K) : A.IsOE K y.1 := by
  have hb := C.actual_bimodule y.1 y.2
  exact ⟨hb.1, hb.2.2, (PhaseWire.projWord_comp_actual hA y.2).1⟩

/-- **The product of open-end elements at a member is open-end.** -/
theorem isOE_sMul (hA : A.Laws) (K : List (Fin V.pieces)) {x y : A.St K} (hx : A.IsOE K x) (hy : A.IsOE K y) :
    A.IsOE K (C.sMul K x y) := by
  have hm := C.actual_bimodule _ (NMor.wordMul C K).2
  refine ⟨R.leftLinear_compNode laws hm.1 _, olin_ocomp hm.2.2 (PhaseAction.isOE_sTen hA hx hy).2.1, ?_⟩
  rw [sMul, ocomp_assoc, (PhaseWire.projWord_comp_actual hA (NMor.wordMul C K).2).1]

end PhaseComp

namespace PhaseWire

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A)

/-- **The action of an element of a word**: the opened action without wires. -/
def actO (K : List (Fin V.pieces)) (x : A.St K) : R.OMap (K.map V.base) (K.map V.base) :=
  ocast R (nw_nil_append_map K) (map_append_nw_nil K).symm
    (Wa.wact [] K [] (ocast R rfl (congrArg A.nw (List.append_nil K).symm) x))

/-- The opened action is additive. -/
theorem actO_add (K : List (Fin V.pieces)) (x y : A.St K) : Wa.actO K (x + y) = Wa.actO K x + Wa.actO K y := by
  rw [actO, ocast_add, map_add, ocast_add]
  rfl

/-- The opened action commutes with scalar multiplication. -/
theorem actO_smul (K : List (Fin V.pieces)) (c : L.K) (x : A.St K) : Wa.actO K (c • x) = c • Wa.actO K x := by
  rw [actO, ocast_smul, map_smul, ocast_smul]
  rfl

/-- The action of an element at the unit. -/
abbrev sAct (K : List (Fin V.pieces)) (x : A.St K) :
    Matrix (R.Reg × WordIdx R.letterDim (K.map V.base)) (R.Reg × WordIdx R.letterDim (K.map V.base)) L.K :=
  atUnit (R.regAlgebra laws) (Wa.actO K x)

/-- **The action of the elements of a word at the unit** as a linear map. -/
def sActL (K : List (Fin V.pieces)) :
    A.St K →ₗ[L.K] Matrix (R.Reg × WordIdx R.letterDim (K.map V.base)) (R.Reg × WordIdx R.letterDim (K.map V.base)) L.K
    where
  toFun y := Wa.sAct K y
  map_add' y y' := by
    simp only [sAct]
    rw [actO_add]
    ext p q
    simp [atUnit, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [sAct]
    rw [actO_smul]
    ext p q
    simp only [atUnit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring

/-- The left state action is the state action. -/
theorem sActL_apply (K : List (Fin V.pieces)) (y : A.St K) : Wa.sActL K y = Wa.sAct K y := rfl

/-- **On actual states the action of an element is the action of the state.** -/
theorem actO_nmor (hW : Wa.Laws) {C : PhaseComp A} {K : List (Fin V.pieces)} (y : C.NMor [] K) :
    Wa.actO K y.1 = A.act K y.1 := by
  rw [actO, hW.wact_act K y.1 (C.actual_bimodule y.1 y.2), ocast_ocast]
  rfl

/-- Under the action laws, the state action on a neutral state is its state matrix. -/
theorem sAct_nmor (hW : Wa.Laws) {C : PhaseComp A} {K : List (Fin V.pieces)} (y : C.NMor [] K) :
    Wa.sAct K y.1 = PhaseComp.stateMat K y := by
  simp only [sAct, PhaseComp.stateMat, Wa.actO_nmor hW y]

/-- **The passage coefficients** of the letter `a` with the mover `g` crossing `ν`, at the outgoing coordinate `t`
(Lemma 15.24: `p(g ⊗_R v) = ∑_l Π_l(v) ⊗_R g'_l`): the rows `(·, (·, t))` of the
matrix of `rpass ν [a] ∘ (g ⋆ 1)`. -/
def passCoeff (ν : List (Fin V.pieces)) (a : Fin V.pieces) (g : A.St [a]) (t : WordIdx R.letterDim (A.nw [a])) :
    Matrix (R.Reg × WordIdx R.letterDim (ν.map V.base)) (R.Reg × WordIdx R.letterDim (ν.map V.base)) L.K :=
  (atUnit (R.regAlgebra laws) (ocomp laws (Wa.rpass ν [a]) (A.stIn ν g))).submatrix
    (fun p => (p.1, (appendEquiv R.letterDim (ν.map V.base) (A.nw [a])).symm (p.2, t))) id

/-- **The open-end laws at a member of a family** (Lemma 15.24). -/
structure OpenEndLaws (F : PhaseFamily A) (i : F.ι) : Prop where
  /-- (OE0) The action of an open-end element is left-linear. -/
  leftLinear_actO : ∀ (K : List (Fin V.pieces)) (x : A.St K), A.IsOE K x → R.LeftLinear (Wa.actO K x)
  /-- (OE1) The action of an open-end element is right-linear for the transported right action. -/
  olin_actO : ∀ (K : List (Fin V.pieces)) (x : A.St K), A.IsOE K x → R.OLin laws (Wa.actO K x)
  /-- (OE2) A product with an actual state of the member on the left acts by composition. -/
  actO_mul_left : ∀ (K : List (Fin V.pieces)) (D : (F.F i).NMor [] K) (z : A.St K), A.IsOE K z →
    ocut R (F.F i).comp (Wa.actO K ((F.F i).sMul K D.1 z)) = ocomp laws (A.act K D.1) (Wa.actO K z)
  /-- (OE2′) A product with an actual state of the member on the right acts by composition. -/
  actO_mul_right : ∀ (K : List (Fin V.pieces)) (D : (F.F i).NMor [] K) (z : A.St K), A.IsOE K z →
    ocut R (F.F i).comp (Wa.actO K ((F.F i).sMul K z D.1)) =
      ocut R (F.F i).comp (ocomp laws (Wa.actO K z) (A.act K D.1))
  /-- (OE3) The split: `y ⊗ g` acts on `X₁ ⋆ x₂` as `∑_t (y · N(Π_t X₁)) ⋆ (g'_t · x₂)`, at the member. -/
  split : ∀ (Aw : List (Fin V.pieces)) (b : Fin V.pieces) (y : A.St Aw) (g : A.St [b]), A.IsOE Aw y →
    A.IsOE [b] g → (F.trm i Aw).isSome →
    ∀ (X₁ : Matrix (R.Reg × WordIdx R.letterDim (Aw.map V.base)) (R.Reg × Unit) L.K), R.RightLinVec laws X₁ →
    ∀ (x₂ : R.OMap [] ([b].map V.base)), R.LeftLinear x₂ →
      ocut R (F.F i).comp (ocomp laws (Wa.actO (Aw ++ [b]) (A.sTen y g))
          (ocast R rfl List.map_append.symm
            (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (Aw.map V.base)) x₂))) =
        ocut R (F.F i).comp (∑ t, ocast R rfl List.map_append.symm
          (otensor laws (ocomp laws (Wa.actO Aw y)
              (leftExtend (R.regAlgebra laws) (renew laws (Aw.map V.base) (Wa.passCoeff Aw b g t * X₁)) :
                R.OMap [] (Aw.map V.base)))
            (ocomp laws (Wa.actO [b] (A.frameAt b t)) x₂)))
  /-- (OE4) Receiver naturality: the moving word passes the action of an actual state of the receiving word. -/
  rpass_receiver : ∀ (ν μ : List (Fin V.pieces)) (D : (F.F i).NMor [] ν), (F.trm i ν).isSome →
    ocut R (F.F i).comp (ocomp laws (otensor laws (A.act ν D.1) (oid laws (A.nw μ))) (Wa.rpass ν μ)) =
      ocut R (F.F i).comp (ocomp laws (Wa.rpass ν μ) (otensor laws (oid laws (A.nw μ)) (A.act ν D.1)))
  /-- (OE5) The action is faithful on the open-end elements cut by the member, on a word whose readers it keeps. -/
  faithful : ∀ (U : List (Fin V.pieces)) (y : A.St U), A.IsOE U y → ocut R (F.F i).comp y = y →
    ocut R (F.F i).comp (readerWord laws V.reader U) ≠ 0 →
    (∀ X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K, R.RightLinVec laws X →
      Wa.sAct U y * X = 0) → y = 0

variable {Wa}

/-- **The action of an open-end element keeps right-linear vectors right-linear** (OE1). -/
theorem sAct_rightLinVec {F : PhaseFamily A} {i : F.ι} (hO : Wa.OpenEndLaws F i) (K : List (Fin V.pieces))
    (x : A.St K) (hx : A.IsOE K x) (v : Matrix (R.Reg × WordIdx R.letterDim (K.map V.base)) (R.Reg × Unit) L.K)
    (hv : R.RightLinVec laws v) : R.RightLinVec laws (Wa.sAct K x * v) :=
  RightLin.mul (hO.olin_actO K x hx) hv

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
