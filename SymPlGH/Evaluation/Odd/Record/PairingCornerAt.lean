module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerChartAt
public import SymPlGH.Evaluation.Odd.Record.PairingCorner
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTestsAt

/-!
# The pairing chart of Lemma 15.24 on the corner of a word, at a member

Lemma 15.24 (on a physical word `D_I T_I` is used, with a basis made of projected ambient basis vectors; for a
compressed basis matrix `B`, an operator stored by matrix elements `F = B^*TB` has action matrix `G⁻¹F`).

At a member `C` of the phase calculation over an abstract action, operators of the physical word are read at the
unit (`atUnitLin`); the corner projection acts by `𝔇 = atUnit (act D)`.

* `PhaseComp.cornerTablesAtL_of_pairing`: **the matrix elements against two families spanning the rows and the
  columns of `𝔇` are a chart of the corner tables**, as soon as the operators of the corner are fixed by `𝔇` on both
  sides and determined by their matrix at the unit.
* `PhaseComp.cornerAction_pairing`: on a word of read pieces whose readers are not cut to zero, both facts hold for
  the actions of the span of the corner states, from the product law, faithfulness, the actions being bimodule maps
  and the idempotence of the corner projection.
* `PhaseComp.cornerBlockComponent_pairing`: **the block components are left-linear and fixed by the corner
  projection** (Section 15), on a word of read pieces.
* `PhaseComp.cornerTablesAtL_of_pairing_actions`: the corner tables in the pairing chart for members that are corner
  states and block components that are left-linear and fixed by the corner projection.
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

namespace PhaseComp

open VerShared (opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {P : PhaseRecipe R laws}

/-- **The corner tables in the pairing chart** at the member (Lemma 15.24): matrix elements against row and column
families spanning the rows and columns of a projection `Pm` determine the corner tables, when the operators of the
span of the member actions and block components and the actions of the span of the corner states are fixed by `Pm`
on both sides and determined by their matrix at the unit. -/
theorem cornerTablesAtL_of_pairing (Rz : C.Realization P) (U : List (Fin V.pieces)) (D : C.NMor [] U)
    (ms : List (R.OMap (A.nw []) (A.nw U))) (Pst Qst : R.OMap (A.nw []) (A.nw U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base))
    (Pm : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K)
    {n₁ n₂ : ℕ} (c : Fin n₁ → R.Reg × WordIdx R.letterDim (U.map V.base) → L.K)
    (b : Fin n₂ → R.Reg × WordIdx R.letterDim (U.map V.base) → L.K)
    (hc : ∀ x, Pm x ∈ Submodule.span L.K (Set.range c))
    (hb : ∀ y, (fun v => Pm v y) ∈ Submodule.span L.K (Set.range b))
    (hS : ∀ X ∈ Submodule.span L.K (Set.range (fun j : Fin ms.length => A.act U ms[j]) ∪ Set.range Ms),
      Pm * atUnitLin laws _ X * Pm = atUnitLin laws _ X ∧ (atUnitLin laws _ X = 0 → X = 0))
    (hC : ∀ f ∈ Submodule.span L.K {f | CornerState Rz U D f},
      Pm * atUnitLin laws _ (A.act U f) * Pm = atUnitLin laws _ (A.act U f) ∧
        (atUnitLin laws _ (A.act U f) = 0 → f = 0)) :
    CornerTablesAtL Rz U D ms Pst Qst Ms
      (let φ := (Phase.pairingChart c b).comp (atUnitLin laws (U.map V.base))
      ((List.ofFn fun e : Fin (n₁ * n₂) => List.ofFn fun j : Fin ms.length => P.ι (φ (A.act U ms[j]) e),
        List.ofFn fun e : Fin (n₁ * n₂) => List.ofFn fun α => P.ι (φ (Ms α) e)),
      (List.ofFn fun e => P.ι (φ (A.act U Pst) e), List.ofFn fun e => P.ι (φ (A.act U Qst) e)))) :=
  cornerTablesAtL_of_chart Rz U D ms Pst Qst Ms _
    (fun X hX hφ => (hS X hX).2 (Phase.pairing_injective Pm _ c b hc hb (hS X hX).1
      (Phase.pairingChart_eq_zero hφ)))
    (fun f hf hφ => (hC f hf).2 (Phase.pairing_injective Pm _ c b hc hb (hC f hf).1
      (Phase.pairingChart_eq_zero hφ)))

/-- **The actions of the corner states are fixed by the corner projection and determined at the unit** at the member
(Lemma 15.24, with the product law, faithfulness and the left-linearity of actions), on a word of read pieces whose
readers are not cut to zero. -/
theorem cornerAction_pairing (hA : A.Laws) (hAL : C.ActionLaws) (Rz : C.Realization P) {U : List (Fin V.pieces)}
    (hU : C.LiveWord U) (hR : ocut R C.comp (readerWord laws V.reader U) ≠ 0) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (Dst : C.NMor [] U) (hD : Dst.ω = opCoords U (V.classAverageOp U cls)) :
    ∀ f ∈ Submodule.span L.K {f | CornerState Rz U Dst f},
      atUnitLin laws _ (A.act U Dst.1) * atUnitLin laws _ (A.act U f) * atUnitLin laws _ (A.act U Dst.1) =
          atUnitLin laws _ (A.act U f) ∧
        (atUnitLin laws _ (A.act U f) = 0 → f = 0) := by
  set Pm := atUnitLin laws _ (A.act U Dst.1) with hPm
  have hmul : ∀ p q : C.NMor [] U, atUnitLin laws _ (A.act U (wordProd p q).1) =
      atUnitLin laws _ (A.act U p.1) * atUnitLin laws _ (A.act U q.1) := by
    intro p q
    rw [hAL.act_wordProd U p q, atUnitLin_ocomp]
  have hidem : Pm * Pm = Pm := by
    rw [hPm, ← hmul, wordProd_corner_self hU cls hcls Dst hD]
  -- the corner property is linear, so it holds on the span
  let T := (atUnitLin laws (U.map V.base)).comp (A.act U)
  let W : Submodule L.K (R.OMap (A.nw []) (A.nw U)) :=
    { carrier := {f | Pm * T f * Pm = T f}
      add_mem' := fun {f g} hf hg => by
        change Pm * T (f + g) * Pm = T (f + g)
        have hf' : Pm * T f * Pm = T f := hf
        have hg' : Pm * T g * Pm = T g := hg
        rw [map_add, Matrix.mul_add, Matrix.add_mul, hf', hg']
      zero_mem' := by
        change Pm * T 0 * Pm = T 0
        rw [map_zero, Matrix.mul_zero, Matrix.zero_mul]
      smul_mem' := fun a f hf => by
        change Pm * T (a • f) * Pm = T (a • f)
        have hf' : Pm * T f * Pm = T f := hf
        rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, hf'] }
  have hspan : Submodule.span L.K {f | CornerState Rz U Dst f} ≤ W := by
    rw [Submodule.span_le]
    rintro f ⟨-, g, rfl, hg⟩
    change Pm * atUnitLin laws _ (A.act U g.1) * Pm = atUnitLin laws _ (A.act U g.1)
    rw [← hg, cornerCut, hmul, hmul]
    calc Pm * (Pm * atUnitLin laws _ (A.act U g.1) * Pm) * Pm
        = (Pm * Pm) * atUnitLin laws _ (A.act U g.1) * (Pm * Pm) := by
          simp only [Matrix.mul_assoc]
      _ = Pm * atUnitLin laws _ (A.act U g.1) * Pm := by rw [hidem]
  have hdom : Submodule.span L.K {f | CornerState Rz U Dst f} ≤ Rz.dom [] U := by
    rw [Submodule.span_le]
    rintro f ⟨hf, -⟩
    exact hf
  intro f hf
  refine ⟨hspan hf, fun h0 => ?_⟩
  have hact : f ∈ C.actual [] U := Rz.dom_le _ _ (hdom hf)
  have hll := (hA.obimod_act U f (C.actual_bimodule f hact)).1
  have h1 := R.eq_leftExtend_atUnit laws hll
  have h2 : A.act U f = 0 := by
    rw [h1]
    change leftExtend (R.regAlgebra laws) (atUnitLin laws _ (A.act U f)) = 0
    rw [h0]
    ext p q
    simp [leftExtend]
  exact hAL.act_faithful U ⟨f, hact⟩ hR h2

/-- **The block components are left-linear and fixed by the corner projection** at the member (Lemma 15.24): a cut by
a central element of a map `act D ∘ Y ∘ act D` passes `act D` (`ocomp_ocut_right`, the action being a bimodule
map), on a word of read pieces. -/
theorem cornerBlockComponent_pairing (hA : A.Laws) (hAL : C.ActionLaws) (x : ShapedInput R)
    (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) (hlive : C.LiveWord U) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (Dst : C.NMor [] U) (hD : Dst.ω = opCoords U (V.classAverageOp U cls)) {z : R.Reg → L.K} (hz : R.IsCentral z) :
    R.LeftLinear (C.cornerBlockComponent x U hU Dst z) ∧
      atUnitLin laws _ (A.act U Dst.1) * atUnitLin laws _ (C.cornerBlockComponent x U hU Dst z) *
          atUnitLin laws _ (A.act U Dst.1) = atUnitLin laws _ (C.cornerBlockComponent x U hU Dst z) := by
  have hb := hA.obimod_act U Dst.1 (C.actual_bimodule Dst.1 Dst.2)
  set Ad := A.act U Dst.1
  set Y := ocomp laws (ocomp laws (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels))
      (ocomp laws (ocast R hU.symm rfl (termOf R laws x.caps x.capLabels))
        (pieceProj laws V.reader C.comp U))) Ad
  have hMs : C.cornerBlockComponent x U hU Dst z = ocomp laws Ad (ocut R z Y) :=
    (ocomp_ocut_right laws hz Ad Y hb.1 hb.2.1).symm
  have hidem : atUnitLin laws _ Ad * atUnitLin laws _ Ad = atUnitLin laws _ Ad := by
    rw [← atUnitLin_ocomp, ← hAL.act_wordProd U Dst Dst, wordProd_corner_self hlive cls hcls Dst hD]
  refine ⟨?_, ?_⟩
  · rw [hMs]
    exact R.leftLinear_compNode laws hb.1 _
  · rw [hMs, atUnitLin_ocomp]
    change _ * (_ * atUnit (R.regAlgebra laws) (ocut R z Y)) * _ = _ * atUnit (R.regAlgebra laws) (ocut R z Y)
    rw [atUnit_ocut]
    change atUnitLin laws _ Ad * (atUnitLin laws _ Ad * (_ * atUnitLin laws _ (ocomp laws _ Ad))) *
        atUnitLin laws _ Ad = atUnitLin laws _ Ad * (_ * atUnitLin laws _ (ocomp laws _ Ad))
    rw [atUnitLin_ocomp]
    simp only [Matrix.mul_assoc]
    rw [hidem, ← Matrix.mul_assoc (atUnitLin laws _ Ad) (atUnitLin laws _ Ad), hidem]

/-- **The corner tables in the pairing chart** at the member (Lemma 15.24, with the product law and faithfulness), on
a word of read pieces whose readers are not cut to zero: for row and column families spanning the rows and columns of
the corner projection read at the unit, members that are corner states and block components that are left-linear and
fixed by the corner projection. -/
theorem cornerTablesAtL_of_pairing_actions (hA : A.Laws) (hAL : C.ActionLaws) (Rz : C.Realization P)
    {U : List (Fin V.pieces)} (hU : C.LiveWord U) (hR : ocut R C.comp (readerWord laws V.reader U) ≠ 0) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (Dst : C.NMor [] U) (hD : Dst.ω = opCoords U (V.classAverageOp U cls)) (ms : List (R.OMap (A.nw []) (A.nw U)))
    (hms : ∀ m ∈ ms, CornerState Rz U Dst m) (Pst Qst : R.OMap (A.nw []) (A.nw U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base))
    (hMs : ∀ α, R.LeftLinear (Ms α) ∧
      atUnitLin laws _ (A.act U Dst.1) * atUnitLin laws _ (Ms α) * atUnitLin laws _ (A.act U Dst.1) =
        atUnitLin laws _ (Ms α))
    {n₁ n₂ : ℕ} (c : Fin n₁ → R.Reg × WordIdx R.letterDim (U.map V.base) → L.K)
    (b : Fin n₂ → R.Reg × WordIdx R.letterDim (U.map V.base) → L.K)
    (hc : ∀ x, atUnitLin laws _ (A.act U Dst.1) x ∈ Submodule.span L.K (Set.range c))
    (hb : ∀ y, (fun v => atUnitLin laws _ (A.act U Dst.1) v y) ∈ Submodule.span L.K (Set.range b)) :
    CornerTablesAtL Rz U Dst ms Pst Qst Ms
      (let φ := (Phase.pairingChart c b).comp (atUnitLin laws (U.map V.base))
      ((List.ofFn fun e : Fin (n₁ * n₂) => List.ofFn fun j : Fin ms.length => P.ι (φ (A.act U ms[j]) e),
        List.ofFn fun e : Fin (n₁ * n₂) => List.ofFn fun α => P.ι (φ (Ms α) e)),
      (List.ofFn fun e => P.ι (φ (A.act U Pst) e), List.ofFn fun e => P.ι (φ (A.act U Qst) e)))) := by
  set Pm := atUnitLin laws _ (A.act U Dst.1)
  have hC := cornerAction_pairing hA hAL Rz hU hR cls hcls Dst hD
  refine cornerTablesAtL_of_pairing Rz U Dst ms Pst Qst Ms Pm c b hc hb ?_ hC
  -- the generators of the span are fixed by the corner projection and left-linear
  have hgen : ∀ X ∈ Set.range (fun j : Fin ms.length => A.act U ms[j]) ∪ Set.range Ms,
      (Pm * atUnitLin laws _ X * Pm = atUnitLin laws _ X) ∧ R.LeftLinear X := by
    rintro X (⟨j, rfl⟩ | ⟨α, rfl⟩)
    · have hcs := hms _ (List.getElem_mem j.2)
      refine ⟨(hC _ (Submodule.subset_span hcs)).1, ?_⟩
      exact (hA.obimod_act U _ (C.actual_bimodule _ (Rz.dom_le _ _ hcs.1))).1
    · exact ⟨(hMs α).2, (hMs α).1⟩
  let W : Submodule L.K (R.OMap (U.map V.base) (U.map V.base)) :=
    { carrier := {X | Pm * atUnitLin laws _ X * Pm = atUnitLin laws _ X}
      add_mem' := fun {X Y} hX hY => by
        change Pm * atUnitLin laws _ (X + Y) * Pm = atUnitLin laws _ (X + Y)
        have hX' : Pm * atUnitLin laws _ X * Pm = atUnitLin laws _ X := hX
        have hY' : Pm * atUnitLin laws _ Y * Pm = atUnitLin laws _ Y := hY
        rw [map_add, Matrix.mul_add, Matrix.add_mul, hX', hY']
      zero_mem' := by
        change Pm * atUnitLin laws _ 0 * Pm = atUnitLin laws _ 0
        rw [map_zero, Matrix.mul_zero, Matrix.zero_mul]
      smul_mem' := fun a X hX => by
        change Pm * atUnitLin laws _ (a • X) * Pm = atUnitLin laws _ (a • X)
        have hX' : Pm * atUnitLin laws _ X * Pm = atUnitLin laws _ X := hX
        rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, hX'] }
  have hW : Submodule.span L.K (Set.range (fun j : Fin ms.length => A.act U ms[j]) ∪ Set.range Ms) ≤ W :=
    Submodule.span_le.mpr fun X hX => (hgen X hX).1
  have hL : Submodule.span L.K (Set.range (fun j : Fin ms.length => A.act U ms[j]) ∪ Set.range Ms) ≤
      leftLinearSub R (U.map V.base) (U.map V.base) :=
    Submodule.span_le.mpr fun X hX => (hgen X hX).2
  intro X hX
  refine ⟨hW hX, fun h0 => ?_⟩
  have h1 := R.eq_leftExtend_atUnit laws (hL hX)
  rw [h1]
  change leftExtend (R.regAlgebra laws) (atUnitLin laws _ X) = 0
  rw [h0]
  ext p q
  simp [leftExtend]

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
