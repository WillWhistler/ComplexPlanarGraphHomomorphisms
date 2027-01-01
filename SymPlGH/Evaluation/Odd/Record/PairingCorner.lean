module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerChart
public import SymPlGH.Evaluation.Odd.Phase.PairingChart
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCalculus
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.StepFourRecord

/-!
# The pairing chart of Lemma 15.24 on the corner of a word

Lemma 15.24 (on a physical word `D_I T_I` is used, with a basis made of projected ambient basis vectors; for a
compressed basis matrix `B`, an operator stored by matrix elements `F = B^*TB` has action matrix `G⁻¹F`).

Operators of the physical word are read at the unit (`atUnitLin`, the matrix of an opened map on
`R ⊗ F(T)` at `1 ⊗ ·`); composition is the matrix product (`atUnit_compNode`). The corner projection acts by
`𝔇 = atUnit (act D)`.

* `cornerTablesAtL_of_pairing`: **the matrix elements against two families spanning the rows and the
  columns of `𝔇` are a chart of the corner tables**, as soon as the operators of the corner are fixed by
  `𝔇` on both sides and determined by their matrix at the unit.
* `cornerAction_pairing`: for the actions of the span of the corner states both facts hold, from the product law
  (the product of states acts by composition), faithfulness of the action, the actions being bimodule maps, and the
  idempotence of the corner projection (`classAverageOp_idem`); the product law, faithfulness and the bimodule
  property are hypotheses on the word.
* `cornerTablesAtL_of_pairing_actions`: the corner tables in the pairing chart, given only the two facts for the
  block components.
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
  {V : VerificationData R laws} {P : PhaseRecipe R laws}

variable (laws) in
/-- **An operator of a word read at the unit**, as a linear map. -/
def atUnitLin (w : List (Fin R.letters)) :
    R.OMap w w →ₗ[L.K] Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K where
  toFun := atUnit (R.regAlgebra laws)
  map_add' X Y := by
    ext p q
    simp only [atUnit, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a X := by
    ext p q
    simp only [atUnit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The corner tables in the pairing chart** (Section 15): matrix elements against row and column families
spanning the rows and columns of a projection `Pm` determine the corner tables, when the operators of the
span of the member actions and block components and the actions of the span of the corner states are fixed
by `Pm` on both sides and determined by their matrix at the unit. -/
theorem cornerTablesAtL_of_pairing (Rz : PhaseRealization V P) {C : Type} [Fintype C] [DecidableEq C]
    {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf)) (bs : List (C → Bool))
    (U : List (Fin V.pieces)) (cls : Fin U.length → C) (D : V.NMor [] U)
    (Pst Qst : R.OMap (R.jflat V.base []) (R.jflat V.base U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base))
    (Pm : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K)
    {n₁ n₂ : ℕ} (c : Fin n₁ → R.Reg × WordIdx R.letterDim (U.map V.base) → L.K)
    (b : Fin n₂ → R.Reg × WordIdx R.letterDim (U.map V.base) → L.K)
    (hc : ∀ x, Pm x ∈ Submodule.span L.K (Set.range c))
    (hb : ∀ y, (fun v => Pm v y) ∈ Submodule.span L.K (Set.range b))
    (hS : ∀ X ∈ Submodule.span L.K
        (Set.range (fun j : Fin (cutMembers V gens bs U cls D).length =>
          act laws V.pass U (cutMembers V gens bs U cls D)[j]) ∪ Set.range Ms),
      Pm * atUnitLin laws _ X * Pm = atUnitLin laws _ X ∧ (atUnitLin laws _ X = 0 → X = 0))
    (hC : ∀ f ∈ Submodule.span L.K {f | Rz.CornerState U D f},
      Pm * atUnitLin laws _ (act laws V.pass U f) * Pm = atUnitLin laws _ (act laws V.pass U f) ∧
        (atUnitLin laws _ (act laws V.pass U f) = 0 → f = 0)) :
    CornerTablesAtL Rz gens bs U cls D Pst Qst Ms
      (let φ := (Phase.pairingChart c b).comp (atUnitLin laws (U.map V.base))
      ((List.ofFn fun e : Fin (n₁ * n₂) => List.ofFn fun j : Fin (cutMembers V gens bs U cls D).length =>
          P.ι (φ (act laws V.pass U (cutMembers V gens bs U cls D)[j]) e),
        List.ofFn fun e : Fin (n₁ * n₂) => List.ofFn fun α => P.ι (φ (Ms α) e)),
      (List.ofFn fun e => P.ι (φ (act laws V.pass U Pst) e),
        List.ofFn fun e => P.ι (φ (act laws V.pass U Qst) e)))) :=
  cornerTablesAtL_of_chart Rz gens bs U cls D Pst Qst Ms _
    (fun X hX hφ => (hS X hX).2 (Phase.pairing_injective Pm _ c b hc hb (hS X hX).1
      (Phase.pairingChart_eq_zero hφ)))
    (fun f hf hφ => (hC f hf).2 (Phase.pairing_injective Pm _ c b hc hb (hC f hf).1
      (Phase.pairingChart_eq_zero hφ)))

/-- The linear unit reading is multiplicative. -/
theorem atUnitLin_ocomp {w : List (Fin R.letters)} (g f : R.OMap w w) :
    atUnitLin laws w (ocomp laws g f) = atUnitLin laws w g * atUnitLin laws w f :=
  atUnit_compNode _ g f

/-- The corner projection is idempotent under the product of states. -/
theorem wordProd_corner_self {U : List (Fin V.pieces)} {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (Dst : V.NMor [] U)
    (hD : Dst.ω = V.opCoords U (V.classAverageOp U cls)) : V.wordProd Dst Dst = Dst := by
  apply VerificationData.NMor.ω_injective
  rw [VerificationData.ω_wordProd hD hD, VerShared.classAverageOp_idem U cls hcls, hD]

/-- **The actions of the corner states are fixed by the corner projection and determined at the unit**
(Lemma 15.24, with the product law, faithfulness and the left-linearity of actions). -/
theorem cornerAction_pairing (Dr : RealizationData V P) {U : List (Fin V.pieces)} (hmul : ∀ p q : V.NMor [] U, act laws V.pass U (V.wordProd p q).1 =
      ocomp laws (act laws V.pass U p.1) (act laws V.pass U q.1))
    (hfaith : ∀ p : V.NMor [] U, act laws V.pass U p.1 = 0 → p.1 = 0)
    (hbim : ∀ y ∈ V.actual [] U, R.OBimod laws (act laws V.pass U y)) {C : Type}
    [Fintype C] [DecidableEq C] (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (Dst : V.NMor [] U) (hD : Dst.ω = V.opCoords U (V.classAverageOp U cls)) :
    ∀ f ∈ Submodule.span L.K {f | Dr.toPhaseRealization.CornerState U Dst f},
      atUnitLin laws _ (act laws V.pass U Dst.1) * atUnitLin laws _ (act laws V.pass U f) *
          atUnitLin laws _ (act laws V.pass U Dst.1) = atUnitLin laws _ (act laws V.pass U f) ∧
        (atUnitLin laws _ (act laws V.pass U f) = 0 → f = 0) := by
  set Pm := atUnitLin laws _ (act laws V.pass U Dst.1) with hPm
  have hmul : ∀ p q : V.NMor [] U, atUnitLin laws _ (act laws V.pass U (V.wordProd p q).1) =
      atUnitLin laws _ (act laws V.pass U p.1) * atUnitLin laws _ (act laws V.pass U q.1) := by
    intro p q
    rw [hmul p q, atUnitLin_ocomp]
  have hidem : Pm * Pm = Pm := by
    rw [hPm, ← hmul, wordProd_corner_self cls hcls Dst hD]
  -- the corner property is linear, so it holds on the span
  let T := (atUnitLin laws (U.map V.base)).comp (V.actLin U)
  let W : Submodule L.K (R.OMap (R.jflat V.base []) (R.jflat V.base U)) :=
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
  have hspan : Submodule.span L.K {f | Dr.toPhaseRealization.CornerState U Dst f} ≤ W := by
    rw [Submodule.span_le]
    rintro f ⟨-, g, rfl, hg⟩
    change Pm * atUnitLin laws _ (act laws V.pass U g.1) * Pm = atUnitLin laws _ (act laws V.pass U g.1)
    rw [← hg, VerificationData.cornerCut, hmul, hmul]
    calc Pm * (Pm * atUnitLin laws _ (act laws V.pass U g.1) * Pm) * Pm
        = (Pm * Pm) * atUnitLin laws _ (act laws V.pass U g.1) * (Pm * Pm) := by
          simp only [Matrix.mul_assoc]
      _ = Pm * atUnitLin laws _ (act laws V.pass U g.1) * Pm := by rw [hidem]
  have hdom : Submodule.span L.K {f | Dr.toPhaseRealization.CornerState U Dst f} ≤ Dr.dom [] U := by
    rw [Submodule.span_le]
    rintro f ⟨hf, -⟩
    exact hf
  intro f hf
  refine ⟨hspan hf, fun h0 => ?_⟩
  have hact : f ∈ V.actual [] U := Dr.dom_le _ _ (hdom hf)
  have hll := (hbim f hact).1
  have h1 := R.eq_leftExtend_atUnit laws hll
  have h2 : act laws V.pass U f = 0 := by
    rw [h1]
    change leftExtend (R.regAlgebra laws) (atUnitLin laws _ (act laws V.pass U f)) = 0
    rw [h0]
    ext p q
    simp [leftExtend]
  exact hfaith ⟨f, hact⟩ h2

variable (R) in
/-- Left-linear opened maps form a subspace. -/
def leftLinearSub (u v : List (Fin R.letters)) : Submodule L.K (R.OMap u v) where
  carrier := {M | R.LeftLinear M}
  add_mem' := fun {M N} hM hN x => by
    rw [Matrix.add_mul, Matrix.mul_add, hM x, hN x]
  zero_mem' := fun x => by rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' := fun a M hM x => by rw [Matrix.smul_mul, Matrix.mul_smul, hM x]

/-- **The block components are left-linear and fixed by the corner projection** (Section 15): a cut by a central
element of a map `act D ∘ Y ∘ act D` passes `act D` (`ocomp_ocut_right`, the action being a bimodule map). -/
theorem cornerBlockComponent_pairing (x : ShapedInput R) (U : List (Fin V.pieces))
    (hU : U.map V.base = x.word) (hmul : ∀ p q : V.NMor [] U, act laws V.pass U (V.wordProd p q).1 =
      ocomp laws (act laws V.pass U p.1) (act laws V.pass U q.1))
    (hbim : ∀ y ∈ V.actual [] U, R.OBimod laws (act laws V.pass U y)) {C : Type} [Fintype C] [DecidableEq C] (cls : Fin U.length → C)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (Dst : V.NMor [] U)
    (hD : Dst.ω = V.opCoords U (V.classAverageOp U cls)) {z : R.Reg → L.K} (hz : R.IsCentral z) :
    R.LeftLinear (cornerBlockComponent x U hU Dst z) ∧
      atUnitLin laws _ (act laws V.pass U Dst.1) * atUnitLin laws _ (cornerBlockComponent x U hU Dst z) *
          atUnitLin laws _ (act laws V.pass U Dst.1) = atUnitLin laws _ (cornerBlockComponent x U hU Dst z) := by
  have hb := hbim Dst.1 Dst.2
  set A := act laws V.pass U Dst.1
  set Y := ocomp laws (ocomp laws (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels))
      (ocomp laws (ocast R hU.symm rfl (termOf R laws x.caps x.capLabels))
        (pieceProj laws V.reader V.comp U))) A
  have hMs : cornerBlockComponent x U hU Dst z = ocomp laws A (ocut R z Y) :=
    (ocomp_ocut_right laws hz A Y hb.1 hb.2.1).symm
  have hidem : atUnitLin laws _ A * atUnitLin laws _ A = atUnitLin laws _ A := by
    rw [← atUnitLin_ocomp, ← hmul Dst Dst, wordProd_corner_self cls hcls Dst hD]
  refine ⟨?_, ?_⟩
  · rw [hMs]
    exact R.leftLinear_compNode laws hb.1 _
  · rw [hMs, atUnitLin_ocomp]
    change _ * (_ * atUnit (R.regAlgebra laws) (ocut R z Y)) * _ = _ * atUnit (R.regAlgebra laws) (ocut R z Y)
    rw [atUnit_ocut]
    change atUnitLin laws _ A * (atUnitLin laws _ A * (_ * atUnitLin laws _ (ocomp laws _ A))) * atUnitLin laws _ A =
      atUnitLin laws _ A * (_ * atUnitLin laws _ (ocomp laws _ A))
    rw [atUnitLin_ocomp]
    simp only [Matrix.mul_assoc]
    rw [hidem, ← Matrix.mul_assoc (atUnitLin laws _ A) (atUnitLin laws _ A), hidem]

/-- **The corner tables in the pairing chart** (Lemma 15.24, with the product law and faithfulness): for row and
column families spanning the rows and columns of the corner projection read at the unit, given the generator states in
the realized domain and block components that are left-linear and fixed by the corner projection. -/
theorem cornerTablesAtL_of_pairing_actions (Dr : RealizationData V P) {C : Type} [Fintype C]
    [DecidableEq C] {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ Dr.dom [] g.word) (bs : List (C → Bool))
    (U : List (Fin V.pieces)) (hmul : ∀ p q : V.NMor [] U, act laws V.pass U (V.wordProd p q).1 =
      ocomp laws (act laws V.pass U p.1) (act laws V.pass U q.1))
    (hfaith : ∀ p : V.NMor [] U, act laws V.pass U p.1 = 0 → p.1 = 0)
    (hbim : ∀ y ∈ V.actual [] U, R.OBimod laws (act laws V.pass U y)) (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (Dst : V.NMor [] U) (hD : Dst.ω = V.opCoords U (V.classAverageOp U cls))
    (Pst Qst : R.OMap (R.jflat V.base []) (R.jflat V.base U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base))
    (hMs : ∀ α, R.LeftLinear (Ms α) ∧
      atUnitLin laws _ (act laws V.pass U Dst.1) * atUnitLin laws _ (Ms α) * atUnitLin laws _ (act laws V.pass U Dst.1) =
        atUnitLin laws _ (Ms α))
    {n₁ n₂ : ℕ} (c : Fin n₁ → R.Reg × WordIdx R.letterDim (U.map V.base) → L.K)
    (b : Fin n₂ → R.Reg × WordIdx R.letterDim (U.map V.base) → L.K)
    (hc : ∀ x, atUnitLin laws _ (act laws V.pass U Dst.1) x ∈ Submodule.span L.K (Set.range c))
    (hb : ∀ y, (fun v => atUnitLin laws _ (act laws V.pass U Dst.1) v y) ∈ Submodule.span L.K (Set.range b)) :
    CornerTablesAtL Dr.toPhaseRealization gens bs U cls Dst Pst Qst Ms
      (let φ := (Phase.pairingChart c b).comp (atUnitLin laws (U.map V.base))
      ((List.ofFn fun e : Fin (n₁ * n₂) => List.ofFn fun j : Fin (cutMembers V gens bs U cls Dst).length =>
          P.ι (φ (act laws V.pass U (cutMembers V gens bs U cls Dst)[j]) e),
        List.ofFn fun e : Fin (n₁ * n₂) => List.ofFn fun α => P.ι (φ (Ms α) e)),
      (List.ofFn fun e => P.ι (φ (act laws V.pass U Pst) e),
        List.ofFn fun e => P.ι (φ (act laws V.pass U Qst) e)))) := by
  set Pm := atUnitLin laws _ (act laws V.pass U Dst.1)
  have hC := cornerAction_pairing Dr hmul hfaith hbim cls hcls Dst hD
  refine cornerTablesAtL_of_pairing Dr.toPhaseRealization gens bs U cls Dst Pst Qst Ms Pm c b hc hb ?_ hC
  -- the generators of the span are fixed by the corner projection and left-linear
  have hgen : ∀ X ∈ Set.range (fun j : Fin (cutMembers V gens bs U cls Dst).length =>
        act laws V.pass U (cutMembers V gens bs U cls Dst)[j]) ∪ Set.range Ms,
      (Pm * atUnitLin laws _ X * Pm = atUnitLin laws _ X) ∧ R.LeftLinear X := by
    rintro X (⟨j, rfl⟩ | ⟨α, rfl⟩)
    · have hcs := Dr.cutMembers_corner gens hgens bs cls hcls Dst hD j
      refine ⟨(hC _ (Submodule.subset_span hcs)).1, ?_⟩
      exact (hbim _ (Dr.dom_le _ _ hcs.1)).1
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
  have hW : Submodule.span L.K (Set.range (fun j : Fin (cutMembers V gens bs U cls Dst).length =>
        act laws V.pass U (cutMembers V gens bs U cls Dst)[j]) ∪ Set.range Ms) ≤ W :=
    Submodule.span_le.mpr fun X hX => (hgen X hX).1
  have hL : Submodule.span L.K (Set.range (fun j : Fin (cutMembers V gens bs U cls Dst).length =>
        act laws V.pass U (cutMembers V gens bs U cls Dst)[j]) ∪ Set.range Ms) ≤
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

end SymPlGH.Evaluation.Odd.Record
