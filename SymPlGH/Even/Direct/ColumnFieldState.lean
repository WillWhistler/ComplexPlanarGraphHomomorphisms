module

public import SymPlGH.Even.Direct.VertexState
public import SymPlGH.Problem.NativeField.NativeFieldHostEnvelope
public import SymPlGH.Problem.Placed.PlacedFieldReader
public import SymPlGH.Problem.BlackFace.BlackFaceMarkedPoint
public import SymPlGH.Problem.NativeRight.NativeRightFieldInclusion
public import SymPlGH.Problem.Native.NativePhysicalHostChart
public import SymPlGH.Problem.EvenChargeFieldClasses

/-!
# The field state of a column vertex on its field current

Lemma 14.13 (`J` is an actual isometry onto `conj(W Q_f)` and `f` lies in `Y_f`),
Lemma 14.21 (the field state becomes `J f`). The literal mark point of a right field, followed by the
conjugated literal reader of the field at the units `(a, b)` (the field host envelope), is a placed state on the two
left sites of the host. The envelope is the class inclusion of the field followed by the field range: so the state is
the field range applied to the class coordinates of the field, a nonzero multiple of `S (K^* f)`, `S = bank^* V` the
envelope inside the chart of a current of `Bank_L` containing the field range.

* `NativePacketCut.PaidMap.ofState`: a placed state read on a cut.
* `fieldDegree_grade_of_charge`: the reader's degree condition from the charge of the field.
* `EvenTableLetters.columnFieldVector`, `columnFieldState`: the field state on the field current.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A placed state read on a cut** (Theorem 14.1): if the complex table of a placed state is `κ` times the chart of a
cut applied to a vector `v`, the placed state is a paid state on the cut, with the matrix `(κ / gauge) v`. -/
def ofState (B : NativePacketCut R embed u p Y) (G : MarkedRectangularOperator R Fin.elim0 u 0 p) (v : Y → ℂ)
    (κ : ℂ) (read : ∀ y, embed (G.table y Fin.elim0) = κ * (B.chart *ᵥ v) y) :
    (empty R embed).PaidMap B (Matrix.of fun z (_ : Unit) => (κ / (B.gauge : ℂ)) * v z) where
  placed := G
  scale := 1
  read := by
    ext y x
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    subst hx
    rw [Matrix.map_apply, read]
    have live : (B.gauge : ℂ) ≠ 0 := B.gauge.ne_zero
    simp only [NativePacketCut.multiplier, Units.val_one, map_one, one_mul, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_unique,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    have g1 : ((B.gauge / (empty R embed).gauge : ℂˣ) : ℂ) = (B.gauge : ℂ) := by
      change ((B.gauge / 1 : ℂˣ) : ℂ) = _
      rw [div_one]
    have c1 : (empty R embed).chart Fin.elim0 default = 1 := rfl
    rw [g1, c1, star_one, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp

end SymPlGH.TwoSorted.NativePacketCut.PaidMap

namespace SymPlGH.TwoSorted.FieldReaderCycle

/-- **The reader's degree condition from the charge of the field** (Lemmas 14.13 and 14.20): if the
field grade and twice
the carry power cancel and `a + 2r ≡ b`, the field degree of the units `(a, b)` is the field grade. -/
theorem fieldDegree_grade_of_charge {period order : ℕ} (divides : order ∣ period) (a b : Fin period)
    (r grade : ℕ) (path : a.val + 2 * r ≡ b.val [MOD period]) (charge : grade + 2 * r ≡ 0 [MOD order]) :
    fieldDegree a b % period ≡ grade [MOD order] := by
  refine ((Nat.mod_modEq _ period).of_dvd divides).trans ?_
  have control := (controlDegree_modEq a b path).of_dvd divides
  have total := fieldDegree_add_controlDegree a b
  rw [← ZMod.natCast_eq_natCast_iff] at control charge ⊢
  have tot : ((fieldDegree a b : ℕ) : ZMod order) + (controlDegree a b : ZMod order) = 0 := by
    rw [← Nat.cast_add, total, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr divides, mul_zero]
  push_cast at control charge
  linear_combination tot - control - charge

end SymPlGH.TwoSorted.FieldReaderCycle

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "conj" => DR.control.conjugate

/-- The scalar of the field state: `q √m √w`, `m` the mass of the field and `w` the width of its classes. -/
def columnFieldScale (q mass width : ℕ) : ℂ :=
  (q : ℂ) * ((Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (width : ℝ) : ℂ))

/-- **The field state vector** (Section 14): `S (K^* f)` in the chart of the current `x`, `S = bank^* V` the envelope of
the field range `V`, `K^* f` the class coordinates of the field. -/
def columnFieldVector (x : DL.Label) (f : Fin q → D.presentation.field.K) (a b : Fin period) {mass : ℕ}
    (chart : FieldReaderClassChart conj (rightRequestedRows conj f a b) mass)
    [Fintype (FieldReaderClass (rightRequestedRows conj f a b))] : Fin L.split.blockCount → ℂ :=
  ((L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
      fieldRangeInclusion embed (rightRequestedRows conj f a b) mass) *ᵥ
    rightFieldOccupiedVector conj f a b chart

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The field state on the field current** (Lemmas 14.13 and 14.21: the field state becomes `J f`): the literal mark
point of the field followed by its field host envelope, a paid state on the cut of the field current with the vector
`(q √m √w / gauge) S (K^* f)`. -/
def columnFieldState (u : NativeSourceUnit period phasePeriod) {x : DL.Label} (fl : E.ColumnFieldLetter x u)
    (mark : Fin D.presentation.rightFields.length)
    (grade : fieldDegree u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val % period ≡
        D.residuePalette.right_grade mark [MOD D.residuePalette.rightOrder])
    {mass : ℕ} (chart : FieldReaderClassChart conj
      (rightRequestedRows conj (D.presentation.rightFields.get mark) u.val
          (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass)
    [Fintype (FieldReaderClass (rightRequestedRows conj (D.presentation.rightFields.get mark) u.val
        (nativeSourceOne (phasePeriod := phasePeriod) C.large).val))]
    (positive : 0 < mass)
    (contained : L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
          fieldRangeInclusion embed (rightRequestedRows conj (D.presentation.rightFields.get mark) u.val
              (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass =
        fieldRangeInclusion embed (rightRequestedRows conj (D.presentation.rightFields.get mark) u.val
            (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass) :
    (NativePacketCut.empty D.residuePalette embed).PaidMap fl.packet.cut
      (Matrix.of fun z (_ : Unit) => (columnFieldScale q mass chart.width / (fl.packet.cut.gauge : ℂ)) *
        columnFieldVector x (D.presentation.rightFields.get mark) u.val
            (nativeSourceOne (phasePeriod := phasePeriod) C.large).val chart z) := by
  let f := D.presentation.rightFields.get mark
  let F := placedReader D.residuePalette u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val
      (Nat.zero_lt_of_lt C.large) C.leftDivides C.rightDivides
    mark grade
  let env := placedFieldHostEnvelope F DR.control.mirror
  have charge : shoreComponent D.residuePalette true ((-(inputCurrent D.residuePalette u.val
      (nativeSourceOne (phasePeriod := phasePeriod) C.large).val)) 0) =
      -(EffectiveProduct.markGrade D.residuePalette true [mark] : ZMod (D.residuePalette.shoreOrder true)) := by
    have m := ((Nat.mod_modEq (fieldDegree u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val)
      period).of_dvd C.rightDivides).symm.trans grade
    rw [← ZMod.natCast_eq_natCast_iff] at m
    have tot : ((fieldDegree u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val : ℕ) :
        ZMod D.residuePalette.rightOrder) +
        (controlDegree u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val :
          ZMod D.residuePalette.rightOrder) = 0 := by
      rw [← Nat.cast_add, fieldDegree_add_controlDegree, Nat.cast_mul,
        (ZMod.natCast_eq_zero_iff _ _).mpr C.rightDivides, mul_zero]
    change (-(-(controlDegree u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val :
      ZMod D.residuePalette.rightOrder))) =
        -(((([mark].map (D.residuePalette.shoreGrade true)).sum : ℕ)) : ZMod D.residuePalette.rightOrder)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_neg]
    change _ = -((D.residuePalette.right_grade mark : ℕ) : ZMod D.residuePalette.rightOrder)
    linear_combination tot - m
  let point := (markedPointState D.residuePalette true [mark] _ charge).castWordsAndCurrents rfl rfl
    (Subsingleton.elim (Fin.elim0 : Fin 0 → D.residuePalette.PortCurrent) 0) rfl
  refine NativePacketCut.PaidMap.ofState fl.packet.cut (point.series env) _ _ fun y => ?_
  let H := physicalPinChart (physicalChannelNumbering (leftFieldHostColours q))
  let Kc := physicalPinChart (controlEmbedding q q)
  let Kf := fieldClassInclusion chart embed
  let V := fieldRangeInclusion embed (rightRequestedRows conj f u.val
    (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass
  let root : ℂ := (Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (chart.width : ℝ) : ℂ)
  let occ := rightFieldOccupiedVector conj f u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val chart
  let bank := L.carriedAtomProbeChart x.selected.representative DL.root
  let colF : Matrix (Fin q) Unit ℂ := Matrix.of fun j _ => embed (f j)
  let occCol : Matrix (FieldReaderClass (rightRequestedRows conj f u.val
    (nativeSourceOne (phasePeriod := phasePeriod) C.large).val)) Unit ℂ := Matrix.of fun c _ => occ c
  let J₀ : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ := emptyPacketChart
  have edge (a b : Fin q) :
      D.presentation.block a b ^ (DR.control.mirror.period - 1) = conj (D.presentation.block a b) :=
    D.presentation.field.complexEmbedding.injective ((DR.control.edge a b).trans (DR.control.compatible _).symm)
  have left (m : Fin D.presentation.leftFields.length) (a : Fin q) :
      D.presentation.leftFields.get (DR.control.mirror.leftLabel m) a = conj (D.presentation.leftFields.get m a) :=
    D.presentation.field.complexEmbedding.injective ((DR.control.left m a).trans (DR.control.compatible _).symm)
  have right (m : Fin D.presentation.rightFields.length) (b : Fin q) :
      D.presentation.rightFields.get (DR.control.mirror.rightLabel m) b = conj (D.presentation.rightFields.get m b) :=
    D.presentation.field.complexEmbedding.injective ((DR.control.right m b).trans (DR.control.compatible _).symm)
  have readF : ∀ (j : Fin q) (p : Fin q × Fin q), F.table (outputEmbedding q q p) (controlEmbedding q q j) =
      (q : D.presentation.field.K) * rightRequestedRows conj f u.val
        (nativeSourceOne (phasePeriod := phasePeriod) C.large).val j p :=
    fun j p => placedReader_table_eq_current D.residuePalette u.val (nativeSourceOne C.large).val
      (Nat.zero_lt_of_lt C.large) C.leftDivides C.rightDivides mark grade C.positive C.torsion embed conj
      DR.control.compatible j p.1 p.2
  have envRead : env.table.map embed = embed (q : D.presentation.field.K) • (H * (root • V) * (Kc * Kf)ᴴ) :=
    placedFieldHostEnvelope_table F DR.control.mirror chart positive DR.control.compatible edge left right readF
  have pointRead : point.table.map embed = Kc * colF * J₀ᴴ := by
    ext z w
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    subst hw
    rw [Matrix.map_apply, table_castWordsAndCurrents, markedPointState_table]
    simp only [Matrix.mul_apply, J₀, emptyPacketChart, Matrix.conjTranspose_apply, Matrix.of_apply, star_one,
      mul_one, Fintype.sum_unique, Kc, physicalPinChart, colF]
    obtain ⟨c, rfl⟩ : ∃ c, z = fun _ => c := ⟨z 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
    rcases c with i | j
    · have off : ∀ k : Fin q, (fun _ : Fin 1 => (Sum.inl i : Fin q ⊕ Fin q)) ≠ controlEmbedding q q k :=
        fun k e => Sum.inl_ne_inr (congrFun e 0)
      simp [shoreSide, off]
    · have on : ∀ k : Fin q, ((fun _ : Fin 1 => (Sum.inr j : Fin q ⊕ Fin q)) = controlEmbedding q q k) ↔ j = k :=
        fun k => ⟨fun e => Sum.inr.inj (congrFun e 0), fun e => by subst e; rfl⟩
      simp [shoreSide, on, shoreWordValue, shoreMarkValue, f]
  have occRead : colF = Kf * occCol := by
    ext j ⟨⟩
    have h := congrFun (fieldClassInclusion_mulVec_rightField conj f u.val
      (nativeSourceOne (phasePeriod := phasePeriod) C.large).val chart DR.control.compatible
      (C.source DL.control u).hadamard (C.source DL.control (nativeSourceOne C.large)).hadamard) j
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply] at h
    simp only [colF, occCol, Matrix.mul_apply, Matrix.of_apply, Kf]
    rw [← h]
  have kcIso : Kcᴴ * Kc = 1 := physicalPinChart_isometry _
  have kfIso : Kfᴴ * Kf = 1 := fieldClassInclusion_isometry chart embed DR.control.compatible
  have key : (point.series env).table.map embed = ((q : ℂ) * root) • (H * V * occCol * J₀ᴴ) := by
    rw [point.table_map_series env embed, envRead, pointRead, occRead, Matrix.conjTranspose_mul, map_natCast]
    have collapse : (H * (root • V) * (Kfᴴ * Kcᴴ)) * (Kc * (Kf * occCol) * J₀ᴴ) =
        root • (H * V * occCol * J₀ᴴ) := by
      have step : Kfᴴ * Kcᴴ * (Kc * (Kf * occCol) * J₀ᴴ) = occCol * J₀ᴴ := by
        rw [Matrix.mul_assoc Kfᴴ, ← Matrix.mul_assoc Kcᴴ, ← Matrix.mul_assoc Kcᴴ, kcIso, Matrix.one_mul,
          ← Matrix.mul_assoc Kfᴴ, ← Matrix.mul_assoc Kfᴴ, kfIso, Matrix.one_mul]
      first | rw [Matrix.mul_assoc (H * (root • V)), step, Matrix.mul_smul, Matrix.smul_mul] | (rw [Matrix.mul_assoc (H * (root • V)), step]; dsimp only; rw [Matrix.mul_smul, Matrix.smul_mul])
      simp only [Matrix.mul_assoc]
    rw [Matrix.smul_mul, collapse, smul_smul]
  have e := congrFun (congrFun key y) Fin.elim0
  rw [Matrix.map_apply] at e
  rw [e, fl.chart]
  have rangeRead : (L.physicalCarriedAtomChart x.selected.representative DL.root *ᵥ
      columnFieldVector x f u.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val chart) =
      (H * V) *ᵥ occ := by
    change ((H * bank) *ᵥ ((bankᴴ * V) *ᵥ occ)) = _
    have contained' : bank * bankᴴ * V = V := contained
    rw [Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc bank, contained']
  rw [rangeRead]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, J₀, emptyPacketChart, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_one, mul_one, Fintype.sum_unique, Matrix.mulVec, dotProduct, occCol, columnFieldScale]
  rfl
