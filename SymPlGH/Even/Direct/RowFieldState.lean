module

public import SymPlGH.Even.Direct.RowFieldLetter
public import SymPlGH.Even.Direct.ColumnFieldState
public import SymPlGH.Problem.NativeField.NativeFieldRowBankLabel

@[expose] public section

attribute [local simp] Function.swap

/-!
# The field state of a row vertex on its field current

See Lemmas 14.13 and 14.20 (the field state becomes `J f`). A left field of the datum is a right
field of the transposed datum. There its literal mark
point, followed by the conjugated literal reader at the negated units (the field host envelope), is a placed state on
the two sites of the host of the shore L (`ColumnFieldState`). Exchanging the two shores of the placed state
(`untransverseRectangle`, then `swapShores`) gives a placed state of the datum on the two sites of the host of the
shore R, with the same coefficients, the pins exchanged by `Sum.swap`. Read in the chart of a current of `Bank_R`
containing the field range `V`, it is a nonzero multiple of `S (K^* f)`, `S = bank^* V`.

* `transposedFieldPoint`, `transposedFieldPoint_table`: the placed field state of the transposed datum.
* `rowFieldPoint`, `rowFieldPoint_table`: the same state with its shores exchanged.
* `EvenTableLetters.rowFieldVector`, `rowFieldState`: the paid field state on the field current of `Bank_R`.
* `EvenTableLetters.rowFieldState_reading`: the reading `K S^*` of the field applied to the field state is the field.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

section Transposed

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)

local notation "embedT" => D.transpose.presentation.field.complexEmbedding
local notation "PT" => D.transpose.presentation
local notation "RT" => D.transpose.residuePalette

variable {period : ℕ} (a b : Fin period) (positive : 0 < period)
  (leftDivides : D.transpose.residuePalette.leftOrder ∣ period)
  (rightDivides : D.transpose.residuePalette.rightOrder ∣ period)
  (mark : Fin D.transpose.presentation.rightFields.length)
  (grade : fieldDegree a b % period ≡ D.transpose.residuePalette.right_grade mark
    [MOD D.transpose.residuePalette.rightOrder])
  (mirror : MarkedMirrorPlacement D.transpose.residuePalette)

/-- **The field state of a right field of the transposed datum** (Lemmas 14.13 and 14.20): the literal mark point of the
field, followed by its field host envelope at the units `(a, b)`, a placed state on the two sites of the host of the
shore L of the transposed datum. -/
def transposedFieldPoint : MarkedRectangularOperator RT Fin.elim0 (neutralChannelWord false) 0 0 := by
  have charge : shoreComponent RT true ((-(inputCurrent RT a b)) 0) =
      -(EffectiveProduct.markGrade RT true [mark] : ZMod ((RT).shoreOrder true)) := by
    have m := ((Nat.mod_modEq (fieldDegree a b) period).of_dvd rightDivides).symm.trans grade
    rw [← ZMod.natCast_eq_natCast_iff] at m
    have tot : ((fieldDegree a b : ℕ) : ZMod (RT).rightOrder) + (controlDegree a b : ZMod (RT).rightOrder) = 0 := by
      rw [← Nat.cast_add, fieldDegree_add_controlDegree, Nat.cast_mul,
        (ZMod.natCast_eq_zero_iff _ _).mpr rightDivides, mul_zero]
    change (-(-(controlDegree a b : ZMod (RT).rightOrder))) =
        -(((([mark].map ((RT).shoreGrade true)).sum : ℕ)) : ZMod (RT).rightOrder)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_neg]
    change _ = -(((RT).right_grade mark : ℕ) : ZMod (RT).rightOrder)
    linear_combination tot - m
  exact ((markedPointState RT true [mark] _ charge).castWordsAndCurrents rfl rfl
    (Subsingleton.elim (Fin.elim0 : Fin 0 → (RT).PortCurrent) 0) rfl).series
      (placedFieldHostEnvelope (placedReader RT a b positive leftDivides rightDivides mark grade) mirror)

/-- **The table of the field state of the transposed datum** (Lemma 14.13): `q √m √w` times the
field range applied to the
occupied class vector of the field, on the pins of the host of the shore L. -/
theorem transposedFieldPoint_table (conj : (PT).field.K →+* (PT).field.K)
    (compatible : ∀ z, embedT (conj z) = star (embedT z))
    (edge : ∀ x y, (PT).block x y ^ (mirror.period - 1) = conj ((PT).block x y))
    (left : ∀ j x, (PT).leftFields.get (mirror.leftLabel j) x = conj ((PT).leftFields.get j x))
    (right : ∀ j y, (PT).rightFields.get (mirror.rightLabel j) y = conj ((PT).rightFields.get j y))
    {mass : ℕ} (chart : FieldReaderClassChart conj (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass)
    [Fintype (FieldReaderClass (rightRequestedRows conj ((PT).rightFields.get mark) a b))]
    (massPositive : 0 < mass)
    (read : ∀ y t, (placedReader RT a b positive leftDivides rightDivides mark grade).table (outputEmbedding q q t)
      (controlEmbedding q q y) = (q : (PT).field.K) * rightRequestedRows conj ((PT).rightFields.get mark) a b y t)
    (hA : (leftPowerSourceMatrix (P := PT) embedT a.val).IsHadamard)
    (hB : (leftPowerSourceMatrix (P := PT) embedT b.val).IsHadamard) :
    (transposedFieldPoint D a b positive leftDivides rightDivides mark grade mirror).table.map embedT =
      ((q : ℂ) * ((Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (chart.width : ℝ) : ℂ))) •
        (physicalPinChart (physicalChannelNumbering (leftFieldHostColours q)) *
          fieldRangeInclusion embedT (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass *
          (Matrix.of fun c (_ : Unit) => rightFieldOccupiedVector conj ((PT).rightFields.get mark) a b chart c) *
          (emptyPacketChart : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ)ᴴ) := by
  let f := (PT).rightFields.get mark
  let F := placedReader RT a b positive leftDivides rightDivides mark grade
  let env := placedFieldHostEnvelope F mirror
  let H := physicalPinChart (physicalChannelNumbering (leftFieldHostColours q))
  let Kc := physicalPinChart (controlEmbedding q q)
  let Kf := fieldClassInclusion chart embedT
  let V := fieldRangeInclusion embedT (rightRequestedRows conj f a b) mass
  let root : ℂ := (Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (chart.width : ℝ) : ℂ)
  let occ := rightFieldOccupiedVector conj f a b chart
  let colF : Matrix (Fin q) Unit ℂ := Matrix.of fun j _ => embedT (f j)
  let occCol : Matrix (FieldReaderClass (rightRequestedRows conj f a b)) Unit ℂ := Matrix.of fun c _ => occ c
  let J₀ : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ := emptyPacketChart
  have envRead : env.table.map embedT = embedT (q : (PT).field.K) • (H * (root • V) * (Kc * Kf)ᴴ) :=
    placedFieldHostEnvelope_table F mirror chart massPositive compatible edge left right read
  have charge : shoreComponent RT true ((-(inputCurrent RT a b)) 0) =
      -(EffectiveProduct.markGrade RT true [mark] : ZMod ((RT).shoreOrder true)) := by
    have m := ((Nat.mod_modEq (fieldDegree a b) period).of_dvd rightDivides).symm.trans grade
    rw [← ZMod.natCast_eq_natCast_iff] at m
    have tot : ((fieldDegree a b : ℕ) : ZMod (RT).rightOrder) + (controlDegree a b : ZMod (RT).rightOrder) = 0 := by
      rw [← Nat.cast_add, fieldDegree_add_controlDegree, Nat.cast_mul,
        (ZMod.natCast_eq_zero_iff _ _).mpr rightDivides, mul_zero]
    change (-(-(controlDegree a b : ZMod (RT).rightOrder))) =
        -(((([mark].map ((RT).shoreGrade true)).sum : ℕ)) : ZMod (RT).rightOrder)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_neg]
    change _ = -(((RT).right_grade mark : ℕ) : ZMod (RT).rightOrder)
    linear_combination tot - m
  let point := (markedPointState RT true [mark] _ charge).castWordsAndCurrents rfl rfl
    (Subsingleton.elim (Fin.elim0 : Fin 0 → (RT).PortCurrent) 0) rfl
  have pointRead : point.table.map embedT = Kc * colF * J₀ᴴ := by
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
    have h := congrFun (fieldClassInclusion_mulVec_rightField conj f a b chart compatible hA hB) j
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply] at h
    simp only [colF, occCol, Matrix.mul_apply, Matrix.of_apply, Kf]
    rw [← h]
  have kcIso : Kcᴴ * Kc = 1 := physicalPinChart_isometry _
  have kfIso : Kfᴴ * Kf = 1 := fieldClassInclusion_isometry chart embedT compatible
  change (point.series env).table.map embedT = _
  rw [point.table_map_series env embedT, envRead, pointRead, occRead, Matrix.conjTranspose_mul, map_natCast]
  have collapse : (H * (root • V) * (Kfᴴ * Kcᴴ)) * (Kc * (Kf * occCol) * J₀ᴴ) =
      root • (H * V * occCol * J₀ᴴ) := by
    have step : Kfᴴ * Kcᴴ * (Kc * (Kf * occCol) * J₀ᴴ) = occCol * J₀ᴴ := by
      rw [Matrix.mul_assoc Kfᴴ, ← Matrix.mul_assoc Kcᴴ, ← Matrix.mul_assoc Kcᴴ, kcIso, Matrix.one_mul,
        ← Matrix.mul_assoc Kfᴴ, ← Matrix.mul_assoc Kfᴴ, kfIso, Matrix.one_mul]
    first | rw [Matrix.mul_assoc (H * (root • V)), step, Matrix.mul_smul, Matrix.smul_mul] | (rw [Matrix.mul_assoc (H * (root • V)), step]; dsimp only; rw [Matrix.mul_smul, Matrix.smul_mul])
    simp only [Matrix.mul_assoc]
  rw [Matrix.smul_mul, collapse, smul_smul]

/-- **The field state with its shores exchanged** (Lemma 14.13): the placed field state of the transposed datum, read
in the datum on the two sites of the host of the shore R. -/
def rowFieldPoint : MarkedRectangularOperator D.residuePalette Fin.elim0 (neutralChannelWord true) 0 0 :=
  ((D.untransverseRectangle (transposedFieldPoint D a b positive leftDivides rightDivides mark grade
    mirror)).swapShores).castWordsAndCurrents (Subsingleton.elim _ _) (FramedProductData.not_neutralChannelWord false)
      (Subsingleton.elim _ _) (by funext i; rfl)

/-- The exchanged field state reads the field state of the transposed datum on the exchanged pins. -/
theorem rowFieldPoint_table (out : Fin 2 → Fin q ⊕ Fin q) :
    (rowFieldPoint D a b positive leftDivides rightDivides mark grade mirror).table out Fin.elim0 =
      (transposedFieldPoint D a b positive leftDivides rightDivides mark grade mirror).table (Sum.swap ∘ out)
        Fin.elim0 := by
  rw [rowFieldPoint, table_castWordsAndCurrents]
  have h := (D.untransverseRectangle (transposedFieldPoint D a b positive leftDivides rightDivides mark grade
    mirror)).table_swapShores (Sum.swap ∘ out) Fin.elim0
  have e1 : Sum.swap ∘ (Sum.swap ∘ out) = out := by
    funext i
    simp
  have e2 : (Sum.swap ∘ (Fin.elim0 : Fin 0 → Fin q ⊕ Fin q)) = Fin.elim0 := Subsingleton.elim _ _
  rw [e1, e2] at h
  rw [h, D.table_untransverseRectangle]

/-- The pins of the host of the shore L, exchanged by `Sum.swap`, are the pins of the host of the shore R. -/
theorem swap_leftHostPins {X : Type} [Fintype X] (V : Matrix (Fin q × Fin q) X ℂ) (w : X → ℂ)
    (out : Fin 2 → Fin q ⊕ Fin q) (s : ℂ) :
    (s • (physicalPinChart (physicalChannelNumbering (leftFieldHostColours q)) * V *
        (Matrix.of fun c (_ : Unit) => w c) * (emptyPacketChart : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ)ᴴ))
        (Sum.swap ∘ out) Fin.elim0 =
      s * ((physicalPinChart (physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q)) * V) *ᵥ w) out := by
  have pins : ∀ p : Fin q × Fin q,
      (Sum.swap ∘ out = physicalChannelNumbering (leftFieldHostColours q) p) ↔
        (out = physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q) p) := by
    intro p
    have hp : physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q) p =
        Sum.swap ∘ physicalChannelNumbering (leftFieldHostColours q) p := by
      funext i
      fin_cases i <;> rfl
    rw [hp]
    constructor
    · intro e
      rw [← e]
      funext i
      simp
    · intro e
      rw [e]
      funext i
      simp
  rw [Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_unique, Matrix.conjTranspose_apply, emptyPacketChart, Matrix.of_apply, star_one, mul_one]
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.mul_apply, physicalPinChart, Matrix.of_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [if_congr (pins p) rfl rfl]

end Transposed

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "embedT" => D.transpose.presentation.field.complexEmbedding
local notation "PT" => D.transpose.presentation
local notation "RT" => D.transpose.residuePalette

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The vector of the row field state** (Section 14): `S (K^* f)` in the chart of the current `y` of `Bank_R`,
`S = bank^* V` the envelope of the field range `V`, `K^* f` the occupied class vector of the field. -/
def rowFieldVector (y : DR.Label) (conj : (PT).field.K →+* (PT).field.K) (mark : Fin (PT).rightFields.length)
    (a b : Fin period) {mass : ℕ}
    (chart : FieldReaderClassChart conj (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass)
    [Fintype (FieldReaderClass (rightRequestedRows conj ((PT).rightFields.get mark) a b))] :
    Fin T.split.blockCount → ℂ :=
  ((T.carriedAtomProbeChart y.selected.representative DR.root)ᴴ *
      fieldRangeInclusion embedT (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass) *ᵥ
    rightFieldOccupiedVector conj ((PT).rightFields.get mark) a b chart

/-- **The field state on the field current of a row vertex** (Lemmas 14.13 and 14.20: the field state becomes
`J f`): the exchanged field state of the transposed datum, a paid state on the cut of the field current `y` of `Bank_R`
on the path `u → 1` with the vector `(q √m √w / gauge) S (K^* f)`, when the chart of `y` contains the field range. -/
def rowFieldState (y : DR.Label) (u : NativeSourceUnit period phasePeriod) (a b : Fin period) (positive : 0 < period)
    (leftDivides : (RT).leftOrder ∣ period) (rightDivides : (RT).rightOrder ∣ period)
    (mark : Fin (PT).rightFields.length)
    (grade : fieldDegree a b % period ≡ (RT).right_grade mark [MOD (RT).rightOrder]) (mirror : MarkedMirrorPlacement RT)
    (conj : (PT).field.K →+* (PT).field.K) (compatible : ∀ z, embedT (conj z) = star (embedT z))
    (edge : ∀ x y, (PT).block x y ^ (mirror.period - 1) = conj ((PT).block x y))
    (left : ∀ j x, (PT).leftFields.get (mirror.leftLabel j) x = conj ((PT).leftFields.get j x))
    (right : ∀ j y, (PT).rightFields.get (mirror.rightLabel j) y = conj ((PT).rightFields.get j y))
    {mass : ℕ} (chart : FieldReaderClassChart conj (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass)
    [Fintype (FieldReaderClass (rightRequestedRows conj ((PT).rightFields.get mark) a b))]
    (massPositive : 0 < mass)
    (read : ∀ y t, (placedReader RT a b positive leftDivides rightDivides mark grade).table (outputEmbedding q q t)
      (controlEmbedding q q y) = (q : (PT).field.K) * rightRequestedRows conj ((PT).rightFields.get mark) a b y t)
    (hA : (leftPowerSourceMatrix (P := PT) embedT a.val).IsHadamard)
    (hB : (leftPowerSourceMatrix (P := PT) embedT b.val).IsHadamard)
    (contained : T.carriedAtomProbeChart y.selected.representative DR.root *
        (T.carriedAtomProbeChart y.selected.representative DR.root)ᴴ *
          fieldRangeInclusion embedT (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass =
        fieldRangeInclusion embedT (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass) :
    (NativePacketCut.empty D.residuePalette embed).PaidMap (E.rowFieldLetter y u).packet.cut
      (Matrix.of fun z (_ : Unit) => ((q : ℂ) * ((Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (chart.width : ℝ) : ℂ)) /
        ((E.rowFieldLetter y u).packet.cut.gauge : ℂ)) * rowFieldVector y conj mark a b chart z) := by
  refine NativePacketCut.PaidMap.ofState (E.rowFieldLetter y u).packet.cut
    (rowFieldPoint D a b positive leftDivides rightDivides mark grade mirror) _ _ fun out => ?_
  have key := congrFun (congrFun (transposedFieldPoint_table D a b positive leftDivides rightDivides mark grade mirror
    conj compatible edge left right chart massPositive read hA hB) (Sum.swap ∘ out)) Fin.elim0
  rw [Matrix.map_apply] at key
  have rangeRead : T.physicalCarriedAtomChart y.selected.representative DR.root *ᵥ
      rowFieldVector y conj mark a b chart =
        (physicalPinChart (physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q)) *
          fieldRangeInclusion embedT (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass) *ᵥ
          rightFieldOccupiedVector conj ((PT).rightFields.get mark) a b chart := by
    change ((physicalPinChart (physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q)) *
      T.carriedAtomProbeChart y.selected.representative DR.root) *ᵥ
        (((T.carriedAtomProbeChart y.selected.representative DR.root)ᴴ *
          fieldRangeInclusion embedT (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass) *ᵥ
          rightFieldOccupiedVector conj ((PT).rightFields.get mark) a b chart)) = _
    rw [Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T.carriedAtomProbeChart y.selected.representative DR.root), contained]
  rw [rowFieldPoint_table]
  refine Eq.trans key ?_
  rw [swap_leftHostPins, (E.rowFieldLetter y u).chart, rangeRead]

omit [Nonempty (Fin q)] in
/-- **The field reading applied to the row field state** (Section 14): the reading `K S^*` of the field through the
envelope of its range in the chart of the current, applied to the vector of the field state, is the field. -/
theorem rowFieldVector_reading (y : DR.Label) (conj : (PT).field.K →+* (PT).field.K)
    (compatible : ∀ z, embedT (conj z) = star (embedT z)) (mark : Fin (PT).rightFields.length) (a b : Fin period)
    {mass : ℕ} (chart : FieldReaderClassChart conj (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass)
    [Fintype (FieldReaderClass (rightRequestedRows conj ((PT).rightFields.get mark) a b))]
    (massPositive : 0 < mass)
    (hA : (leftPowerSourceMatrix (P := PT) embedT a.val).IsHadamard)
    (hB : (leftPowerSourceMatrix (P := PT) embedT b.val).IsHadamard)
    (contained : T.carriedAtomProbeChart y.selected.representative DR.root *
        (T.carriedAtomProbeChart y.selected.representative DR.root)ᴴ *
          fieldRangeInclusion embedT (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass =
        fieldRangeInclusion embedT (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass) :
    (fieldClassInclusion chart embedT * ((T.carriedAtomProbeChart y.selected.representative DR.root)ᴴ *
        fieldRangeInclusion embedT (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass)ᴴ) *ᵥ
      rowFieldVector y conj mark a b chart = embedT ∘ (PT).rightFields.get mark := by
  let V := fieldRangeInclusion embedT (rightRequestedRows conj ((PT).rightFields.get mark) a b) mass
  let bank := T.carriedAtomProbeChart y.selected.representative DR.root
  have envIso : (bankᴴ * V)ᴴ * (bankᴴ * V) = 1 := by
    have contained' : bank * bankᴴ * V = V := contained
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc bank,
      contained', fieldRangeInclusion_isometry chart embedT massPositive compatible]
  change (fieldClassInclusion chart embedT * (bankᴴ * V)ᴴ) *ᵥ ((bankᴴ * V) *ᵥ
    rightFieldOccupiedVector conj ((PT).rightFields.get mark) a b chart) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, envIso, Matrix.mul_one]
  exact fieldClassInclusion_mulVec_rightField conj ((PT).rightFields.get mark) a b chart compatible hA hB

end EvenTableLetters

end SymPlGH.Record.Direct
