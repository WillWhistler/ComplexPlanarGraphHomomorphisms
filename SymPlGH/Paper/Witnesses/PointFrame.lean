module

public import SymPlGH.Evaluation.SortedRoots

/-!
# Point indicators on the two-power part: a sufficient one-face test

A test on the two-power datum for pinned one-face evaluation of sorted sheets, for the one-face theorem of
Section 48. On each
shore all fields of the datum, with their tags forgotten, and all point
indicators form one palette. Closing it under products and adding the
constant `1` gives a new cyclic datum with both moduli and both core indices
equal to one and the same edge. It is odd-tag, so if it has finite raw type
the odd cyclic evaluator (Theorem 15.1) computes every instance of it.
A pin is a point indicator placed at its vertex, and the free vertices keep
their fields; the pins may sit anywhere on the sheet.

* `colourIndicator c`: the function on colours that is `1` at `c` and `0`
  elsewhere.
* `pointedPresentation P`: the same block, with the point indicators appended
  to the field list of each shore.
* `pointedResidue P`: both moduli one, every grade zero.
* `pointFrame P h …`: the framed product datum with unit gauges and both core
  indices one; the library's product tables give the closure under products
  with `1`.
* `pinnedInput`, `pinnedFieldedValue`, `fieldedValue_pinnedInput`: a fielded
  input of `P` with prescribed colours at some vertices, and the identity
  between its pinned value and the value of the pointed input that carries
  the point indicator of the prescribed colour at each pin.
* `pointedFieldedValue_fp_of_odd`: if the local palette of `pointFrame` has
  finite raw type, every fielded input of `pointedPresentation P` is
  evaluated in polynomial time, given the odd cyclic evaluator at roots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open SymPlGH.TwoSorted
open PlanarHom.Complexity (FP BitEncoding)
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped BigOperators

abbrev ValueBits_pointFrame (F : PlanarCounting.Statement.ExactFieldPresentation) :=
  SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation

/-! ### Point indicators and the pointed palette -/

/-- The point indicator of the colour `c`: `1` at `c`, `0` at every other
colour. -/
def colourIndicator {n : ℕ} {K : Type*} [Field K] (c : Fin n) : Fin n → K :=
  fun x => if x = c then 1 else 0

/-- The field list of a shore with the point indicators of all its colours
appended. -/
def pointedFields {n : ℕ} {K : Type*} [Field K] (fields : List (Fin n → K)) :
    List (Fin n → K) :=
  fields ++ List.ofFn (fun c : Fin n => colourIndicator c)

theorem pointedFields_length {n : ℕ} {K : Type*} [Field K] (fields : List (Fin n → K)) :
    (pointedFields fields).length = fields.length + n := by
  simp [pointedFields]

/-- The label of an original field in the pointed list. -/
def oldLabel {n : ℕ} {K : Type*} [Field K] {fields : List (Fin n → K)}
    (mark : Fin fields.length) : Fin (pointedFields fields).length :=
  Fin.cast (pointedFields_length fields).symm (Fin.castAdd n mark)

/-- The label of the point indicator of `c` in the pointed list. -/
def pointLabel {n : ℕ} {K : Type*} [Field K] (fields : List (Fin n → K))
    (c : Fin n) : Fin (pointedFields fields).length :=
  Fin.cast (pointedFields_length fields).symm (Fin.natAdd fields.length c)

@[simp] theorem pointedFields_get_oldLabel {n : ℕ} {K : Type*} [Field K]
    {fields : List (Fin n → K)} (mark : Fin fields.length) :
    (pointedFields fields).get (oldLabel mark) = fields.get mark := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  show (fields ++ List.ofFn (fun c : Fin n => (colourIndicator c : Fin n → K)))[mark.val]'(by
    simp only [List.length_append, List.length_ofFn]; omega) = _
  exact List.getElem_append_left mark.isLt

@[simp] theorem pointedFields_get_pointLabel {n : ℕ} {K : Type*} [Field K]
    (fields : List (Fin n → K)) (c : Fin n) :
    (pointedFields fields).get (pointLabel fields c) = colourIndicator c := by
  rw [List.get_eq_getElem]
  show (fields ++ List.ofFn (fun c : Fin n => (colourIndicator c : Fin n → K)))[fields.length +
      c.val]'(by
    simp only [List.length_append, List.length_ofFn]; omega) = _
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp

/-- Every table of the pointed list is zero or an `h`-th root of unity at
each colour, if the original fields are. -/
theorem pointedFields_rootOrZero {n : ℕ} {K : Type*} [Field K] (fields : List (Fin n → K))
    (h : ℕ) (roots : ∀ mark : Fin fields.length, ∀ x, fields.get mark x = 0 ∨
        fields.get mark x ^ h = 1)
    (mark : Fin (pointedFields fields).length) (x : Fin n) :
    (pointedFields fields).get mark x = 0 ∨ (pointedFields fields).get mark x ^ h = 1 := by
  have mem := List.get_mem (pointedFields fields) mark
  rcases List.mem_append.mp mem with old | point
  · obtain ⟨i, hi⟩ := List.mem_iff_get.mp old
    rw [← hi]
    exact roots i x
  · obtain ⟨c, hc⟩ := List.mem_ofFn.mp point
    rw [← hc]
    by_cases e : x = c
    · exact Or.inr (by simp [colourIndicator, e])
    · exact Or.inl (by simp [colourIndicator, e])

/-- **The pointed presentation**: the same block and field, with the point
indicators of all colours appended to the field list of each shore. -/
def pointedPresentation {l r : ℕ} (P : Presentation l r) : Presentation l r :=
  { P with
    leftFields := pointedFields P.leftFields
    rightFields := pointedFields P.rightFields }

/-- Both moduli one and every grade zero: every placement of fields is legal. -/
def pointedResidue {l r : ℕ} (P : Presentation l r) : ResiduePalette (pointedPresentation P) where
  leftOrder := 1
  rightOrder := 1
  leftPositive := Nat.one_pos
  rightPositive := Nat.one_pos
  left_grade _ := 0
  right_grade _ := 0
  leftGrade_lt _ := Nat.one_pos
  rightGrade_lt _ := Nat.one_pos

/-- **The point frame** of the two-power datum: the framed product datum of
the pointed palette with unit gauges, unit periods and both core indices one.
Its tables are the products of words of pointed fields, the empty word giving
`1`; `h` is a common root order of the original fields. -/
def pointFrame {l r : ℕ} (P : Presentation l r) (h : ℕ) (hpos : 0 < h)
    (leftRoots : ∀ mark : Fin P.leftFields.length, ∀ x,
      P.leftFields.get mark x = 0 ∨ P.leftFields.get mark x ^ h = 1)
    (rightRoots : ∀ mark : Fin P.rightFields.length, ∀ y,
      P.rightFields.get mark y = 0 ∨ P.rightFields.get mark y ^ h = 1) :
    FramedProductData (pointedPresentation P) (pointedResidue P) where
  leftRootOrder := h
  leftRootPositive := hpos
  leftRootOrZero := pointedFields_rootOrZero P.leftFields h leftRoots
  rightRootOrder := h
  rightRootPositive := hpos
  rightRootOrZero := pointedFields_rootOrZero P.rightFields h rightRoots
  leftGauge := 1
  rightGauge := 1
  leftPeriod := 1
  rightPeriod := 1
  leftPeriodPositive := Nat.one_pos
  rightPeriodPositive := Nat.one_pos
  leftOriginalPeriod := dvd_refl 1
  rightOriginalPeriod := dvd_refl 1
  leftGaugeOrder _ := one_pow 1
  rightGaugeOrder _ := one_pow 1
  leftFramedOrder := 1
  rightFramedOrder := 1
  leftFramedPositive := Nat.one_pos
  rightFramedPositive := Nat.one_pos
  leftFramedDivides := dvd_refl 1
  rightFramedDivides := dvd_refl 1

/-! ### Pins as point indicators -/

/-- A fielded input of `P` with a prescribed colour at some vertices, written
as the fielded input of the pointed presentation carrying the original fields
and, at each pinned vertex, the point indicator of its colour. -/
def pinnedInput {l r : ℕ} {P : Presentation l r} (input : FieldedInput P)
    (leftPin : Fin input.graph.val.leftVertices → Option (Fin l))
    (rightPin : Fin input.graph.val.rightVertices → Option (Fin r)) :
    FieldedInput (pointedPresentation P) where
  graph := input.graph
  leftMarks v := (input.leftMarks v).map oldLabel ++ (leftPin v).toList.map
      (pointLabel P.leftFields)
  rightMarks v := (input.rightMarks v).map oldLabel ++ (rightPin v).toList.map
      (pointLabel P.rightFields)

open scoped Classical in
/-- **The pinned fielded value**: the sum, over the colourings that agree with
every prescribed colour, of the product of one block entry per edge and the
fields placed at the vertices. -/
def pinnedFieldedValue {l r : ℕ} (P : Presentation l r) (input : FieldedInput P)
    (leftPin : Fin input.graph.val.leftVertices → Option (Fin l))
    (rightPin : Fin input.graph.val.rightVertices → Option (Fin r)) : P.field.K :=
  let g := input.graph.val
  let h := Classical.choose input.graph.property
  ∑ leftAssignment : Fin g.leftVertices → Fin l,
    ∑ rightAssignment : Fin g.rightVertices → Fin r,
      if (∀ v c, leftPin v = some c → leftAssignment v = c) ∧
          (∀ v c, rightPin v = some c → rightAssignment v = c) then
        (∏ e : Fin g.edges.length,
          P.block (leftAssignment ⟨(g.edges.get e).1, (h e).1⟩)
            (rightAssignment ⟨(g.edges.get e).2, (h e).2⟩)) *
        (∏ v : Fin g.leftVertices,
          ((input.leftMarks v).map (fun label => P.leftFields.get label (leftAssignment v))).prod) *
        (∏ v : Fin g.rightVertices,
          ((input.rightMarks v).map (fun label => P.rightFields.get label
              (rightAssignment v))).prod)
      else 0

open scoped Classical in
private theorem prod_pinFactor {V : Type} [Fintype V] {n : ℕ} {K : Type*} [Field K]
    (pin : V → Option (Fin n)) (σ : V → Fin n) :
    (∏ v, ((pin v).toList.map (fun c => (colourIndicator c (σ v) : K))).prod) =
      if ∀ v c, pin v = some c → σ v = c then 1 else 0 := by
  split_ifs with hall
  · apply Finset.prod_eq_one
    intro v _
    cases hv : pin v with
    | none => simp
    | some c => simp [colourIndicator, hall v c hv]
  · push Not at hall
    obtain ⟨v, c, hv, hne⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv, colourIndicator, hne])

private theorem split_pinFactors {V W E K : Type*} [Fintype V] [Fintype W] [Fintype E] [Field K]
    (edge : E → K) (a b : V → K) (c d : W → K) (P₁ P₂ : Prop) {i₁ : Decidable P₁}
        {i₂ : Decidable P₂}
    {i₃ : Decidable (P₁ ∧ P₂)}
    (hb : ∏ v, b v = if P₁ then 1 else 0) (hd : ∏ w, d w = if P₂ then 1 else 0) :
    (∏ e, edge e) * (∏ v, a v * b v) * (∏ w, c w * d w) =
      if P₁ ∧ P₂ then (∏ e, edge e) * (∏ v, a v) * (∏ w, c w) else 0 := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hb, hd]
  by_cases h₁ : P₁ <;> by_cases h₂ : P₂ <;> simp [h₁, h₂]

open scoped Classical in
/-- The value of the pointed input with a point indicator at each pin is the
pinned fielded value. -/
theorem fieldedValue_pinnedInput {l r : ℕ} {P : Presentation l r} (input : FieldedInput P)
    (leftPin : Fin input.graph.val.leftVertices → Option (Fin l))
    (rightPin : Fin input.graph.val.rightVertices → Option (Fin r)) :
    fieldedValue (pointedPresentation P) (pinnedInput input leftPin rightPin) =
      pinnedFieldedValue P input leftPin rightPin := by
  unfold fieldedValue pinnedFieldedValue
  apply Finset.sum_congr rfl
  intro σL _
  apply Finset.sum_congr rfl
  intro σR _
  have hL : ∀ v, (((pinnedInput input leftPin rightPin).leftMarks v).map
      (fun label => (pointedPresentation P).leftFields.get label (σL v))).prod =
      ((input.leftMarks v).map (fun label => P.leftFields.get label (σL v))).prod *
        ((leftPin v).toList.map (fun c => (colourIndicator c (σL v) : P.field.K))).prod := by
    intro v
    show ((List.map oldLabel (input.leftMarks v) ++
        List.map (pointLabel P.leftFields) (leftPin v).toList).map
          (fun label => (pointedFields P.leftFields).get label (σL v))).prod = _
    rw [List.map_append, List.prod_append, List.map_map, List.map_map]
    refine congrArg₂ (· * ·) (congrArg List.prod ?_) (congrArg List.prod ?_)
    · apply List.map_congr_left
      intro m _
      exact congrFun (pointedFields_get_oldLabel m) (σL v)
    · apply List.map_congr_left
      intro c _
      exact congrFun (pointedFields_get_pointLabel P.leftFields c) (σL v)
  have hR : ∀ v, (((pinnedInput input leftPin rightPin).rightMarks v).map
      (fun label => (pointedPresentation P).rightFields.get label (σR v))).prod =
      ((input.rightMarks v).map (fun label => P.rightFields.get label (σR v))).prod *
        ((rightPin v).toList.map (fun c => (colourIndicator c (σR v) : P.field.K))).prod := by
    intro v
    show ((List.map oldLabel (input.rightMarks v) ++
        List.map (pointLabel P.rightFields) (rightPin v).toList).map
          (fun label => (pointedFields P.rightFields).get label (σR v))).prod = _
    rw [List.map_append, List.prod_append, List.map_map, List.map_map]
    refine congrArg₂ (· * ·) (congrArg List.prod ?_) (congrArg List.prod ?_)
    · apply List.map_congr_left
      intro m _
      exact congrFun (pointedFields_get_oldLabel m) (σR v)
    · apply List.map_congr_left
      intro c _
      exact congrFun (pointedFields_get_pointLabel P.rightFields c) (σR v)
  simp only [hL, hR]
  exact split_pinFactors _ _ _ _ _ _ _ (prod_pinFactor leftPin σL) (prod_pinFactor rightPin σR)

/-! ### The translation into the local language of the point frame -/

section Frame

variable {q : ℕ} (P : Presentation q q) (h : ℕ) (hpos : 0 < h)
  (leftRoots : ∀ mark : Fin P.leftFields.length, ∀ x,
    P.leftFields.get mark x = 0 ∨ P.leftFields.get mark x ^ h = 1)
  (rightRoots : ∀ mark : Fin P.rightFields.length, ∀ y,
    P.rightFields.get mark y = 0 ∨ P.rightFields.get mark y ^ h = 1)

/-- Finite raw type of the point frame at the entry period `2^s`, in the
local form (every ordered boundary word and charge). -/
def PointFrameFRT (s : ℕ) : Prop :=
  ∀ n (word : Fin n → Bool)
    (charge : ResidueBoundaryGadget.ChargeWord
      (FramedCyclicPresentation.localPalette (pointFrame P h hpos leftRoots rightRoots) (2 ^ s))
          word),
    (ResidueBoundaryGadget.unmarkedRaysAt
      (FramedCyclicPresentation.localPalette (pointFrame P h hpos leftRoots rightRoots) (2 ^ s))
      word charge).Finite

theorem pointFrame_local_law (s : ℕ)
    (input : FieldedInput (pointFrame P h hpos leftRoots rightRoots).presentation) :
    (FramedCyclicPresentation.localPalette (pointFrame P h hpos leftRoots rightRoots) (2 ^ s)).Law
      input := by
  have e : Nat.gcd 1 (2 ^ s) = 1 := Nat.gcd_one_left _
  refine ⟨fun v => ?_, fun v => ?_⟩
  · show _ % Nat.gcd 1 (2 ^ s) = _ % Nat.gcd 1 (2 ^ s)
    rw [e, Nat.mod_one, Nat.mod_one]
  · show _ % Nat.gcd 1 (2 ^ s) = _ % Nat.gcd 1 (2 ^ s)
    rw [e, Nat.mod_one, Nat.mod_one]

set_option backward.isDefEq.respectTransparency false in
/-- Every fielded input of the pointed presentation is one legal instance of
the local language of the point frame: each pointed field is relabelled by
its table among the products. -/
theorem exists_pointedToLocalFiniteQuery (s : ℕ) :
    Nonempty (StructuredFiniteQuery
      (fieldedInputBits (pointedPresentation P))
      (residueInputBits
        (FramedCyclicPresentation.localPalette (pointFrame P h hpos leftRoots rightRoots) (2 ^ s)))
      (ValueBits_pointFrame P.field) (ValueBits_pointFrame P.field)
      (fieldedValue (pointedPresentation P))
      (residueValue
        (FramedCyclicPresentation.localPalette (pointFrame P h hpos leftRoots rightRoots)
            (2 ^ s)))) := by
  let D := pointFrame P h hpos leftRoots rightRoots
  let Q := pointedPresentation P
  let R := pointedResidue P
  obtain ⟨leftTable, leftLabel, hleftFP, hleftEq, hleftLaw⟩ :=
    exists_costedFramedProductLabelSelector Q.leftFields
      R.leftOrder R.leftPositive
      (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩)
      D.leftRootOrder D.leftRootPositive D.leftRootOrZero
      D.leftGauge D.leftPeriod D.leftFramedOrder
      D.leftPeriodPositive D.leftFramedPositive
      D.leftOriginalPeriod (D.leftFramedDivides.trans D.leftOriginalPeriod)
      D.leftGaugeOrder
  obtain ⟨rightTable, rightLabel, hrightFP, hrightEq, hrightLaw⟩ :=
    exists_costedFramedProductLabelSelector Q.rightFields
      R.rightOrder R.rightPositive
      (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩)
      D.rightRootOrder D.rightRootPositive D.rightRootOrZero
      D.rightGauge D.rightPeriod D.rightFramedOrder
      D.rightPeriodPositive D.rightFramedPositive
      D.rightOriginalPeriod (D.rightFramedDivides.trans D.rightOriginalPeriod)
      D.rightGaugeOrder
  let leftMap : ℕ → Fin Q.leftFields.length → Fin D.presentation.leftFields.length :=
    fun degree mark => leftTable ⟨degree % D.leftPeriod, Nat.mod_lt _ D.leftPeriodPositive⟩ mark
  let rightMap : ℕ → Fin Q.rightFields.length → Fin D.presentation.rightFields.length :=
    fun degree mark => rightTable ⟨degree % D.rightPeriod, Nat.mod_lt _ D.rightPeriodPositive⟩ mark
  have hleftTable : ∀ degree mark,
      D.presentation.leftFields.get (leftMap degree mark) = Q.leftFields.get mark := by
    intro degree mark
    have htable := (hleftLaw degree mark (Fin.ext (by
      show (0 : ℕ) = degree % 1
      rw [Nat.mod_one]))).2
    change D.presentation.leftFields.get (leftMap degree mark) =
      framedNormalizedTable 1 (Q.leftFields.get mark) degree at htable
    rw [htable]
    funext x
    simp [framedNormalizedTable]
  have hrightTable : ∀ degree mark,
      D.presentation.rightFields.get (rightMap degree mark) = Q.rightFields.get mark := by
    intro degree mark
    have htable := (hrightLaw degree mark (Fin.ext (by
      show (0 : ℕ) = degree % 1
      rw [Nat.mod_one]))).2
    change D.presentation.rightFields.get (rightMap degree mark) =
      framedNormalizedTable 1 (Q.rightFields.get mark) degree at htable
    rw [htable]
    funext x
    simp [framedNormalizedTable]
  let program := degreeMappedFieldedInputProgram Q D.presentation leftMap rightMap
    leftLabel rightLabel hleftFP hrightFP (fun d m => hleftEq d m) (fun d m => hrightEq d m)
  let loc := FramedCyclicPresentation.localPalette D (2 ^ s)
  let certified : Program (FieldedInput Q) (ResidueInput loc)
      (fieldedInputBits Q) (residueInputBits loc) :=
    program.certifyOutput (predicate := loc.Law)
      (fun input => pointFrame_local_law P h hpos leftRoots rightRoots s _)
  have hvalue : ∀ input : FieldedInput Q,
      fieldedValue D.presentation (degreeMappedFieldedInput Q D.presentation leftMap rightMap input)
          =
        fieldedValue Q input := by
    intro input
    apply fieldedValue_degreeMappedFramedInput Q (1 : Fin q → P.field.K) (1 : Fin q → P.field.K)
    · intro v x
      simp only [List.map_map, Pi.one_apply, one_pow, mul_one]
      congr 1
      apply List.map_congr_left
      intro m _
      exact congrFun (hleftTable _ m) x
    · intro v y
      simp only [List.map_map, Pi.one_apply, one_pow, mul_one]
      congr 1
      apply List.map_congr_left
      intro m _
      exact congrFun (hrightTable _ m) y
  exact ⟨({ transformProgram := certified
            recoverProgram := projectSecond (fieldedInputBits Q) (ValueBits_pointFrame P.field)
            correct := by
              intro input
              change residueValue loc (certified.run input) = fieldedValue Q input
              change fieldedValue D.presentation (program.run input) = fieldedValue Q input
              rw [degreeMappedFieldedInputProgram_run]
              exact hvalue input } :
      ProgramRecovery (fieldedInputBits Q) (residueInputBits loc)
        (ValueBits_pointFrame P.field) (ValueBits_pointFrame P.field) (fieldedValue Q)
            (residueValue loc)).toStructuredFiniteQuery 0⟩

end Frame

/-! ### The test -/

open SymPlGH.TwoSorted.TwinPhaseCompletionData
  (HasLocalTagOneWord HasUnmarkedOddLeaf dyadicLocal_odd_or_even)

/-- **The point-indicator test on the two-power part** (Section 48). Let `P` be a two-sorted datum
with `q ≥ 1` colours on each
shore whose block is a complex Hadamard matrix with entries `2^s`-th roots of
unity, whose fields are zero or `h`-th roots of unity at every colour, and
whose field has a conjugation and the square roots `√n`, `n ≤ q²`. If the
point frame has finite raw type at `2^s`, then the odd cyclic evaluator at
roots evaluates every fielded input of the pointed presentation in polynomial
time: any fields at any vertices, a pin being the point indicator of its
colour. -/
theorem pointedFieldedValue_fp_of_odd {q : ℕ} (P : Presentation q q) (s : ℕ) (positive : 0 < q)
    (periodic : ∀ i j, P.block i j ^ (2 ^ s) = 1)
    (hadamard : (show Matrix (Fin q) (Fin q) ℂ from
      fun i j => P.field.complexEmbedding (P.block i j)).IsHadamard)
    (h : ℕ) (hpos : 0 < h)
    (leftRoots : ∀ mark : Fin P.leftFields.length, ∀ x,
      P.leftFields.get mark x = 0 ∨ P.leftFields.get mark x ^ h = 1)
    (rightRoots : ∀ mark : Fin P.rightFields.length, ∀ y,
      P.rightFields.get mark y = 0 ∨ P.rightFields.get mark y ^ h = 1)
    (conjugation : ∃ conj : P.field.K →+* P.field.K,
      ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (roots : ∀ n ≤ q ^ 2, ∃ root : P.field.K,
      P.field.complexEmbedding root = SymPlGH.CopyPartition.balancedCopyScale n)
    (finite : PointFrameFRT P h hpos leftRoots rightRoots s)
    (odd : SymPlGH.Evaluation.Sorted.OddCyclicEvaluatorsAtRoots) :
    FP (BitEncoding.ofLocal (fieldedInputBits (pointedPresentation P)))
      (BitEncoding.ofLocal (ValueBits_pointFrame P.field)) (fieldedValue (pointedPresentation P)) := by
  let D := pointFrame P h hpos leftRoots rightRoots
  have blockEq : ∀ i j, D.presentation.block i j = P.block i j := by
    intro i j
    show (1 : Fin q → P.field.K) i * P.block i j * (1 : Fin q → P.field.K) j = P.block i j
    simp
  have periodicD : ∀ i j, D.presentation.block i j ^ (2 ^ s) = 1 := by
    intro i j
    rw [blockEq]
    exact periodic i j
  have hadamardD : (show Matrix (Fin q) (Fin q) ℂ from
      fun i j => (pointedPresentation P).field.complexEmbedding
          (D.presentation.block i j)).IsHadamard := by
    have e : (show Matrix (Fin q) (Fin q) ℂ from
        fun i j => (pointedPresentation P).field.complexEmbedding (D.presentation.block i j)) =
        (show Matrix (Fin q) (Fin q) ℂ from fun i j => P.field.complexEmbedding (P.block i j)) := by
      funext i j
      exact congrArg _ (blockEq i j)
    rw [e]
    exact hadamard
  obtain ⟨C⟩ := D.exists_cyclicPresentation (2 ^ s) positive
      (pow_pos (by decide) s) periodicD hadamardD
  have raw : C.HasFiniteRawType := C.finiteRawType_iff_local.mpr finite
  have branch := dyadicLocal_odd_or_even D positive s periodicD hadamardD
    (one_dvd _) (one_dvd _)
  have notEven : ¬ FramedCyclicPresentation.IsEvenDatum D (2 ^ s) := by
    intro even
    have e : (FramedCyclicPresentation.localPalette D (2 ^ s)).leftOrder = 1 := Nat.gcd_one_left _
    have := even.leftEven
    rw [e] at this
    exact Nat.not_even_one this
  obtain ⟨word, outlet⟩ := branch.resolve_right notEven
  have rootsD : D.ConjugationRoots := ⟨conjugation, roots⟩
  have solve : C.ValueInFP := odd C raw word outlet rootsD ⟨one_dvd _, one_dvd _⟩
  obtain ⟨toLocal⟩ := exists_pointedToLocalFiniteQuery P h hpos leftRoots rightRoots s
  obtain ⟨toCyclic⟩ := C.exists_fromLocalFiniteQuery
  exact (toCyclic.comp toLocal).fp_of_targetFP solve

end SymPlGH.Paper.Witnesses
