module

public import SymPlGH.Paper.Witnesses.PointFrame

/-!
# The pinned completed palette of a phased block

Lemma 11.4 and Theorem 48.2 (sorted sheets): at a pinned vertex no
twin sum is taken and the original twin phase is kept to the degree; at a free
vertex the twins are summed to the degree moment, normalized by its reference
divisor.

A pin is a point-indicator field on the physical colours. On the classes it
becomes the class indicator of the pinned colour times its twin phase to the
degree. The pinned completed presentation `pinnedPresentation D` has one field
for each pair `(c, j)` of a pin code `c : Fin (l + 1)` and a residue
`j : Fin D.period`: the normalized moment at residue `j` for `c = 0`, and the
pin field `i ↦ [i = class x] ξ_x^j` for `c = x + 1`. Its grade is `j` modulo
the grade order.

* `pointedPinPresentation D`: the pointed presentation of the phased block, one point
  indicator per colour.
* `PinnedInput D`: its fielded inputs with at most one field at every vertex.
* `pinnedResidueInput D`: the same graph with the pinned completed field of
  the degree residue at every vertex.
* `pinnedValue_eq_factor_mul`: the pinned value is the product of the
  reference divisors of the free vertices times the value of the pinned
  completed input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.TwoSorted
open scoped BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

/-! ### Pin fields and the pinned completed presentation -/

/-- The pin field of the colour `x` at exponent `j`: the class indicator of `x`
times the twin phase of `x` to the power `j`. -/
def pinPhaseTable {n : ℕ} (classOf : Fin n → Fin q) (phase : Fin n → F.K) (x : Fin n) (j : ℕ)
    (i : Fin q) : F.K :=
  if classOf x = i then phase x ^ j else 0

/-- The table of the field with pin code `c` and residue `j` on one shore: the
moment table at `j` for `c = 0`, and the pin field of `x` at exponent `j` for
`c = x + 1`. -/
def shoreTable {n h : ℕ} (moment : Fin h → Fin q → F.K) (classOf : Fin n → Fin q)
    (phase : Fin n → F.K) (c : Fin (n + 1)) (j : Fin h) : Fin q → F.K :=
  Fin.cases (motive := fun _ => Fin q → F.K) (moment j)
      (fun x => pinPhaseTable classOf phase x j.val) c

/-- The scalar of the field with pin code `c` and residue `j`: the reference
divisor at `j` for a free vertex and `1` for a pin. -/
def shoreDivisor {n h : ℕ} (divisor : Fin h → F.K) (c : Fin (n + 1)) (j : Fin h) : F.K :=
  Fin.cases (motive := fun _ => F.K) (divisor j) (fun _ => 1) c

/-- The table of the left field with pin code `c` and residue `j`. -/
abbrev leftShoreTable (c : Fin (l + 1)) (j : Fin D.period) : Fin q → F.K :=
  shoreTable D.normalizedLeftMoment D.leftClass D.leftPhase c j

/-- The table of the right field with pin code `c` and residue `j`. -/
abbrev rightShoreTable (c : Fin (r + 1)) (j : Fin D.period) : Fin q → F.K :=
  shoreTable D.normalizedRightMoment D.rightClass D.rightPhase c j

/-- The pinned completed presentation: the core, and one field per pin code
and residue on each shore. -/
def pinnedPresentation : SymPlGH.TwoSorted.Presentation q q where
  field := F
  block := D.core
  leftFields := List.ofFn fun k : Fin ((l + 1) * D.period) =>
    leftShoreTable D (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  rightFields := List.ofFn fun k : Fin ((r + 1) * D.period) =>
    rightShoreTable D (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem pinned_leftFields_length :
    (pinnedPresentation D).leftFields.length = (l + 1) * D.period := List.length_ofFn

theorem pinned_rightFields_length :
    (pinnedPresentation D).rightFields.length = (r + 1) * D.period := List.length_ofFn

/-- The pin code and residue of a left field. -/
def leftCode (mark : Fin (pinnedPresentation D).leftFields.length) : Fin (l + 1) × Fin D.period :=
  finProdFinEquiv.symm (Fin.cast (pinned_leftFields_length D) mark)

/-- The pin code and residue of a right field. -/
def rightCode (mark : Fin (pinnedPresentation D).rightFields.length) : Fin (r + 1) × Fin D.period :=
  finProdFinEquiv.symm (Fin.cast (pinned_rightFields_length D) mark)

/-- The left field with pin code `c` and residue `j`. -/
def leftMark (c : Fin (l + 1)) (j : Fin D.period) : Fin (pinnedPresentation D).leftFields.length :=
  Fin.cast (pinned_leftFields_length D).symm (finProdFinEquiv (c, j))

/-- The right field with pin code `c` and residue `j`. -/
def rightMark (c : Fin (r + 1)) (j : Fin D.period) : Fin
    (pinnedPresentation D).rightFields.length :=
  Fin.cast (pinned_rightFields_length D).symm (finProdFinEquiv (c, j))

@[simp] theorem leftCode_leftMark (c : Fin (l + 1)) (j : Fin D.period) :
    leftCode D (leftMark D c j) = (c, j) := by
  simp [leftCode, leftMark]

@[simp] theorem rightCode_rightMark (c : Fin (r + 1)) (j : Fin D.period) :
    rightCode D (rightMark D c j) = (c, j) := by
  simp [rightCode, rightMark]

theorem leftMark_leftCode (mark : Fin (pinnedPresentation D).leftFields.length) :
    leftMark D (leftCode D mark).1 (leftCode D mark).2 = mark := by
  simp only [leftMark, leftCode, Prod.mk.eta, Equiv.apply_symm_apply, Fin.cast_cast,
      Fin.cast_eq_self]

theorem rightMark_rightCode (mark : Fin (pinnedPresentation D).rightFields.length) :
    rightMark D (rightCode D mark).1 (rightCode D mark).2 = mark := by
  simp only [rightMark, rightCode, Prod.mk.eta, Equiv.apply_symm_apply, Fin.cast_cast,
      Fin.cast_eq_self]

theorem pinned_leftFields_get (mark : Fin (pinnedPresentation D).leftFields.length) :
    (pinnedPresentation D).leftFields.get mark =
      leftShoreTable D (leftCode D mark).1 (leftCode D mark).2 :=
  List.get_ofFn _ _

theorem pinned_rightFields_get (mark : Fin (pinnedPresentation D).rightFields.length) :
    (pinnedPresentation D).rightFields.get mark =
      rightShoreTable D (rightCode D mark).1 (rightCode D mark).2 :=
  List.get_ofFn _ _

/-- The palette of the pinned completed presentation: the grade of a field is
its residue modulo the grade order, on both shores. -/
def pinnedPalette : ResiduePalette (pinnedPresentation D) where
  leftOrder := D.gradeOrder
  rightOrder := D.gradeOrder
  leftPositive := D.gradeOrder_pos
  rightPositive := D.gradeOrder_pos
  left_grade mark := (leftCode D mark).2.val % D.gradeOrder
  right_grade mark := (rightCode D mark).2.val % D.gradeOrder
  leftGrade_lt _ := Nat.mod_lt _ D.gradeOrder_pos
  rightGrade_lt _ := Nat.mod_lt _ D.gradeOrder_pos

/-! ### Pinned physical inputs -/

/-- The phased block of `D` with the point indicator of every colour as a field
(the pointed presentation of the phased block): a field at a vertex pins it to
that colour. -/
def pointedPinPresentation : SymPlGH.TwoSorted.Presentation l r :=
  pointedPresentation D.originalPresentation

theorem pointedPin_leftFields_length : (pointedPinPresentation D).leftFields.length = l :=
  (pointedFields_length _).trans (Nat.zero_add l)

theorem pointedPin_rightFields_length : (pointedPinPresentation D).rightFields.length = r :=
  (pointedFields_length _).trans (Nat.zero_add r)

theorem pointedPin_leftFields_get (a : Fin (pointedPinPresentation D).leftFields.length)
    (x : Fin l) :
    (pointedPinPresentation D).leftFields.get a x =
        (colourIndicator (Fin.cast (pointedPin_leftFields_length D) a) x : F.K) := by
  change (List.ofFn fun c : Fin l => (colourIndicator c : Fin l → F.K)).get a x = _
  exact congrFun (List.get_ofFn _ _) x

theorem pointedPin_rightFields_get (a : Fin (pointedPinPresentation D).rightFields.length)
    (y : Fin r) :
    (pointedPinPresentation D).rightFields.get a y =
      (colourIndicator (Fin.cast (pointedPin_rightFields_length D) a) y : F.K) := by
  change (List.ofFn fun c : Fin r => (colourIndicator c : Fin r → F.K)).get a y = _
  exact congrFun (List.get_ofFn _ _) y

/-- A pinned input: a fielded input of `pointedPinPresentation D` with at most one pin
at every vertex. -/
def IsPinnedInput (input : FieldedInput (pointedPinPresentation D)) : Prop :=
  (∀ v, (input.leftMarks v).length ≤ 1) ∧ ∀ v, (input.rightMarks v).length ≤ 1

/-- The pinned inputs: fielded inputs with at most one pin at every vertex. -/
abbrev PinnedInput := {input : FieldedInput (pointedPinPresentation D) // IsPinnedInput D input}

/-- The pinned value: the sum over the colourings agreeing with every pin of
the product of the phased block entries. -/
def pinnedPhysicalValue (input : PinnedInput D) : F.K :=
  fieldedValue (pointedPinPresentation D) input.val

/-- The pin of a left vertex, if any. -/
def leftPin (input : FieldedInput (pointedPinPresentation D))
    (v : Fin input.graph.val.leftVertices) :
    Option (Fin l) :=
  ((input.leftMarks v).head?).map (Fin.cast (pointedPin_leftFields_length D))

/-- The pin of a right vertex, if any. -/
def rightPin (input : FieldedInput (pointedPinPresentation D))
    (v : Fin input.graph.val.rightVertices) :
    Option (Fin r) :=
  ((input.rightMarks v).head?).map (Fin.cast (pointedPin_rightFields_length D))

/-- The pin code of an optional pin: `0` for a free vertex, `x + 1` for a pin
to `x`. -/
def pinMarkCode {n : ℕ} : Option (Fin n) → Fin (n + 1)
  | none => 0
  | some x => x.succ

/-- The residue of a degree modulo the period of `D`. -/
def degreeResidue' (degree : ℕ) : Fin D.period := ⟨degree % D.period, Nat.mod_lt _ D.period_pos⟩

/-- The pinned completed input: the same graph, and at every vertex the single
field of its pin code and degree residue. -/
def pinnedResidueInput (input : PinnedInput D) : ResidueInput (pinnedPalette D) :=
  ⟨{ graph := input.val.graph
     leftMarks := fun v => [leftMark D (pinMarkCode (leftPin D input.val v))
       (degreeResidue' D (input.val.graph.val.leftDegree v))]
     rightMarks := fun v => [rightMark D (pinMarkCode (rightPin D input.val v))
       (degreeResidue' D (input.val.graph.val.rightDegree v))] }, by
    constructor
    · intro v
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change (leftCode D (leftMark D _ _)).2.val % D.gradeOrder % D.gradeOrder = _ % D.gradeOrder
      rw [leftCode_leftMark, Nat.mod_mod]
      exact Nat.mod_mod_of_dvd _ D.gradeOrder_dvd_period
    · intro v
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change (rightCode D (rightMark D _ _)).2.val % D.gradeOrder % D.gradeOrder = _ % D.gradeOrder
      rw [rightCode_rightMark, Nat.mod_mod]
      exact Nat.mod_mod_of_dvd _ D.gradeOrder_dvd_period⟩

/-! ### The value of a pinned input -/

/-- The value of a pinned completed input, in the coefficient field of `D`. -/
def pinnedCompletedValue (input : ResidueInput (pinnedPalette D)) : F.K :=
  residueValue (pinnedPalette D) input

/-- The scalar of a pinned input: the product of the reference divisors of the
degree moments at its free vertices. -/
def pinnedFactor (input : PinnedInput D) : F.K :=
  (∏ v, shoreDivisor D.leftResidueDivisor (pinMarkCode (leftPin D input.val v))
      (degreeResidue' D (input.val.graph.val.leftDegree v))) *
    ∏ v, shoreDivisor D.rightResidueDivisor (pinMarkCode (rightPin D input.val v))
      (degreeResidue' D (input.val.graph.val.rightDegree v))

theorem pinnedFactor_ne_zero (input : PinnedInput D) : pinnedFactor D input ≠ 0 := by
  unfold pinnedFactor
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
    (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
  · unfold shoreDivisor
    cases pinMarkCode (leftPin D input.val v) using Fin.cases
    · exact D.leftResidueDivisor_ne_zero _
    · exact one_ne_zero
  · unfold shoreDivisor
    cases pinMarkCode (rightPin D input.val v) using Fin.cases
    · exact D.rightResidueDivisor_ne_zero _
    · exact one_ne_zero

theorem eq_nil_or_singleton_of_length_le_one {α : Type*} (xs : List α) (h : xs.length ≤ 1) :
    xs = [] ∨ ∃ a, xs = [a] := by
  match xs, h with
  | [], _ => exact .inl rfl
  | [a], _ => exact .inr ⟨a, rfl⟩

/-- At most one point indicator at a vertex is the indicator of its pin. -/
theorem prod_colourIndicators {n : ℕ} (marks : List (Fin n)) (h : marks.length ≤ 1) (x : Fin n) :
    (marks.map fun m => (colourIndicator m x : F.K)).prod = pinIndicator marks.head? x := by
  rcases eq_nil_or_singleton_of_length_le_one marks h with rfl | ⟨a, rfl⟩
  · simp [pinIndicator]
  · simp [pinIndicator, colourIndicator]

/-- The fibre of one class at a vertex: the twin sum at a free vertex is the
divisor times the normalized moment; a pinned vertex keeps the class indicator
times its twin phase to the degree. -/
theorem fibre_eq_shoreDivisor_mul {n h : ℕ} (hpos : 0 < h) (classOf : Fin n → Fin q)
    (phase : Fin n → F.K) (hphase : ∀ a, phase a ^ h = 1) (divisor : Fin h → F.K)
    (moment : Fin h → Fin q → F.K)
    (hmoment : ∀ j i, classMoment classOf phase i j.val = divisor j * moment j i)
    (pin : Option (Fin n)) (degree : ℕ) (i : Fin q) :
    (∑ a, if classOf a = i then pinIndicator pin a * phase a ^ degree else 0) =
      shoreDivisor divisor (pinMarkCode pin) ⟨degree % h, Nat.mod_lt _ hpos⟩ *
        shoreTable moment classOf phase (pinMarkCode pin) ⟨degree % h, Nat.mod_lt _ hpos⟩ i := by
  classical
  cases pin with
  | none =>
    simp only [pinIndicator, one_mul, pinMarkCode, shoreDivisor, shoreTable, Fin.cases_zero]
    rw [← hmoment]
    exact classMoment_eq_of_modEq classOf phase h hphase (Nat.mod_mod _ _).symm i
  | some x =>
    rw [Finset.sum_eq_single x]
    · simp only [pinIndicator, ite_true, one_mul, pinMarkCode, shoreDivisor, shoreTable,
          Fin.cases_succ,
        pinPhaseTable]
      rw [← pow_eq_pow_mod _ (hphase x)]
    · intro b _ hb
      simp [pinIndicator, hb]
    · simp

/-- Constant vertex scalars leave the weighted value of a graph. -/
theorem weightedBaseValue_smul {K L R : Type*} [CommSemiring K] [Fintype L] [Fintype R]
    (g : SymPlGH.TwoSorted.GraphCode) (valid : g.Valid) (kernel : L → R → K)
    (a : Fin g.leftVertices → K) (b : Fin g.rightVertices → K)
    (f : Fin g.leftVertices → L → K) (f' : Fin g.rightVertices → R → K) :
    g.weightedBaseValue valid kernel (fun v x => a v * f v x) (fun v y => b v * f' v y) =
      ((∏ v, a v) * ∏ v, b v) * g.weightedBaseValue valid kernel f f' := by
  unfold GraphCode.weightedBaseValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun la _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ra _ => ?_
  simp only [Finset.prod_mul_distrib]
  ring

theorem normalized_left_classMoment (j : Fin D.period) (i : Fin q) :
    classMoment D.leftClass D.leftPhase i j.val =
        D.leftResidueDivisor j * D.normalizedLeftMoment j i := by
  unfold TwinPhaseCompletionData.normalizedLeftMoment
  rw [mul_div_cancel₀ _ (D.leftResidueDivisor_ne_zero j)]

theorem normalized_right_classMoment (j : Fin D.period) (i : Fin q) :
    classMoment D.rightClass D.rightPhase i j.val =
      D.rightResidueDivisor j * D.normalizedRightMoment j i := by
  unfold TwinPhaseCompletionData.normalizedRightMoment
  rw [mul_div_cancel₀ _ (D.rightResidueDivisor_ne_zero j)]

set_option backward.isDefEq.respectTransparency false in
/-- **The pinned value through the pinned completed palette** (Section 11 with terminals): the value of a pinned input
is the product of the reference divisors of its free vertices times the value of its pinned
completed input. Pinned vertices keep their twin phase to the degree inside the
pin field; free vertices carry their normalized degree moment. -/
theorem pinnedValue_eq_factor_mul (input : PinnedInput D) :
    pinnedPhysicalValue D input =
      pinnedFactor D input * pinnedCompletedValue D (pinnedResidueInput D input) := by
  classical
  obtain ⟨input, hleft, hright⟩ := input
  unfold pinnedPhysicalValue pinnedCompletedValue residueValue
  rw [fieldedValue_eq_weightedBaseValue, fieldedValue_eq_weightedBaseValue]
  have lhsLeft : (fun v x => ((input.leftMarks v).map
      (fun label => (pointedPinPresentation D).leftFields.get label x)).prod) =
      fun v x => pinIndicator (leftPin D input v) x := by
    funext v x
    unfold leftPin
    rcases eq_nil_or_singleton_of_length_le_one _ (hleft v) with h | ⟨a, h⟩ <;> rw [h]
    · simp [pinIndicator]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          List.head?_cons,
        Option.map_some, pointedPin_leftFields_get]
      simp [pinIndicator, colourIndicator]
  have lhsRight : (fun v y => ((input.rightMarks v).map
      (fun label => (pointedPinPresentation D).rightFields.get label y)).prod) =
      fun v y => pinIndicator (rightPin D input v) y := by
    funext v y
    unfold rightPin
    rcases eq_nil_or_singleton_of_length_le_one _ (hright v) with h | ⟨a, h⟩ <;> rw [h]
    · simp [pinIndicator]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          List.head?_cons,
        Option.map_some, pointedPin_rightFields_get]
      simp [pinIndicator, colourIndicator]
  rw [lhsLeft, lhsRight]
  change input.graph.val.weightedBaseValue _
    (fun x y => D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) * D.rightPhase y) _ _ = _
  rw [GraphCode.weightedBaseValue_gauge, GraphCode.weightedBaseValue_contractClassFibres]
  simp_rw [fibre_eq_shoreDivisor_mul D.period_pos D.leftClass D.leftPhase D.leftPhase_pow
    D.leftResidueDivisor D.normalizedLeftMoment (normalized_left_classMoment D),
    fibre_eq_shoreDivisor_mul D.period_pos D.rightClass D.rightPhase D.rightPhase_pow
    D.rightResidueDivisor D.normalizedRightMoment (normalized_right_classMoment D)]
  rw [weightedBaseValue_smul]
  unfold pinnedFactor
  congr 1
  congr 1
  · funext v i
    change _ = ([(pinnedPresentation D).leftFields.get _ i]).prod
    rw [List.prod_singleton, pinned_leftFields_get, leftCode_leftMark]
    rfl
  · funext v j
    change _ = ([(pinnedPresentation D).rightFields.get _ j]).prod
    rw [List.prod_singleton, pinned_rightFields_get, rightCode_rightMark]
    rfl

end SymPlGH.Paper.Witnesses
