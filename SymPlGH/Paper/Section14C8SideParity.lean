module

public import SymPlGH.Paper.Section14C8SideAlgebra
public import SymPlGH.Paper.Section14LeafF8SideParity

/-!
# The algebra of a side of `C₈` is no larger than `span{I, X, X², X³}`: the parity property

Section 14, the worked instance "The matrix `C₈` on two parallel edges", the paragraph on the algebras of the sides:
in `C₈(x,x') = i^{f(x)+f(x')+β(x,x')}` the bit `x₂` of a colour occurs through the sign `(-1)^{x₂(x₁+x'₁)}` alone
(`c8_add_quad_left`, `c8_add_quad_right`: adding `4` to a colour flips its bit `x₂`). At a vertex of even degree the
signs of its own bit `x₁` cancel, and summing `x₂` there gives `2` if the vertex has an even number of edges to
vertices with `x₁ = 1`, and `0` otherwise. So the proof of Lemma 13.7 applies with the
bit `x₂` in the place of its digit `x₁` and the bit `x₁` in the place of its digit `x₀`:

* a bipartite gadget of `C₈` with even degrees has the parity property for the bit `x₁`: if the bits `x₁` at which
  its value is not zero separate any two ports, the value is unchanged when `4` is added to the colour of a port
  (`parityProperty_gadgetSumC8`); so does every native gadget with neutral left ports (`parityProperty_leftC8`);
* hence the vacuum atom of a code whose adjacent tensor has this property vanishes between colours that differ in
  `x₁` (`vac_eq_zero_of_bitC_ne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ExamplesC8

open Finset SymPlGH.TwoSorted SymPlGH SymPlGH.Evaluation.Structural SymPlGH.Paper.LeafF8
open SymPlGH.Paper.EvenWeights (signOf signOf_zero signOf_one signOf_sum RowAdmissible
  exists_rowAdmissible_single rowOf colOf shoreDegree even_sum_of_even even_of_mod_eq even_of_cast_sub_eq_zero
  rowAdmissible_trace_mul adjacentTensor)
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)
open scoped BigOperators Matrix

/-! ### The bit `x₁` and the bit `x₂` -/

/-- The bit `x₁` of a colour, in `ℤ/2`: the part `{x₁ = 0}` or `{x₁ = 1}`. -/
def bitC (x : Fin 8) : ZMod 2 := ((x.val / 2 % 2 : ℕ) : ZMod 2)

/-- The entries of `C₈` in `ℂ`. -/
def c8C (x y : Fin 8) : ℂ := (c8 x y : ℂ)

theorem bitC_add_quad : ∀ (x : Fin 8) (z : ZMod 2), bitC (x + quad z) = bitC x := by decide

theorem c8_add_quad_left_Z : ∀ (x y : Fin 8) (z : ZMod 2),
    c8 (x + quad z) y = c8 x y * (if z * (bitC x + bitC y) = 0 then 1 else -1) := by
  decide +kernel

theorem c8_add_quad_right_Z : ∀ (x y : Fin 8) (z : ZMod 2),
    c8 x (y + quad z) = c8 x y * (if z * (bitC x + bitC y) = 0 then 1 else -1) := by
  decide +kernel

theorem signOf_eq_ite (b : ZMod 2) : signOf b = if b = 0 then 1 else -1 := by
  have : b = 0 ∨ b = 1 := by revert b; decide
  rcases this with rfl | rfl
  · rw [signOf_zero, ite_eq_left rfl]
  · rw [signOf_one, ite_eq_right (by decide)]

/-- **Adding `4` to the left colour multiplies `C₈` by `(-1)^{x₁ + y₁}`.** -/
theorem c8_add_quad_left (x y : Fin 8) (z : ZMod 2) :
    c8C (x + quad z) y = c8C x y * signOf (z * (bitC x + bitC y)) := by
  unfold c8C
  rw [c8_add_quad_left_Z, map_mul, signOf_eq_ite]
  split_ifs <;> simp

/-- **Adding `4` to the right colour multiplies `C₈` by `(-1)^{x₁ + y₁}`.** -/
theorem c8_add_quad_right (x y : Fin 8) (z : ZMod 2) :
    c8C x (y + quad z) = c8C x y * signOf (z * (bitC x + bitC y)) := by
  unfold c8C
  rw [c8_add_quad_right_Z, map_mul, signOf_eq_ite]
  split_ifs <;> simp

/-! ### The parity property for the bit `x₁` -/

variable {k : ℕ}

/-- The bits `x₁` at which `f` is not zero separate any two of its legs. -/
def SupportSeparatesC8 (f : (Fin k → Fin 8) → ℂ) : Prop :=
  ∀ i j : Fin k, i ≠ j → ∃ u, f u ≠ 0 ∧ bitC (u i) ≠ bitC (u j)

/-- **The parity property** of a tensor for `C₈`: if the bits `x₁` at which it is not zero separate any two legs, it
does not depend on the bits `x₂` of its legs. -/
def ParityPropertyC8 (f : (Fin k → Fin 8) → ℂ) : Prop := SupportSeparatesC8 f → BitsFree8 f

/-! ### Bipartite gadgets of `C₈` -/

variable {L R F : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] [Fintype F]
  (row : F → L) (col : F → R)

/-- The product of the entries of `C₈` over the edges. -/
def edgePhaseC8 (x : L → Fin 8) (y : R → Fin 8) : ℂ := ∏ f, c8C (x (row f)) (y (col f))

/-- The value of a bipartite gadget of `C₈` with weights `m` on the rows, pinned by `pin`, and `w` on the columns. -/
def gadgetSumC8 (m : L → Fin 8 → ℂ) (w : R → Fin 8 → ℂ) (pin : L → Option (Fin 8)) : ℂ :=
  ∑ x : L → Fin 8, ∑ y : R → Fin 8,
    edgePhaseC8 row col x y * (∏ v, pinWeight8 (m v) (pin v) (x v)) * ∏ c, w c (y c)

/-- Every row has an even degree. -/
def RowsEven : Prop := ∀ v, ∑ f ∈ univ.filter (fun f => row f = v), (1 : ZMod 2) = 0

variable {row col}

theorem sum_filter_const_mul {α : Type} (s : Finset α) (b : ZMod 2) (hs : ∑ _f ∈ s, (1 : ZMod 2) = 0) :
    ∑ _f ∈ s, b = 0 := by
  have : ∑ _f ∈ s, b = (∑ _f ∈ s, (1 : ZMod 2)) * b := by rw [Finset.sum_mul, Finset.sum_congr rfl fun _ _ => one_mul b]
  rw [this, hs, zero_mul]

/-- **A column with an odd number of edges to rows with `x₁ = 1` kills the sum over the columns**, every column
having an even degree. -/
theorem sum_col_eq_zeroC8 {w : R → Fin 8 → ℂ} (hw : ∀ c y, w c (y + 4) = w c y)
    (one : RowAdmissible row col fun _ => 1)
    (x : L → Fin 8) (odd : ¬ RowAdmissible row col (fun v => bitC (x v))) :
    ∑ y : R → Fin 8, edgePhaseC8 row col x y * ∏ c, w c (y c) = 0 := by
  simp only [RowAdmissible, not_forall] at odd
  obtain ⟨c, hc⟩ := odd
  have hc1 : ∑ f ∈ univ.filter (fun f => col f = c), bitC (x (row f)) = 1 := by
    generalize ∑ f ∈ univ.filter (fun f => col f = c), bitC (x (row f)) = t at hc
    revert t; decide
  let σ : (R → Fin 8) → (R → Fin 8) := fun y => Function.update y c (y c + 4)
  have inv : Function.Involutive σ := by
    intro y
    funext c'
    by_cases h : c' = c
    · subst h; simp [σ, add_four_add_four]
    · simp [σ, Function.update_of_ne h]
  have term : ∀ y, edgePhaseC8 row col x (σ y) * ∏ c', w c' (σ y c') =
      -(edgePhaseC8 row col x y * ∏ c', w c' (y c')) := by
    intro y
    have wts : ∏ c', w c' (σ y c') = ∏ c', w c' (y c') := by
      refine Finset.prod_congr rfl fun c' _ => ?_
      by_cases h : c' = c
      · subst h; simp [σ, hw]
      · simp [σ, Function.update_of_ne h]
    have edges : edgePhaseC8 row col x (σ y) = -edgePhaseC8 row col x y := by
      have each : ∀ f, c8C (x (row f)) (σ y (col f)) = c8C (x (row f)) (y (col f)) *
          (if col f = c then signOf (bitC (x (row f)) + bitC (y c)) else 1) := by
        intro f
        by_cases h : col f = c
        · rw [ite_eq_left h, h]
          simp only [σ, Function.update_self]
          rw [← quad_one, c8_add_quad_right, one_mul]
        · rw [ite_eq_right h, mul_one]
          simp [σ, Function.update_of_ne h]
      unfold edgePhaseC8
      simp only [each, Finset.prod_mul_distrib]
      rw [← Finset.prod_filter, ← signOf_sum, Finset.sum_add_distrib, hc1,
        sum_filter_const_mul _ _ (one c), add_zero, signOf_one, mul_neg_one]
    rw [wts, edges, neg_mul]
  set S := ∑ y : R → Fin 8, edgePhaseC8 row col x y * ∏ c, w c (y c)
  have hS : S = -S := by
    calc S = ∑ y, edgePhaseC8 row col x (σ y) * ∏ c', w c' (σ y c') :=
          (Equiv.sum_comp inv.toPerm (fun y => edgePhaseC8 row col x y * ∏ c, w c (y c))).symm
      _ = -S := by simp only [term, Finset.sum_neg_distrib, S]
  have : (2 : ℂ) * S = 0 := by linear_combination hS
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

theorem gadgetSumC8_eq (m : L → Fin 8 → ℂ) (w : R → Fin 8 → ℂ) (pin : L → Option (Fin 8)) :
    gadgetSumC8 row col m w pin = ∑ x : L → Fin 8, (∏ v, pinWeight8 (m v) (pin v) (x v)) *
      ∑ y : R → Fin 8, edgePhaseC8 row col x y * ∏ c, w c (y c) := by
  unfold gadgetSumC8
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **A nonzero value has a colouring agreeing with the pins whose bits `x₁` are admissible.** -/
theorem exists_rowAdmissible_of_ne_zeroC8 {m : L → Fin 8 → ℂ} {w : R → Fin 8 → ℂ}
    (hw : ∀ c y, w c (y + 4) = w c y) (one : RowAdmissible row col fun _ => 1) {pin : L → Option (Fin 8)}
    (hne : gadgetSumC8 row col m w pin ≠ 0) :
    ∃ x : L → Fin 8, (∀ v b, pin v = some b → x v = b) ∧
      RowAdmissible row col (fun v => bitC (x v)) := by
  by_contra hno
  apply hne
  rw [gadgetSumC8_eq]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hp : ∀ v b, pin v = some b → x v = b
  · have hadm : ¬ RowAdmissible row col (fun v => bitC (x v)) := fun h => hno ⟨x, hp, h⟩
    rw [sum_col_eq_zeroC8 hw one x hadm, mul_zero]
  · simp only [not_forall] at hp
    obtain ⟨v, b, hvb, hxb⟩ := hp
    rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
    simp [pinWeight8, hvb, hxb]

/-- **Adding `4` on an admissible set of rows keeps every term**, every row having an even degree. -/
theorem gadgetSumC8_shift {m : L → Fin 8 → ℂ} (w : R → Fin 8 → ℂ) (hrow : RowsEven row) {Z : L → ZMod 2}
    (hZ : RowAdmissible row col Z) {pin pin' : L → Option (Fin 8)}
    (hpin : ∀ v x, pinWeight8 (m v) (pin' v) (x + quad (Z v)) = pinWeight8 (m v) (pin v) x) :
    gadgetSumC8 row col m w pin' = gadgetSumC8 row col m w pin := by
  unfold gadgetSumC8
  let δ : L → Fin 8 := fun v => quad (Z v)
  symm
  refine Fintype.sum_equiv (Equiv.addRight δ) _ _ fun x => Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight, Pi.add_apply, δ, hpin]
  congr 2
  symm
  unfold edgePhaseC8
  simp only [Pi.add_apply, c8_add_quad_left, Finset.prod_mul_distrib]
  rw [← signOf_sum]
  have zero : ∑ f, Z (row f) * (bitC (x (row f)) + bitC (y (col f))) = 0 := by
    simp only [mul_add, Finset.sum_add_distrib]
    have first : ∑ f, Z (row f) * bitC (x (row f)) = 0 := by
      rw [← Finset.sum_fiberwise Finset.univ row]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => Z v * bitC (x v)) (fun f hf => by
        rw [(Finset.mem_filter.mp hf).2])]
      exact sum_filter_const_mul _ _ (hrow v)
    have second : ∑ f, Z (row f) * bitC (y (col f)) = 0 := by
      rw [← Finset.sum_fiberwise Finset.univ col]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Finset.sum_congr rfl (g := fun f => Z (row f) * bitC (y c)) (fun f hf => by
        rw [(Finset.mem_filter.mp hf).2]), ← Finset.sum_mul, hZ c, zero_mul]
    rw [first, second, add_zero]
  rw [zero, signOf_zero, mul_one]

variable (port : Fin k → L)

/-- **The parity property of a bipartite gadget of `C₈`.** Weights independent of the bit `x₂`, all rows and columns
of even degree, pins `a j` at the rows `port j` and no others, and traces of admissible sets on the ports closed under
products: if the bits `x₁` at which the value is not zero separate any two ports, the value does not depend on the
bits `x₂` of the ports. -/
theorem parityProperty_gadgetSumC8 (pin : (Fin k → Fin 8) → L → Option (Fin 8))
    (pin_port : ∀ a j, pin a (port j) = some (a j))
    (pin_off : ∀ a v, v ∉ Set.range port → pin a v = none)
    {m : L → Fin 8 → ℂ} (hm : ∀ v x, m v (x + 4) = m v x)
    {w : R → Fin 8 → ℂ} (hw : ∀ c y, w c (y + 4) = w c y)
    (one : RowAdmissible row col fun _ => 1) (hrow : RowsEven row)
    (closure : ∀ Z₁ Z₂, RowAdmissible row col Z₁ → RowAdmissible row col Z₂ →
      ∃ Z, RowAdmissible row col Z ∧ ∀ j, Z (port j) = Z₁ (port j) * Z₂ (port j)) :
    ParityPropertyC8 fun a => gadgetSumC8 row col m w (pin a) := by
  intro sep u i
  have sep' : ∀ j, j ≠ i → ∃ Z, RowAdmissible row col Z ∧ Z (port i) ≠ Z (port j) := by
    intro j hj
    obtain ⟨a, ha, hb⟩ := sep i j (Ne.symm hj)
    obtain ⟨x, hx, hadm⟩ := exists_rowAdmissible_of_ne_zeroC8 hw one ha
    refine ⟨_, hadm, ?_⟩
    rwa [hx _ _ (pin_port a i), hx _ _ (pin_port a j)]
  obtain ⟨Z, hZ, hZp⟩ := exists_rowAdmissible_single port one closure i sep'
  apply gadgetSumC8_shift w hrow hZ
  intro v x
  by_cases hv : v ∈ Set.range port
  · obtain ⟨j, rfl⟩ := hv
    rw [hZp, pin_port, pin_port]
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, quad_one]
      simp only [shiftLeg8, Function.update_self, pinWeight8, Option.mem_def, Option.some.injEq, forall_eq',
        add_left_inj, hm]
    · rw [ite_eq_right hji, quad_zero, add_zero]
      simp only [shiftLeg8, Function.update_of_ne hji]
  · rw [pin_off _ _ hv, pin_off _ _ hv]
    simp only [pinWeight8, Option.mem_def, reduceCtorEq, IsEmpty.forall_iff, implies_true, ite_true]
    exact periodic_quad (hm v) x (Z v)

/-! ### Native gadgets with left ports -/

section Native

variable {P : Presentation 8 8} {R : ResiduePalette P} (embed : P.field.K →+* ℂ)

/-- The hypotheses of the step for `C₈`: block `C₈`, even orders and grades, fields independent of the bit `x₂`. -/
structure DigitDataC8 (P : Presentation 8 8) (R : ResiduePalette P) (embed : P.field.K →+* ℂ) : Prop where
  block : ∀ x y : Fin 8, embed (P.block x y) = c8C x y
  leftOrder_even : Even R.leftOrder
  rightOrder_even : Even R.rightOrder
  leftGrade_even : ∀ i, Even (R.left_grade i)
  rightGrade_even : ∀ i, Even (R.right_grade i)
  leftField : ∀ i (x : Fin 8), embed (P.leftFields.get i (x + 4)) = embed (P.leftFields.get i x)
  rightField : ∀ i (x : Fin 8), embed (P.rightFields.get i (x + 4)) = embed (P.rightFields.get i x)

variable {k : ℕ} {word : Fin k → Bool} (G : ResidueBoundaryGadget R word)

variable {embed}

/-- **The embedded value of a native gadget with left ports** is a bipartite gadget sum of `C₈`. -/
theorem embed_tensor_leftC8 (hword : ∀ i, word i = false)
    (hblock : ∀ x y : Fin 8, embed (P.block x y) = c8C x y) (a : Fin k → Fin 8) :
    embed (G.tensor fun j => .inl (a j)) =
      gadgetSumC8 (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
        (colOf G.input.graph.val (Classical.choose G.input.graph.property))
        (fun v => markWeight8 embed P.leftFields.get (G.input.leftMarks v))
        (fun c => markWeight8 embed P.rightFields.get (G.input.rightMarks c))
        (leftPinOf8 G a) := by
  unfold ResidueBoundaryGadget.tensor
  split_ifs with ht
  swap
  · exact absurd (fun i => by rw [hword]; rfl) ht
  unfold FieldedInput.pinnedValue weightedEdgeTableValue gadgetSumC8
  simp only [map_sum, map_mul, map_prod, embed_pinnedMarkWeight8, portState_inr_none, hblock]
  rfl

theorem even_shoreDegreeC8 (hword : ∀ i, word i = false) (hd : DigitDataC8 P R embed)
    (neutral : ∀ i, R.CurrentNeutral false (G.portCurrent i)) (v : ShoreVertices G.input.graph.val) :
    Even (shoreDegree G.input.graph.val v) := by
  by_cases hv : v ∈ Set.range G.ports
  · obtain ⟨i, rfl⟩ := hv
    have hn := neutral i
    have typed := G.typed i
    rw [hword] at typed
    unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
      ResiduePalette.CurrentNeutral at hn
    generalize G.ports i = w at hn typed
    rcases w with w | w
    · simp only [Bool.false_eq_true, ite_false, Sum.elim_inl] at hn
      exact even_of_cast_sub_eq_zero hd.leftOrder_even
        (even_sum_of_even _ hd.leftGrade_even _) (by exact_mod_cast hn)
    · exact absurd typed (by simp [shoreSide])
  · rcases v with w | w
    · exact even_of_mod_eq hd.leftOrder_even (even_sum_of_even _ hd.leftGrade_even _)
        (G.legal.1 w hv)
    · exact even_of_mod_eq hd.rightOrder_even (even_sum_of_even _ hd.rightGrade_even _)
        (G.legal.2 w hv)

/-- **The parity property of a native gadget of `C₈`** with its ports neutral on the left shore. -/
theorem parityProperty_leftC8 (hword : ∀ i, word i = false) (hd : DigitDataC8 P R embed)
    (neutral : ∀ i, R.CurrentNeutral false (G.portCurrent i)) :
    ParityPropertyC8 fun a : Fin k → Fin 8 => embed (G.tensor fun j => .inl (a j)) := by
  have hl : ∀ j, ∃ v, G.ports j = .inl v := by
    intro j
    have t := G.typed j
    rw [hword] at t
    generalize G.ports j = w at t
    rcases w with v | v
    · exact ⟨v, rfl⟩
    · exact absurd t (by simp [shoreSide])
  choose lp hlp using hl
  have heven := even_shoreDegreeC8 G hword hd neutral
  have key := parityProperty_gadgetSumC8 (row := rowOf G.input.graph.val (Classical.choose G.input.graph.property))
    (col := colOf G.input.graph.val (Classical.choose G.input.graph.property)) lp (leftPinOf8 G)
    (fun a j => portState_inl_port G hlp a j) (fun a v hv => portState_inl_off G hlp a v hv)
    (m := fun v => markWeight8 embed P.leftFields.get (G.input.leftMarks v))
    (fun v x => markWeight8_periodic embed _ hd.leftField _ x)
    (w := fun c => markWeight8 embed P.rightFields.get (G.input.rightMarks c))
    (fun c y => markWeight8_periodic embed _ hd.rightField _ y)
    (fun c => by
      have hc := heven (.inr c)
      simp only [shoreDegree, Sum.elim_inr, GraphCode.rightDegree] at hc
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (Finset.univ.filter fun f => colOf G.input.graph.val
          (Classical.choose G.input.graph.property) f = c) =
          Finset.univ.filter fun e : Fin G.input.graph.val.edges.length =>
            (G.input.graph.val.edges.get e).2 = c.val := by
        ext f; simp [colOf, Fin.ext_iff]
      rw [this]
      exact (ZMod.natCast_eq_zero_iff_even).mpr hc)
    (fun v => by
      have hc := heven (.inl v)
      simp only [shoreDegree, Sum.elim_inl, GraphCode.leftDegree] at hc
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (Finset.univ.filter fun f => rowOf G.input.graph.val
          (Classical.choose G.input.graph.property) f = v) =
          Finset.univ.filter fun e : Fin G.input.graph.val.edges.length =>
            (G.input.graph.val.edges.get e).1 = v.val := by
        ext f; simp [rowOf, Fin.ext_iff]
      rw [this]
      exact (ZMod.natCast_eq_zero_iff_even).mpr hc)
    (rowAdmissible_trace_mul G.input.graph G.ports G.ordered lp hlp heven)
  have eq : (fun a : Fin k → Fin 8 => embed (G.tensor fun j => .inl (a j))) =
      fun a => gadgetSumC8 (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
        (colOf G.input.graph.val (Classical.choose G.input.graph.property))
        (fun v => markWeight8 embed P.leftFields.get (G.input.leftMarks v))
        (fun c => markWeight8 embed P.rightFields.get (G.input.rightMarks c)) (leftPinOf8 G a) :=
    funext fun a => embed_tensor_leftC8 G hword hd.block a
  rw [eq]
  exact key

end Native

/-- The parity property passes to a nonzero multiple. -/
theorem parityPropertyC8_of_read {n : ℕ} {g f : (Fin n → Fin 8) → ℂ} (hg : ParityPropertyC8 g) {c : ℂ}
    (hc : c ≠ 0) (read : ∀ u, g u = c * f u) : ParityPropertyC8 f := by
  intro sep u i
  have sep' : SupportSeparatesC8 g := by
    intro a b hab
    obtain ⟨v, hv, hb⟩ := sep a b hab
    exact ⟨v, by rw [read]; exact mul_ne_zero hc hv, hb⟩
  have h := hg sep' u i
  rw [read, read] at h
  exact mul_left_cancel₀ hc h

/-! ### The vacuum atom vanishes between colours that differ in `x₁` -/

section Separation

variable (C : CodeAtoms (Fin 8)) (h : C.FlatInput)

include h in
/-- **The vacuum atom vanishes between colours that differ in the bit `x₁`**, if the adjacent tensor of the atoms
has the parity property for `C₈`. -/
theorem vac_eq_zero_of_bitC_ne (par : ParityPropertyC8 (adjacentTensor C)) {p q : Fin 8}
    (hb : bitC p ≠ bitC q) : C.P C.vac p q = 0 := by
  by_contra hpq
  apply not_bitsFree8 C h
  apply par
  have h1 : adjacentTensor C ![p, p, q, q] ≠ 0 := by
    rw [tensor_pair8 C h]; exact one_div_ne_zero (s_ne_zero8 C)
  have h2 := SymPlGH.Paper.EvenWeights.Separation.tensor_cross_ne_zero C hpq
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact ⟨_, h1, by simpa using hb⟩
    | exact ⟨_, h1, by simpa using hb.symm⟩
    | exact ⟨_, h2, by simpa using hb⟩
    | exact ⟨_, h2, by simpa using hb.symm⟩

end Separation

end SymPlGH.Paper.ExamplesC8
