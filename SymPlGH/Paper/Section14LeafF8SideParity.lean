module

public import SymPlGH.Paper.Section14LeafF8SideAlgebra
public import SymPlGH.Paper.EvenWeightsNative

/-!
# The algebra of the left side of `F₈` is `span{I, X², X⁴, X⁶}`

Section 14, the paragraph on `F₈`, "The algebras of the sides": that the algebra is no larger follows as in
Lemma 13.7, with one more binary digit. Write a colour of `ℤ/8` as `x = x' + 4 x₂`; then
`ζ^{(x + 4z) y} = ζ^{xy} (-1)^{z y}`, the sign depending on `y` modulo `2` only (`phase_add_quad_left`). With the
weights independent of `x₂` and every degree even, the proof of that step applies with the digit `x₂` in the place of
its digit `x₁` and the parity of a colour in the place of its digit `x₀`:

* a bipartite gadget of `ζ^{xy}` has the parity property: if the colours modulo `2` at which its value is not zero
  separate any two ports, the value is unchanged when `4` is added to the colour of a port
  (`parityProperty_gadgetSum8`); so does every native gadget with neutral left ports (`parityProperty_left8`);
* the adjacent tensor of the atoms of the code is such a value (the placement of the commutant projection), so the
  vacuum atom vanishes between colours of different parity (`vac_eq_zero_of_bit_ne8`);
* with the absorption by the translations `X^{2k}`, the vacuum atom is `[x ≡ y mod 2] / 4`, so there are four atoms
  (`card_atoms_eq_four`), and the code, which contains the four independent translations, is their span
  (`sideAlgebra_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8

open Finset SymPlGH.TwoSorted SymPlGH SymPlGH.Evaluation.Structural
open SymPlGH.Paper.EvenWeights (signOf signOf_zero signOf_one signOf_sum RowAdmissible rowAdmissible_add_const
  exists_rowAdmissible_single rowOf colOf shoreDegree even_sum_of_even even_of_mod_eq even_of_cast_sub_eq_zero
  rowAdmissible_trace_mul adjacentTensor)
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)
open scoped BigOperators Matrix

/-! ### The digit `x₂` -/

/-- The parity of a colour of `F₈`. -/
def bit8 (x : Fin 8) : ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2) (zc x)

/-- The colour `4 z`. -/
def quad (z : ZMod 2) : Fin 8 := if z = 0 then 0 else 4

theorem e_quad (b : ZMod 2) : e (if b = 0 then 0 else 4) = signOf b := by
  have : b = 0 ∨ b = 1 := by revert b; decide
  rcases this with rfl | rfl
  · rw [ite_eq_left rfl, e_zero, signOf_zero]
  · rw [ite_eq_right (by decide), e_four, signOf_one]

theorem phase_add_quad_left (x y : Fin 8) (z : ZMod 2) :
    e (zc (x + quad z) * zc y) = e (zc x * zc y) * signOf (z * bit8 y) := by
  have : zc (x + quad z) * zc y = zc x * zc y + (if z * bit8 y = 0 then 0 else 4) := by
    revert x y z; decide
  rw [this, e_add, e_quad]

theorem phase_add_quad_right (x y : Fin 8) (z : ZMod 2) :
    e (zc x * zc (y + quad z)) = e (zc x * zc y) * signOf (bit8 x * z) := by
  have : zc x * zc (y + quad z) = zc x * zc y + (if bit8 x * z = 0 then 0 else 4) := by
    revert x y z; decide
  rw [this, e_add, e_quad]

theorem quad_one : quad 1 = 4 := by decide

theorem quad_zero : quad 0 = 0 := by decide

theorem add_four_add_four (x : Fin 8) : x + 4 + 4 = x := by revert x; decide

theorem periodic_quad {M : Type} {m : Fin 8 → M} (hm : ∀ x, m (x + 4) = m x) (x : Fin 8)
    (z : ZMod 2) : m (x + quad z) = m x := by
  have : z = 0 ∨ z = 1 := by revert z; decide
  rcases this with rfl | rfl
  · rw [quad_zero, add_zero]
  · rw [quad_one, hm]

/-! ### The parity property -/

variable {k : ℕ}

/-- The colours modulo `2` at which `f` is not zero separate any two of its legs. -/
def SupportSeparates8 (f : (Fin k → Fin 8) → ℂ) : Prop :=
  ∀ i j : Fin k, i ≠ j → ∃ u, f u ≠ 0 ∧ bit8 (u i) ≠ bit8 (u j)

/-- Add `4` to the colour at the leg `i`. -/
def shiftLeg8 (u : Fin k → Fin 8) (i : Fin k) : Fin k → Fin 8 := Function.update u i (u i + 4)

/-- A tensor that does not depend on the digits `x₂` of its legs. -/
def BitsFree8 (f : (Fin k → Fin 8) → ℂ) : Prop := ∀ u i, f (shiftLeg8 u i) = f u

/-- **The parity property** of a tensor: if the colours modulo `2` at which it is not zero separate any two legs, it
does not depend on the digits `x₂` of its legs. -/
def ParityProperty8 (f : (Fin k → Fin 8) → ℂ) : Prop := SupportSeparates8 f → BitsFree8 f

/-! ### Bipartite gadgets of `ζ^{xy}` -/

variable {L R F : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] [Fintype F]
  (row : F → L) (col : F → R)

/-- The product of the entries `ζ^{x y}` over the edges. -/
def edgePhase8 (x : L → Fin 8) (y : R → Fin 8) : ℂ := ∏ f, e (zc (x (row f)) * zc (y (col f)))

/-- The weight of a row, cut down to its pinned colour if it is pinned. -/
def pinWeight8 (m : Fin 8 → ℂ) (p : Option (Fin 8)) (x : Fin 8) : ℂ :=
  if ∀ b ∈ p, x = b then m x else 0

/-- The value of a bipartite gadget of `ζ^{xy}` with weights `m` on the rows, pinned by `pin`, and `w` on the
columns. -/
def gadgetSum8 (m : L → Fin 8 → ℂ) (w : R → Fin 8 → ℂ) (pin : L → Option (Fin 8)) : ℂ :=
  ∑ x : L → Fin 8, ∑ y : R → Fin 8,
    edgePhase8 row col x y * (∏ v, pinWeight8 (m v) (pin v) (x v)) * ∏ c, w c (y c)

variable {row col}

/-- **A column with an odd number of edges to odd rows kills the sum over the columns.** -/
theorem sum_col_eq_zero8 {w : R → Fin 8 → ℂ} (hw : ∀ c y, w c (y + 4) = w c y)
    (x : L → Fin 8) (odd : ¬ RowAdmissible row col (fun v => bit8 (x v))) :
    ∑ y : R → Fin 8, edgePhase8 row col x y * ∏ c, w c (y c) = 0 := by
  simp only [RowAdmissible, not_forall] at odd
  obtain ⟨c, hc⟩ := odd
  have hc1 : ∑ f ∈ univ.filter (fun f => col f = c), bit8 (x (row f)) = 1 := by
    generalize ∑ f ∈ univ.filter (fun f => col f = c), bit8 (x (row f)) = t at hc
    revert t; decide
  let σ : (R → Fin 8) → (R → Fin 8) := fun y => Function.update y c (y c + 4)
  have inv : Function.Involutive σ := by
    intro y
    funext c'
    by_cases h : c' = c
    · subst h; simp [σ, add_four_add_four]
    · simp [σ, Function.update_of_ne h]
  have term : ∀ y, edgePhase8 row col x (σ y) * ∏ c', w c' (σ y c') =
      -(edgePhase8 row col x y * ∏ c', w c' (y c')) := by
    intro y
    have wts : ∏ c', w c' (σ y c') = ∏ c', w c' (y c') := by
      refine Finset.prod_congr rfl fun c' _ => ?_
      by_cases h : c' = c
      · subst h; simp [σ, hw]
      · simp [σ, Function.update_of_ne h]
    have edges : edgePhase8 row col x (σ y) = -edgePhase8 row col x y := by
      have each : ∀ f, e (zc (x (row f)) * zc (σ y (col f))) = e (zc (x (row f)) * zc (y (col f))) *
          (if col f = c then signOf (bit8 (x (row f))) else 1) := by
        intro f
        by_cases h : col f = c
        · rw [ite_eq_left h, h]
          simp only [σ, Function.update_self]
          rw [← quad_one, phase_add_quad_right, mul_one]
        · rw [ite_eq_right h, mul_one]
          simp [σ, Function.update_of_ne h]
      unfold edgePhase8
      simp only [each, Finset.prod_mul_distrib]
      rw [← Finset.prod_filter, ← signOf_sum, hc1, signOf_one, mul_neg_one]
    rw [wts, edges, neg_mul]
  set S := ∑ y : R → Fin 8, edgePhase8 row col x y * ∏ c, w c (y c)
  have hS : S = -S := by
    calc S = ∑ y, edgePhase8 row col x (σ y) * ∏ c', w c' (σ y c') :=
          (Equiv.sum_comp inv.toPerm (fun y => edgePhase8 row col x y * ∏ c, w c (y c))).symm
      _ = -S := by simp only [term, Finset.sum_neg_distrib, S]
  have : (2 : ℂ) * S = 0 := by linear_combination hS
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

theorem gadgetSum8_eq (m : L → Fin 8 → ℂ) (w : R → Fin 8 → ℂ) (pin : L → Option (Fin 8)) :
    gadgetSum8 row col m w pin = ∑ x : L → Fin 8, (∏ v, pinWeight8 (m v) (pin v) (x v)) *
      ∑ y : R → Fin 8, edgePhase8 row col x y * ∏ c, w c (y c) := by
  unfold gadgetSum8
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **A nonzero value has a colouring agreeing with the pins whose odd rows are admissible.** -/
theorem exists_rowAdmissible_of_ne_zero8 {m : L → Fin 8 → ℂ} {w : R → Fin 8 → ℂ}
    (hw : ∀ c y, w c (y + 4) = w c y) {pin : L → Option (Fin 8)}
    (hne : gadgetSum8 row col m w pin ≠ 0) :
    ∃ x : L → Fin 8, (∀ v b, pin v = some b → x v = b) ∧
      RowAdmissible row col (fun v => bit8 (x v)) := by
  by_contra hno
  apply hne
  rw [gadgetSum8_eq]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hp : ∀ v b, pin v = some b → x v = b
  · have hadm : ¬ RowAdmissible row col (fun v => bit8 (x v)) := fun h => hno ⟨x, hp, h⟩
    rw [sum_col_eq_zero8 hw x hadm, mul_zero]
  · simp only [not_forall] at hp
    obtain ⟨v, b, hvb, hxb⟩ := hp
    rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
    simp [pinWeight8, hvb, hxb]

/-- **Adding `4` on an admissible set of rows keeps every term.** -/
theorem gadgetSum8_shift {m : L → Fin 8 → ℂ} (w : R → Fin 8 → ℂ) {Z : L → ZMod 2}
    (hZ : RowAdmissible row col Z) {pin pin' : L → Option (Fin 8)}
    (hpin : ∀ v x, pinWeight8 (m v) (pin' v) (x + quad (Z v)) = pinWeight8 (m v) (pin v) x) :
    gadgetSum8 row col m w pin' = gadgetSum8 row col m w pin := by
  unfold gadgetSum8
  let δ : L → Fin 8 := fun v => quad (Z v)
  symm
  refine Fintype.sum_equiv (Equiv.addRight δ) _ _ fun x => Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight, Pi.add_apply, δ, hpin]
  congr 2
  symm
  unfold edgePhase8
  simp only [Pi.add_apply, phase_add_quad_left, Finset.prod_mul_distrib]
  rw [← signOf_sum]
  have zero : ∑ f, Z (row f) * bit8 (y (col f)) = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ col]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.sum_congr rfl (g := fun f => Z (row f) * bit8 (y c)) (fun f hf => by
      rw [(Finset.mem_filter.mp hf).2]), ← Finset.sum_mul, hZ c, zero_mul]
  rw [zero, signOf_zero, mul_one]

variable (port : Fin k → L)

/-- **The parity property of a bipartite gadget of `ζ^{xy}`.** Weights independent of the digit `x₂`, all rows
admissible (columns of even degree), pins `a j` at the rows `port j` and no others, and traces of admissible sets on
the ports closed under products: if the colours modulo `2` at which the value is not zero separate any two ports, the
value does not depend on the digits `x₂` of the ports. -/
theorem parityProperty_gadgetSum8 (pin : (Fin k → Fin 8) → L → Option (Fin 8))
    (pin_port : ∀ a j, pin a (port j) = some (a j))
    (pin_off : ∀ a v, v ∉ Set.range port → pin a v = none)
    {m : L → Fin 8 → ℂ} (hm : ∀ v x, m v (x + 4) = m v x)
    {w : R → Fin 8 → ℂ} (hw : ∀ c y, w c (y + 4) = w c y)
    (one : RowAdmissible row col fun _ => 1)
    (closure : ∀ Z₁ Z₂, RowAdmissible row col Z₁ → RowAdmissible row col Z₂ →
      ∃ Z, RowAdmissible row col Z ∧ ∀ j, Z (port j) = Z₁ (port j) * Z₂ (port j)) :
    ParityProperty8 fun a => gadgetSum8 row col m w (pin a) := by
  intro sep u i
  have sep' : ∀ j, j ≠ i → ∃ Z, RowAdmissible row col Z ∧ Z (port i) ≠ Z (port j) := by
    intro j hj
    obtain ⟨a, ha, hb⟩ := sep i j (Ne.symm hj)
    obtain ⟨x, hx, hadm⟩ := exists_rowAdmissible_of_ne_zero8 hw ha
    refine ⟨_, hadm, ?_⟩
    rwa [hx _ _ (pin_port a i), hx _ _ (pin_port a j)]
  obtain ⟨Z, hZ, hZp⟩ := exists_rowAdmissible_single port one closure i sep'
  apply gadgetSum8_shift w hZ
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

/-- The hypotheses of the step: block `ζ^{xy}`, even orders and grades, fields independent of the digit `x₂`. -/
structure DigitData (P : Presentation 8 8) (R : ResiduePalette P) (embed : P.field.K →+* ℂ) : Prop where
  block : ∀ x y : Fin 8, embed (P.block x y) = e (zc x * zc y)
  leftOrder_even : Even R.leftOrder
  rightOrder_even : Even R.rightOrder
  leftGrade_even : ∀ i, Even (R.left_grade i)
  rightGrade_even : ∀ i, Even (R.right_grade i)
  leftField : ∀ i (x : Fin 8), embed (P.leftFields.get i (x + 4)) = embed (P.leftFields.get i x)
  rightField : ∀ i (x : Fin 8), embed (P.rightFields.get i (x + 4)) = embed (P.rightFields.get i x)

/-- The embedded weight of a mark list. -/
def markWeight8 {n : ℕ} (read : Fin n → Fin 8 → P.field.K) (marks : List (Fin n)) (x : Fin 8) : ℂ :=
  embed ((marks.map fun mark => read mark x).prod)

theorem embed_pinnedMarkWeight8 {n : ℕ} (read : Fin n → Fin 8 → P.field.K) (marks : List (Fin n))
    (pin : Option (Fin 8)) (x : Fin 8) :
    embed (pinnedMarkWeight read marks pin x) = pinWeight8 (markWeight8 embed read marks) pin x := by
  unfold pinnedMarkWeight pinWeight8 markWeight8
  split_ifs <;> first | rfl | exact map_zero embed

theorem markWeight8_periodic {n : ℕ} (read : Fin n → Fin 8 → P.field.K)
    (hread : ∀ i (x : Fin 8), embed (read i (x + 4)) = embed (read i x)) (marks : List (Fin n)) (x : Fin 8) :
    markWeight8 embed read marks (x + 4) = markWeight8 embed read marks x := by
  unfold markWeight8
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => hread i x

variable {k : ℕ} {word : Fin k → Bool} (G : ResidueBoundaryGadget R word)
  {lp : Fin k → Fin G.input.graph.val.leftVertices}

/-- The pins of a native gadget with ports on the left shore, at left colours `a`. -/
def leftPinOf8 (a : Fin k → Fin 8) (v : Fin G.input.graph.val.leftVertices) : Option (Fin 8) :=
  (portState G.ports (fun j => (.inl (a j) : Fin 8 ⊕ Fin 8)) (.inl v)).bind leftState

variable {embed}

/-- **The embedded value of a native gadget with left ports** is a bipartite gadget sum of `ζ^{xy}`. -/
theorem embed_tensor_left8 (hword : ∀ i, word i = false)
    (hblock : ∀ x y : Fin 8, embed (P.block x y) = e (zc x * zc y)) (a : Fin k → Fin 8) :
    embed (G.tensor fun j => .inl (a j)) =
      gadgetSum8 (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
        (colOf G.input.graph.val (Classical.choose G.input.graph.property))
        (fun v => markWeight8 embed P.leftFields.get (G.input.leftMarks v))
        (fun c => markWeight8 embed P.rightFields.get (G.input.rightMarks c))
        (leftPinOf8 G a) := by
  unfold ResidueBoundaryGadget.tensor
  split_ifs with ht
  swap
  · exact absurd (fun i => by rw [hword]; rfl) ht
  unfold FieldedInput.pinnedValue weightedEdgeTableValue gadgetSum8
  simp only [map_sum, map_mul, map_prod, embed_pinnedMarkWeight8, portState_inr_none, hblock]
  rfl

theorem even_shoreDegree8 (hword : ∀ i, word i = false) (hd : DigitData P R embed)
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

/-- **The parity property of a native gadget** with its ports neutral on the left shore. -/
theorem parityProperty_left8 (hword : ∀ i, word i = false) (hd : DigitData P R embed)
    (neutral : ∀ i, R.CurrentNeutral false (G.portCurrent i)) :
    ParityProperty8 fun a : Fin k → Fin 8 => embed (G.tensor fun j => .inl (a j)) := by
  have hl : ∀ j, ∃ v, G.ports j = .inl v := by
    intro j
    have t := G.typed j
    rw [hword] at t
    generalize G.ports j = w at t
    rcases w with v | v
    · exact ⟨v, rfl⟩
    · exact absurd t (by simp [shoreSide])
  choose lp hlp using hl
  have heven := even_shoreDegree8 G hword hd neutral
  have key := parityProperty_gadgetSum8 (row := rowOf G.input.graph.val (Classical.choose G.input.graph.property))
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
    (rowAdmissible_trace_mul G.input.graph G.ports G.ordered lp hlp heven)
  have eq : (fun a : Fin k → Fin 8 => embed (G.tensor fun j => .inl (a j))) =
      fun a => gadgetSum8 (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
        (colOf G.input.graph.val (Classical.choose G.input.graph.property))
        (fun v => markWeight8 embed P.leftFields.get (G.input.leftMarks v))
        (fun c => markWeight8 embed P.rightFields.get (G.input.rightMarks c)) (leftPinOf8 G a) :=
    funext fun a => embed_tensor_left8 G hword hd.block a
  rw [eq]
  exact key

end Native

/-- The parity property passes to a nonzero multiple. -/
theorem parityProperty8_of_read {n : ℕ} {g f : (Fin n → Fin 8) → ℂ} (hg : ParityProperty8 g) {c : ℂ}
    (hc : c ≠ 0) (read : ∀ u, g u = c * f u) : ParityProperty8 f := by
  intro sep u i
  have sep' : SupportSeparates8 g := by
    intro a b hab
    obtain ⟨v, hv, hb⟩ := sep a b hab
    exact ⟨v, by rw [read]; exact mul_ne_zero hc hv, hb⟩
  have h := hg sep' u i
  rw [read, read] at h
  exact mul_left_cancel₀ hc h

/-! ### The vacuum atom vanishes between colours of different parity -/

section Separation

variable (C : CodeAtoms (Fin 8)) (h : C.FlatInput)

theorem s_ne_zero8 : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'

include h in
theorem tensor_pair8 (p q : Fin 8) : adjacentTensor C ![p, p, q, q] = 1 / C.s := by
  unfold adjacentTensor
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [C.diag_eq h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := s_ne_zero8 C
  field_simp

theorem add_four_ne (x : Fin 8) : x + 4 ≠ x := by revert x; decide

include h in
theorem tensor_shift8 (p q : Fin 8) : adjacentTensor C (shiftLeg8 ![p, p, q, q] 0) = 0 := by
  unfold adjacentTensor shiftLeg8
  simp only [Function.update_self, ne_eq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    Function.update_of_ne, Fin.reduceEq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, C.diag_eq h]
  rw [← Finset.sum_mul]
  have hsum : ∑ a, C.P a (p + 4) p = 0 := by
    have t := congrFun (congrFun C.total (p + 4)) p
    rw [Matrix.sum_apply] at t
    rw [t, Matrix.one_apply_ne (add_four_ne p)]
  rw [hsum, zero_mul]

include h in
theorem not_bitsFree8 : ¬ BitsFree8 (adjacentTensor C) := by
  intro free
  have t := free ![0, 0, 0, 0] 0
  rw [tensor_shift8 C h, tensor_pair8 C h] at t
  exact one_div_ne_zero (s_ne_zero8 C) t.symm

include h in
/-- **The vacuum atom vanishes between colours of different parity**, if the adjacent tensor of the atoms has the
parity property. -/
theorem vac_eq_zero_of_bit_ne8 (par : ParityProperty8 (adjacentTensor C)) {p q : Fin 8}
    (hb : bit8 p ≠ bit8 q) : C.P C.vac p q = 0 := by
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

end SymPlGH.Paper.LeafF8
