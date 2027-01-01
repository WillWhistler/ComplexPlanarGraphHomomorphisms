module

public import SymPlGH.Paper.EvenWeightsParity
public import SymPlGH.Paper.EvenWeightsClosure
public import SymPlGH.Problem.Ordered.OrderedResidueRectangle
public import SymPlGH.Paper.NativeFlatInput

/-!
# Even weights read modulo two: the native gadgets

Bridge from the native plane gadgets with an ordered boundary to the parity core of
`SymPlGH.Paper.EvenWeightsParity`, for a colour wire on the left shore.

* The planar input: an official graph with its ordered ports on the left shore, named first, has a
  terminal drawing (`PlaneInput.orderedDrawing_of_hasOrderedBoundary`, `TerminalDrawing.ofOrdered`),
  so with every degree even the traces of admissible sets of rows are closed under products
  (`rowAdmissible_trace_mul`, from `admissible_trace_mul`).
* The hypotheses of the step on a native presentation (`EvenWeightsData`): block `i^{xy}`, even
  orders and grades, fields depending on the colour modulo `2`. Every vertex of a gadget with
  neutral ports then has even degree (`even_shoreDegree`), its embedded tensor is the sum of the
  parity core (`embed_tensor_left`), and it has the parity property (`parityProperty_left`).
* The plane placement of the commutant projection of a native uniform code model reads the
  adjacent tensor of the atoms (`codePlacement_entry`); with the flat atoms of
  `SymPlGH.Paper.NativeFlatInput` and the separation argument, the span of the atoms lies in the
  span of the identity and of the translation by `2` (`code_le_span_wireTranslationTwo_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EvenWeights

open SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Paper
open scoped BigOperators Classical

/-! ### The planar input for an official graph with ordered ports on its left shore -/

/-- The left end of an edge of an official graph. -/
def rowOf (g : SymPlGH.TwoSorted.GraphCode) (h : g.Valid) (f : Fin g.edges.length) :
    Fin g.leftVertices := ⟨(g.edges.get f).1, (h f).1⟩

/-- The right end of an edge of an official graph. -/
def colOf (g : SymPlGH.TwoSorted.GraphCode) (h : g.Valid) (f : Fin g.edges.length) :
    Fin g.rightVertices := ⟨(g.edges.get f).2, (h f).2⟩

/-- The degree of a vertex of an official graph. -/
def shoreDegree (g : SymPlGH.TwoSorted.GraphCode) : ShoreVertices g → ℕ :=
  Sum.elim g.leftDegree g.rightDegree

section Plane

variable (input : PlaneInput) {k : ℕ} (ports : Fin k ↪ ShoreVertices input.val)

/-- The official graph with its ports named first, as a statement multigraph. -/
abbrev portGraph : MultiGraph (Fin k ⊕ {v : ShoreVertices input.val // v ∉ Set.range ports})
    (Fin input.val.edges.length) :=
  ofLibGraph (SymPlGH.reindexOrderedPorts
    (toPlanarHomGraph (input.val.toGraph (Classical.choose input.property))) ports)

/-- The shore of a vertex of the port graph: `0` on the left shore. -/
def portSide (u : Fin k ⊕ {v : ShoreVertices input.val // v ∉ Set.range ports}) : Fin 2 :=
  Sum.elim (fun _ => 0) (fun _ => 1) (SymPlGH.orderedPortVertexEquiv ports u)

theorem portGraph_src (f : Fin input.val.edges.length) :
    (portGraph input ports).src f = (SymPlGH.orderedPortVertexEquiv ports).symm
      (.inl (rowOf input.val (Classical.choose input.property) f)) := rfl

theorem portGraph_dst (f : Fin input.val.edges.length) :
    (portGraph input ports).dst f = (SymPlGH.orderedPortVertexEquiv ports).symm
      (.inr (colOf input.val (Classical.choose input.property) f)) := rfl

theorem vertexDegree_portGraph (u : Fin k ⊕ {v : ShoreVertices input.val // v ∉ Set.range ports}) :
    vertexDegree (portGraph input ports) u =
      shoreDegree input.val (SymPlGH.orderedPortVertexEquiv ports u) := by
  rw [vertexDegree_eq_sum]
  simp only [portGraph_src, portGraph_dst, Equiv.symm_apply_eq]
  generalize SymPlGH.orderedPortVertexEquiv ports u = a
  rcases a with v | c
  · simp only [Sum.inl.injEq, reduceCtorEq, ite_false, add_zero, Finset.sum_boole, Nat.cast_id]
    simp only [shoreDegree, Sum.elim_inl, GraphCode.leftDegree, rowOf, Fin.ext_iff]
  · simp only [Sum.inr.injEq, reduceCtorEq, ite_false, zero_add, Finset.sum_boole, Nat.cast_id]
    simp only [shoreDegree, Sum.elim_inr, GraphCode.rightDegree, colOf, Fin.ext_iff]

/-- A set of left vertices as a vector on the port graph, zero on the right shore. -/
def extendRows (Z : Fin input.val.leftVertices → ZMod 2)
    (u : Fin k ⊕ {v : ShoreVertices input.val // v ∉ Set.range ports}) : ZMod 2 :=
  Sum.elim Z (fun _ => 0) (SymPlGH.orderedPortVertexEquiv ports u)

theorem isAdmissible_extendRows_iff (Z : Fin input.val.leftVertices → ZMod 2) :
    IsAdmissible (portGraph input ports) (portSide input ports) 0 (extendRows input ports Z) ↔
      RowAdmissible (rowOf input.val (Classical.choose input.property))
        (colOf input.val (Classical.choose input.property)) Z := by
  constructor
  · rintro ⟨-, cols⟩ c
    have := cols ((SymPlGH.orderedPortVertexEquiv ports).symm (.inr c)) (by simp [portSide])
    simp only [portGraph_src, portGraph_dst, (SymPlGH.orderedPortVertexEquiv ports).symm.injective.eq_iff,
      reduceCtorEq, ite_false, zero_add, Sum.inr.injEq, extendRows, Equiv.apply_symm_apply,
      Sum.elim_inl] at this
    rw [Finset.sum_filter]
    simpa only [eq_comm] using this
  · intro h
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · simp only [portSide, extendRows] at hu ⊢
      generalize SymPlGH.orderedPortVertexEquiv ports u = a at hu ⊢
      rcases a with v | c
      · exact absurd rfl hu
      · rfl
    · simp only [portSide] at hu
      obtain ⟨a, ha⟩ : ∃ a, SymPlGH.orderedPortVertexEquiv ports u = a := ⟨_, rfl⟩
      rcases a with v | c
      · rw [ha] at hu; exact absurd rfl hu
      · have hu' : u = (SymPlGH.orderedPortVertexEquiv ports).symm (.inr c) := by
          rw [← ha, Equiv.symm_apply_apply]
        subst hu'
        simp only [portGraph_src, portGraph_dst,
          (SymPlGH.orderedPortVertexEquiv ports).symm.injective.eq_iff, reduceCtorEq, ite_false,
          zero_add, Sum.inr.injEq, extendRows, Equiv.apply_symm_apply, Sum.elim_inl]
        have := h c
        rw [Finset.sum_filter] at this
        simpa only [eq_comm] using this

/-- **The planar input on an official graph**: with ordered ports on the left shore and every
vertex of even degree, the traces on the ports of admissible sets of rows are closed under
pointwise products. -/
theorem rowAdmissible_trace_mul (hord : input.HasOrderedBoundary ports)
    (lp : Fin k → Fin input.val.leftVertices) (hlp : ∀ j, ports j = .inl (lp j))
    (heven : ∀ v, Even (shoreDegree input.val v))
    (Z₁ Z₂ : Fin input.val.leftVertices → ZMod 2)
    (h₁ : RowAdmissible (rowOf input.val (Classical.choose input.property))
      (colOf input.val (Classical.choose input.property)) Z₁)
    (h₂ : RowAdmissible (rowOf input.val (Classical.choose input.property))
      (colOf input.val (Classical.choose input.property)) Z₂) :
    ∃ Z, RowAdmissible (rowOf input.val (Classical.choose input.property))
        (colOf input.val (Classical.choose input.property)) Z ∧
      ∀ j, Z (lp j) = Z₁ (lp j) * Z₂ (lp j) := by
  obtain ⟨D⟩ := input.orderedDrawing_of_hasOrderedBoundary ports hord
  have hG : Nonempty (TerminalDrawing (portGraph input ports)) := ⟨TerminalDrawing.ofOrdered D⟩
  have hbip : ∀ f, portSide input ports ((portGraph input ports).src f) ≠
      portSide input ports ((portGraph input ports).dst f) := by
    intro f
    simp [portSide, portGraph_src, portGraph_dst]
  have hterm : ∀ t, portSide input ports (.inl t) = 0 := by
    intro t
    simp [portSide, hlp]
  have hev : ∀ u, Even (vertexDegree (portGraph input ports) u) := fun u => by
    rw [vertexDegree_portGraph]; exact heven _
  obtain ⟨Z, ⟨hrow, hcols⟩, htr⟩ := admissible_trace_mul (portGraph input ports) hG
    (portSide input ports) 0 hbip hterm hev
    ((isAdmissible_extendRows_iff input ports Z₁).mpr h₁)
    ((isAdmissible_extendRows_iff input ports Z₂).mpr h₂)
  let Y : Fin input.val.leftVertices → ZMod 2 := fun v => Z ((SymPlGH.orderedPortVertexEquiv ports).symm (.inl v))
  have hY : extendRows input ports Y = Z := by
    funext u
    simp only [extendRows, Y]
    obtain ⟨a, ha⟩ : ∃ a, SymPlGH.orderedPortVertexEquiv ports u = a := ⟨_, rfl⟩
    rw [ha]
    rcases a with v | c
    · rw [Sum.elim_inl, ← ha, Equiv.symm_apply_apply]
    · simp only [Sum.elim_inr]
      refine (hrow u ?_).symm
      simp [portSide, ha]
  refine ⟨Y, (isAdmissible_extendRows_iff input ports Y).mp (hY ▸ ⟨hrow, hcols⟩), fun j => ?_⟩
  have e : (SymPlGH.orderedPortVertexEquiv ports).symm (.inl (lp j)) = .inl j := by
    rw [Equiv.symm_apply_eq, SymPlGH.orderedPortVertexEquiv_port, hlp]
  have t := htr j
  simp only [extendRows, SymPlGH.orderedPortVertexEquiv_port, hlp, Sum.elim_inl] at t
  simp only [Y, e, t]

end Plane

/-! ### The value of a native gadget as a sum of the parity core -/

/-- **The hypotheses of Lemma 13.7 on a native presentation** of `C = (i^{xy})` on
`ℤ/4` with sides: the block is `i^{xy}` under the embedding, the two shore orders (the period) and
all grades are even, so that no weight sits at an odd degree class, and every field depends on the
colour modulo `2` only. -/
structure EvenWeightsData (P : Presentation 4 4) (R : ResiduePalette P)
    (embed : P.field.K →+* ℂ) : Prop where
  block : ∀ x y, embed (P.block x y) = phase x y
  leftOrder_even : Even R.leftOrder
  rightOrder_even : Even R.rightOrder
  leftGrade_even : ∀ i, Even (R.left_grade i)
  rightGrade_even : ∀ i, Even (R.right_grade i)
  leftField : ∀ i x, embed (P.leftFields.get i (x + 2)) = embed (P.leftFields.get i x)
  rightField : ∀ i x, embed (P.rightFields.get i (x + 2)) = embed (P.rightFields.get i x)

variable {P : Presentation 4 4} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

/-- The embedded weight of a mark list. -/
def markWeight {n : ℕ} (embed : P.field.K →+* ℂ) (read : Fin n → Fin 4 → P.field.K)
    (marks : List (Fin n)) (x : ZMod 4) : ℂ :=
  embed ((marks.map fun mark => read mark x).prod)

theorem embed_pinnedMarkWeight {n : ℕ} (read : Fin n → Fin 4 → P.field.K) (marks : List (Fin n))
    (pin : Option (Fin 4)) (x : Fin 4) :
    embed (pinnedMarkWeight read marks pin x) = pinWeight (markWeight embed read marks) pin x := by
  unfold pinnedMarkWeight pinWeight markWeight
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · exact map_zero embed

theorem markWeight_periodic {n : ℕ} (read : Fin n → Fin 4 → P.field.K)
    (hread : ∀ i x, embed (read i (x + 2)) = embed (read i x)) (marks : List (Fin n)) (x : ZMod 4) :
    markWeight embed read marks (x + 2) = markWeight embed read marks x := by
  unfold markWeight
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => hread i x

section Left

variable {k : ℕ} {word : Fin k → Bool} (G : ResidueBoundaryGadget R word)
  {lp : Fin k → Fin G.input.graph.val.leftVertices}

/-- The pins of a native gadget with ports on the left shore, at left colours `a`. -/
def leftPinOf (a : Fin k → Fin 4) (v : Fin G.input.graph.val.leftVertices) : Option (ZMod 4) :=
  (portState G.ports (fun j => (.inl (a j) : Fin 4 ⊕ Fin 4)) (.inl v)).bind leftState

theorem rightPin_none (a : Fin k → Fin 4) (c : Fin G.input.graph.val.rightVertices) :
    (portState G.ports (fun j => (.inl (a j) : Fin 4 ⊕ Fin 4)) (.inr c)).bind rightState = none := by
  unfold portState
  split_ifs <;> rfl

/-- **The embedded value of a native gadget with left ports** is the sum of the parity core. -/
theorem embed_tensor_left (hword : ∀ i, word i = false)
    (hblock : ∀ x y, embed (P.block x y) = phase x y)
    (a : Fin k → Fin 4) :
    embed (G.tensor fun j => .inl (a j)) =
      gadgetSum (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
        (colOf G.input.graph.val (Classical.choose G.input.graph.property))
        (fun v => markWeight embed P.leftFields.get (G.input.leftMarks v))
        (fun c => markWeight embed P.rightFields.get (G.input.rightMarks c))
        (leftPinOf G a) := by
  unfold ResidueBoundaryGadget.tensor
  split_ifs with ht
  swap
  · exact absurd (fun i => by rw [hword]; rfl) ht
  unfold FieldedInput.pinnedValue weightedEdgeTableValue gadgetSum
  simp only [map_sum, map_mul, map_prod, embed_pinnedMarkWeight, rightPin_none, hblock]
  rfl

theorem leftPinOf_port (hlp : ∀ j, G.ports j = .inl (lp j)) (a : Fin k → Fin 4) (j : Fin k) :
    leftPinOf G a (lp j) = some (a j) := by
  unfold leftPinOf portState
  have hex : ∃ i, G.ports i = .inl (lp j) := ⟨j, hlp j⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have : Classical.choose hex = j := G.ports.injective ((Classical.choose_spec hex).trans (hlp j).symm)
  rw [this]
  rfl

theorem leftPinOf_off (hlp : ∀ j, G.ports j = .inl (lp j)) (a : Fin k → Fin 4)
    (v : Fin G.input.graph.val.leftVertices) (hv : v ∉ Set.range lp) : leftPinOf G a v = none := by
  unfold leftPinOf portState
  have hno : ¬ ∃ i, G.ports i = .inl v := by
    rintro ⟨i, hi⟩
    rw [hlp] at hi
    exact hv ⟨i, Sum.inl.inj hi⟩
  rw [dite_eq_right_of_eq_false (eq_false hno)]
  rfl

end Left

/-! ### Even degrees -/

theorem even_sum_of_even {n : ℕ} (grade : Fin n → ℕ) (h : ∀ i, Even (grade i)) (marks : List (Fin n)) :
    Even (marks.map grade).sum := by
  induction marks with
  | nil => exact ⟨0, rfl⟩
  | cons a t ih => rw [List.map_cons, List.sum_cons]; exact (h a).add ih

theorem even_of_mod_eq {d s n : ℕ} (hn : Even n) (hs : Even s) (h : s % n = d % n) : Even d := by
  have h2 : 2 ∣ n := even_iff_two_dvd.mp hn
  rw [Nat.even_iff] at hs ⊢
  rw [← Nat.mod_mod_of_dvd d h2, ← h, Nat.mod_mod_of_dvd s h2, hs]

theorem even_of_cast_sub_eq_zero {d s n : ℕ} (hn : Even n) (hs : Even s)
    (h : (d : ZMod n) - (s : ZMod n) = 0) : Even d :=
  even_of_mod_eq hn hs ((ZMod.natCast_eq_natCast_iff' s d n).mp (sub_eq_zero.mp h).symm)

variable {k : ℕ} {word : Fin k → Bool} (G : ResidueBoundaryGadget R word)
  (hword : ∀ i, word i = false)

include hword in
/-- With even orders and grades, every vertex of a native gadget whose ports are all neutral on the
left shore has even degree. -/
theorem even_shoreDegree (hd : EvenWeightsData P R embed)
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

include hword in
/-- **The parity property of a native gadget** with its ports neutral on the left shore, for the
presentation of Lemma 13.7: if the colours modulo `2` at which its embedded tensor is
not zero separate any two ports, the tensor does not depend on the bits `x₁` of the ports. -/
theorem parityProperty_left (hd : EvenWeightsData P R embed)
    (neutral : ∀ i, R.CurrentNeutral false (G.portCurrent i)) :
    ParityProperty (Equiv.refl (ZMod 4)) fun a : Fin k → ZMod 4 => embed (G.tensor fun j => .inl (a j)) := by
  have hl : ∀ j, ∃ v, G.ports j = .inl v := by
    intro j
    have t := G.typed j
    rw [hword] at t
    generalize G.ports j = w at t
    rcases w with v | v
    · exact ⟨v, rfl⟩
    · exact absurd t (by simp [shoreSide])
  choose lp hlp using hl
  have heven := even_shoreDegree G hword hd neutral
  have key := parityProperty_gadgetSum (row := rowOf G.input.graph.val (Classical.choose G.input.graph.property))
    (col := colOf G.input.graph.val (Classical.choose G.input.graph.property)) lp (leftPinOf G)
    (fun a j => leftPinOf_port G hlp a j) (fun a v hv => leftPinOf_off G hlp a v hv)
    (m := fun v => markWeight embed P.leftFields.get (G.input.leftMarks v))
    (fun v x => markWeight_periodic _ hd.leftField _ x)
    (w := fun c => markWeight embed P.rightFields.get (G.input.rightMarks c))
    (fun c y => markWeight_periodic _ hd.rightField _ y)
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
  have eq : (fun a : Fin k → ZMod 4 => embed (G.tensor fun j => .inl (a j))) =
      fun a => gadgetSum (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
        (colOf G.input.graph.val (Classical.choose G.input.graph.property))
        (fun v => markWeight embed P.leftFields.get (G.input.leftMarks v))
        (fun c => markWeight embed P.rightFields.get (G.input.rightMarks c)) (leftPinOf G a) :=
    funext fun a => embed_tensor_left G hword hd.block a
  rw [eq]
  exact key

/-! ### Transfer of the parity property -/

theorem comp_shiftLeg {ι : Type} (e : ι ≃ ZMod 4) {n : ℕ} (u : Fin n → ι) (i : Fin n) :
    (fun j => e (shiftLeg e u i j)) = shiftLeg (Equiv.refl (ZMod 4)) (fun j => e (u j)) i := by
  funext j
  by_cases h : j = i
  · subst h; simp [shiftLeg]
  · simp [shiftLeg, Function.update_of_ne h]

/-- The parity property passes to a nonzero multiple read through a numbering of the colours. -/
theorem parityProperty_of_read {ι : Type} (e : ι ≃ ZMod 4) {n : ℕ} {g : (Fin n → ZMod 4) → ℂ}
    {f : (Fin n → ι) → ℂ} (hg : ParityProperty (Equiv.refl (ZMod 4)) g) {c : ℂ} (hc : c ≠ 0)
    (read : ∀ u, g (fun j => e (u j)) = c * f u) : ParityProperty e f := by
  intro sep u i
  have sep' : SupportSeparates (Equiv.refl (ZMod 4)) g := by
    intro a b hab
    obtain ⟨v, hv, hb⟩ := sep a b hab
    exact ⟨fun j => e (v j), by rw [read]; exact mul_ne_zero hc hv, hb⟩
  have h := hg sep' (fun j => e (u j)) i
  rw [← comp_shiftLeg, read, read] at h
  exact mul_left_cancel₀ hc h

/-! ### The labels of the colour wire on the left shore -/

/-- Add `2` to a colour of either shore. -/
def shiftColour : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4 := Sum.map (· + 2) (· + 2)

/-- The translation by `2` on the colours of a wire: `X²` for the translation `X` by one. -/
def wireTranslationTwo {I : Type} (colour : I ↪ Fin 4 ⊕ Fin 4) : Matrix I I ℂ :=
  Matrix.of fun i j => if colour j = shiftColour (colour i) then 1 else 0

theorem channelContour_false (i : Fin (2 + 2)) :
    operatorContour (MarkedRectangularOperator.neutralChannelWord false)
      (MarkedRectangularOperator.neutralChannelWord false) i = false := by
  fin_cases i <;> rfl

theorem neutral_of_operator {side : Bool}
    (G : MarkedRectangularOperator R (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side) (fun _ => 0) (fun _ => 0))
    (i : Fin (2 + 2)) : R.CurrentNeutral side (G.gadget.portCurrent i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h := G.entry j.rev
    rw [Fin.rev_rev, add_zero] at h
    fin_cases j <;> exact h
  · have h := G.exit j
    rw [sub_zero] at h
    fin_cases j <;> exact h

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {colour : I ↪ Fin 4 ⊕ Fin 4}

theorem codePlacement_entry {side : Bool} (C : NativeUniformCodeModel R side colour embed)
    (G : MarkedRectangularOperator R (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side) (fun _ => 0) (fun _ => 0))
    (s : P.field.K)
    (read : (G.table.submatrix (physicalChannelNumbering colour)
      (physicalChannelNumbering colour)).map embed = embed s • C.split.commutantChannel)
    (p q : I × I) :
    embed (G.gadget.tensor ![colour q.2, colour q.1, colour p.1, colour p.2]) =
      embed s * C.split.commutantChannel p q := by
  have h := congrFun (congrFun read p) q
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [← h]
  change embed (G.gadget.tensor _) = embed (G.gadget.tensor _)
  congr 2
  funext i
  fin_cases i <;> rfl

/-- **The labels of the colour wire for even weights read modulo two**, on the left shore
(Section 13.4, Lemma 13.7): for `C = (i^{xy})` on `ℤ/4` with sides, even period, no weight
at the odd degree classes and weights depending on the colour modulo `2`, under finite type at the
four-leg neutral contour, the span of the atoms of the code of the least expectation lies in the
span of the identity and of the translation by `2`: at most two labels, and if two, the cosets of
`{0, 2}`. -/
theorem code_le_span_wireTranslationTwo_left (hd : EvenWeightsData P R embed)
    (complete : ∀ x, shoreSide x = false → x ∈ Set.range colour)
    (C : NativeUniformCodeModel R false colour embed)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour
      (MarkedRectangularOperator.neutralChannelWord false)
      (MarkedRectangularOperator.neutralChannelWord false))).Finite) :
    C.codeAtoms.code ≤ Submodule.span ℂ {(1 : Matrix I I ℂ), wireTranslationTwo colour} := by
  obtain ⟨G, s, live, read⟩ := C.codePlacement
  have entry := codePlacement_entry C G s read
  have embedLive : embed s ≠ 0 := (map_ne_zero embed).mpr live
  have typed : ∀ i, shoreSide (colour i) = false := by
    intro i
    by_contra wrong
    have e := entry (i, i) (i, i)
    have zero : G.gadget.tensor ![colour i, colour i, colour i, colour i] = 0 := by
      unfold ResidueBoundaryGadget.tensor
      exact ite_eq_right fun all => wrong ((all 0).trans (channelContour_false 0))
    rw [zero, map_zero] at e
    exact C.commutantChannel_diag_ne_zero i ((mul_eq_zero.mp e.symm).resolve_left embedLive)
  have hl : ∀ i, ∃ x : Fin 4, colour i = .inl x := by
    intro i
    have t := typed i
    generalize colour i = w at t
    rcases w with x | x
    · exact ⟨x, rfl⟩
    · exact absurd t (by simp [shoreSide])
  choose col hcol using hl
  have bij : Function.Bijective col := by
    refine ⟨fun i j h => colour.injective (by rw [hcol, hcol, h]), fun x => ?_⟩
    obtain ⟨i, hi⟩ := complete (.inl x) rfl
    exact ⟨i, Sum.inl.inj ((hcol i).symm.trans hi)⟩
  let e : I ≃ ZMod 4 := Equiv.ofBijective col bij
  have he : ∀ i, colour i = .inl (e i) := hcol
  have trans : translationTwo e = wireTranslationTwo colour := by
    ext i j
    simp only [translationTwo, wireTranslationTwo, Matrix.of_apply, he]
    show (if e j = e i + 2 then (1 : ℂ) else 0) = if Sum.inl (e j) = Sum.inl (e i + 2) then 1 else 0
    simp only [Sum.inl.injEq]
  have hd0 : (C.split.size C.codeVacuum : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (C.split.size_pos _).ne'
  have par : ParityProperty e (adjacentTensor C.codeAtoms) := by
    refine parityProperty_of_read e (parityProperty_left G.gadget channelContour_false hd
      (neutral_of_operator G)) (div_ne_zero embedLive hd0) fun u => ?_
    have h := entry (u 2, u 3) (u 1, u 0)
    have lhs : (G.gadget.tensor fun j => .inl (e (u j))) =
        G.gadget.tensor ![colour (u 0), colour (u 1), colour (u 2), colour (u 3)] := by
      congr 1
      funext j
      fin_cases j <;> simp [he]
    rw [lhs, h, NativeUniformCodeModel.commutantChannel_apply]
    simp only [adjacentTensor, NativeUniformCodeModel.codeAtoms_P, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs : star (C.split.codeAtom a (u 1) (u 0)) = C.split.codeAtom a (u 0) (u 1) := by
      have := congrFun (congrFun (C.split.codeAtom_hermitian a).eq (u 0)) (u 1)
      simpa [Matrix.conjTranspose_apply] using this
    rw [hs]
    field_simp
  rw [← trans]
  exact Separation.code_le_span_translationTwo C.codeAtoms (C.codeAtoms_flatInput finite) par

end SymPlGH.Paper.EvenWeights
