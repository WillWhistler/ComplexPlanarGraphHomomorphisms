module

public import SymPlGH.Paper.EvenWeightsNative

/-!
# Even weights read modulo two: native gadgets with their ports on the right shore

The mirror image of `SymPlGH.Paper.EvenWeightsNative` for a colour wire on the right shore: the
columns play the part of the rows of the parity core.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EvenWeights

open SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Paper
open scoped BigOperators Classical

section Plane

variable (input : PlaneInput) {k : ℕ} (ports : Fin k ↪ ShoreVertices input.val)

/-- A set of right vertices as a vector on the port graph, zero on the left shore. -/
def extendCols (Z : Fin input.val.rightVertices → ZMod 2)
    (u : Fin k ⊕ {v : ShoreVertices input.val // v ∉ Set.range ports}) : ZMod 2 :=
  Sum.elim (fun _ => 0) Z (SymPlGH.orderedPortVertexEquiv ports u)

theorem isAdmissible_extendCols_iff (Z : Fin input.val.rightVertices → ZMod 2) :
    IsAdmissible (portGraph input ports) (portSide input ports) 1 (extendCols input ports Z) ↔
      RowAdmissible (colOf input.val (Classical.choose input.property))
        (rowOf input.val (Classical.choose input.property)) Z := by
  constructor
  · rintro ⟨-, cols⟩ v
    have := cols ((SymPlGH.orderedPortVertexEquiv ports).symm (.inl v)) (by simp [portSide])
    simp only [portGraph_src, portGraph_dst,
      (SymPlGH.orderedPortVertexEquiv ports).symm.injective.eq_iff, reduceCtorEq, ite_false,
      add_zero, Sum.inl.injEq, extendCols, Equiv.apply_symm_apply, Sum.elim_inr] at this
    rw [Finset.sum_filter]
    simpa only [eq_comm] using this
  · intro h
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · simp only [portSide, extendCols] at hu ⊢
      generalize SymPlGH.orderedPortVertexEquiv ports u = a at hu ⊢
      rcases a with v | c
      · rfl
      · exact absurd rfl hu
    · simp only [portSide] at hu
      obtain ⟨a, ha⟩ : ∃ a, SymPlGH.orderedPortVertexEquiv ports u = a := ⟨_, rfl⟩
      rcases a with v | c
      · have hu' : u = (SymPlGH.orderedPortVertexEquiv ports).symm (.inl v) := by
          rw [← ha, Equiv.symm_apply_apply]
        subst hu'
        simp only [portGraph_src, portGraph_dst,
          (SymPlGH.orderedPortVertexEquiv ports).symm.injective.eq_iff, reduceCtorEq, ite_false,
          add_zero, Sum.inl.injEq, extendCols, Equiv.apply_symm_apply, Sum.elim_inr]
        have := h v
        rw [Finset.sum_filter] at this
        simpa only [eq_comm] using this
      · rw [ha] at hu; exact absurd rfl hu

/-- **The planar input on an official graph**, ports on the right shore: with every vertex of even
degree, the traces on the ports of admissible sets of columns are closed under pointwise
products. -/
theorem colAdmissible_trace_mul (hord : input.HasOrderedBoundary ports)
    (rp : Fin k → Fin input.val.rightVertices) (hrp : ∀ j, ports j = .inr (rp j))
    (heven : ∀ v, Even (shoreDegree input.val v))
    (Z₁ Z₂ : Fin input.val.rightVertices → ZMod 2)
    (h₁ : RowAdmissible (colOf input.val (Classical.choose input.property))
      (rowOf input.val (Classical.choose input.property)) Z₁)
    (h₂ : RowAdmissible (colOf input.val (Classical.choose input.property))
      (rowOf input.val (Classical.choose input.property)) Z₂) :
    ∃ Z, RowAdmissible (colOf input.val (Classical.choose input.property))
        (rowOf input.val (Classical.choose input.property)) Z ∧
      ∀ j, Z (rp j) = Z₁ (rp j) * Z₂ (rp j) := by
  obtain ⟨D⟩ := input.orderedDrawing_of_hasOrderedBoundary ports hord
  have hG : Nonempty (TerminalDrawing (portGraph input ports)) := ⟨TerminalDrawing.ofOrdered D⟩
  have hbip : ∀ f, portSide input ports ((portGraph input ports).src f) ≠
      portSide input ports ((portGraph input ports).dst f) := by
    intro f
    simp [portSide, portGraph_src, portGraph_dst]
  have hterm : ∀ t, portSide input ports (.inl t) = 1 := by
    intro t
    simp [portSide, hrp]
  have hev : ∀ u, Even (vertexDegree (portGraph input ports) u) := fun u => by
    rw [vertexDegree_portGraph]; exact heven _
  obtain ⟨Z, ⟨hrow, hcols⟩, htr⟩ := admissible_trace_mul (portGraph input ports) hG
    (portSide input ports) 1 hbip hterm hev
    ((isAdmissible_extendCols_iff input ports Z₁).mpr h₁)
    ((isAdmissible_extendCols_iff input ports Z₂).mpr h₂)
  let Y : Fin input.val.rightVertices → ZMod 2 :=
    fun v => Z ((SymPlGH.orderedPortVertexEquiv ports).symm (.inr v))
  have hY : extendCols input ports Y = Z := by
    funext u
    simp only [extendCols, Y]
    obtain ⟨a, ha⟩ : ∃ a, SymPlGH.orderedPortVertexEquiv ports u = a := ⟨_, rfl⟩
    rw [ha]
    rcases a with v | c
    · simp only [Sum.elim_inl]
      refine (hrow u ?_).symm
      simp [portSide, ha]
    · rw [Sum.elim_inr, ← ha, Equiv.symm_apply_apply]
  refine ⟨Y, (isAdmissible_extendCols_iff input ports Y).mp (hY ▸ ⟨hrow, hcols⟩), fun j => ?_⟩
  have e : (SymPlGH.orderedPortVertexEquiv ports).symm (.inr (rp j)) = .inl j := by
    rw [Equiv.symm_apply_eq, SymPlGH.orderedPortVertexEquiv_port, hrp]
  have t := htr j
  simp only [extendCols, SymPlGH.orderedPortVertexEquiv_port, hrp, Sum.elim_inr] at t
  simp only [Y, e, t]

end Plane

variable {P : Presentation 4 4} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

theorem pinWeight_none (m : ZMod 4 → ℂ) (x : Fin 4) : pinWeight m (none : Option (Fin 4)) x = m x := by
  unfold pinWeight
  rw [ite_eq_left (by intro b hb; cases hb)]

section Right

variable {k : ℕ} {word : Fin k → Bool} (G : ResidueBoundaryGadget R word)
  {rp : Fin k → Fin G.input.graph.val.rightVertices}

/-- The pins of a native gadget with ports on the right shore, at right colours `a`. -/
def rightPinOf (a : Fin k → Fin 4) (c : Fin G.input.graph.val.rightVertices) : Option (ZMod 4) :=
  (portState G.ports (fun j => (.inr (a j) : Fin 4 ⊕ Fin 4)) (.inr c)).bind rightState

theorem leftPin_none (a : Fin k → Fin 4) (v : Fin G.input.graph.val.leftVertices) :
    (portState G.ports (fun j => (.inr (a j) : Fin 4 ⊕ Fin 4)) (.inl v)).bind leftState = none := by
  unfold portState
  split_ifs <;> rfl

/-- **The embedded value of a native gadget with right ports** is the sum of the parity core, with
the columns as rows. -/
theorem embed_tensor_right (hword : ∀ i, word i = true)
    (hblock : ∀ x y, embed (P.block x y) = phase x y)
    (a : Fin k → Fin 4) :
    embed (G.tensor fun j => .inr (a j)) =
      gadgetSum (colOf G.input.graph.val (Classical.choose G.input.graph.property))
        (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
        (fun c => markWeight embed P.rightFields.get (G.input.rightMarks c))
        (fun v => markWeight embed P.leftFields.get (G.input.leftMarks v))
        (rightPinOf G a) := by
  unfold ResidueBoundaryGadget.tensor
  split_ifs with ht
  swap
  · exact absurd (fun i => by rw [hword]; rfl) ht
  unfold FieldedInput.pinnedValue weightedEdgeTableValue gadgetSum
  simp only [map_sum, map_mul, map_prod, embed_pinnedMarkWeight, leftPin_none, hblock]
  simp only [pinWeight_none]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have edges : ∏ f, phase (y (rowOf G.input.graph.val (Classical.choose G.input.graph.property) f))
      (x (colOf G.input.graph.val (Classical.choose G.input.graph.property) f)) =
      edgePhase (colOf G.input.graph.val (Classical.choose G.input.graph.property))
        (rowOf G.input.graph.val (Classical.choose G.input.graph.property)) x y :=
    Finset.prod_congr rfl fun f _ => phase_comm _ _
  rw [← edges, mul_right_comm]
  rfl

theorem rightPinOf_port (hrp : ∀ j, G.ports j = .inr (rp j)) (a : Fin k → Fin 4) (j : Fin k) :
    rightPinOf G a (rp j) = some (a j) := by
  unfold rightPinOf portState
  have hex : ∃ i, G.ports i = .inr (rp j) := ⟨j, hrp j⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have : Classical.choose hex = j := G.ports.injective ((Classical.choose_spec hex).trans (hrp j).symm)
  rw [this]
  rfl

theorem rightPinOf_off (hrp : ∀ j, G.ports j = .inr (rp j)) (a : Fin k → Fin 4)
    (c : Fin G.input.graph.val.rightVertices) (hc : c ∉ Set.range rp) : rightPinOf G a c = none := by
  unfold rightPinOf portState
  have hno : ¬ ∃ i, G.ports i = .inr c := by
    rintro ⟨i, hi⟩
    rw [hrp] at hi
    exact hc ⟨i, Sum.inr.inj hi⟩
  rw [dite_eq_right_of_eq_false (eq_false hno)]
  rfl

variable (hword : ∀ i, word i = true)

include hword in
/-- With even orders and grades, every vertex of a native gadget whose ports are all neutral on the
right shore has even degree. -/
theorem even_shoreDegree_right (hd : EvenWeightsData P R embed)
    (neutral : ∀ i, R.CurrentNeutral true (G.portCurrent i)) (v : ShoreVertices G.input.graph.val) :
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
    · exact absurd typed (by simp [shoreSide])
    · simp only [ite_true, Sum.elim_inr] at hn
      exact even_of_cast_sub_eq_zero hd.rightOrder_even
        (even_sum_of_even _ hd.rightGrade_even _) (by exact_mod_cast hn)
  · rcases v with w | w
    · exact even_of_mod_eq hd.leftOrder_even (even_sum_of_even _ hd.leftGrade_even _)
        (G.legal.1 w hv)
    · exact even_of_mod_eq hd.rightOrder_even (even_sum_of_even _ hd.rightGrade_even _)
        (G.legal.2 w hv)

include hword in
/-- **The parity property of a native gadget** with its ports neutral on the right shore. -/
theorem parityProperty_right (hd : EvenWeightsData P R embed)
    (neutral : ∀ i, R.CurrentNeutral true (G.portCurrent i)) :
    ParityProperty (Equiv.refl (ZMod 4)) fun a : Fin k → ZMod 4 => embed (G.tensor fun j => .inr (a j)) := by
  have hr : ∀ j, ∃ c, G.ports j = .inr c := by
    intro j
    have t := G.typed j
    rw [hword] at t
    generalize G.ports j = w at t
    rcases w with v | v
    · exact absurd t (by simp [shoreSide])
    · exact ⟨v, rfl⟩
  choose rp hrp using hr
  have heven := even_shoreDegree_right G hword hd neutral
  have key := parityProperty_gadgetSum (row := colOf G.input.graph.val (Classical.choose G.input.graph.property))
    (col := rowOf G.input.graph.val (Classical.choose G.input.graph.property)) rp (rightPinOf G)
    (fun a j => rightPinOf_port G hrp a j) (fun a v hv => rightPinOf_off G hrp a v hv)
    (m := fun c => markWeight embed P.rightFields.get (G.input.rightMarks c))
    (fun c x => markWeight_periodic _ hd.rightField _ x)
    (w := fun v => markWeight embed P.leftFields.get (G.input.leftMarks v))
    (fun v y => markWeight_periodic _ hd.leftField _ y)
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
    (colAdmissible_trace_mul G.input.graph G.ports G.ordered rp hrp heven)
  have eq : (fun a : Fin k → ZMod 4 => embed (G.tensor fun j => .inr (a j))) =
      fun a => gadgetSum (colOf G.input.graph.val (Classical.choose G.input.graph.property))
        (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
        (fun c => markWeight embed P.rightFields.get (G.input.rightMarks c))
        (fun v => markWeight embed P.leftFields.get (G.input.leftMarks v)) (rightPinOf G a) :=
    funext fun a => embed_tensor_right G hword hd.block a
  rw [eq]
  exact key

end Right

theorem channelContour_true (i : Fin (2 + 2)) :
    operatorContour (MarkedRectangularOperator.neutralChannelWord true)
      (MarkedRectangularOperator.neutralChannelWord true) i = true := by
  fin_cases i <;> rfl

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {colour : I ↪ Fin 4 ⊕ Fin 4}

/-- **The labels of the colour wire for even weights read modulo two**, on the right shore
(Section 13.4, Lemma 13.7): as `code_le_span_wireTranslationTwo_left`, for a wire of
columns. -/
theorem code_le_span_wireTranslationTwo_right (hd : EvenWeightsData P R embed)
    (complete : ∀ x, shoreSide x = true → x ∈ Set.range colour)
    (C : NativeUniformCodeModel R true colour embed)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour
      (MarkedRectangularOperator.neutralChannelWord true)
      (MarkedRectangularOperator.neutralChannelWord true))).Finite) :
    C.codeAtoms.code ≤ Submodule.span ℂ {(1 : Matrix I I ℂ), wireTranslationTwo colour} := by
  obtain ⟨G, s, live, read⟩ := C.codePlacement
  have entry := codePlacement_entry C G s read
  have embedLive : embed s ≠ 0 := (map_ne_zero embed).mpr live
  have typed : ∀ i, shoreSide (colour i) = true := by
    intro i
    by_contra wrong
    have e := entry (i, i) (i, i)
    have zero : G.gadget.tensor ![colour i, colour i, colour i, colour i] = 0 := by
      unfold ResidueBoundaryGadget.tensor
      exact ite_eq_right fun all => wrong ((all 0).trans (channelContour_true 0))
    rw [zero, map_zero] at e
    exact C.commutantChannel_diag_ne_zero i ((mul_eq_zero.mp e.symm).resolve_left embedLive)
  have hr : ∀ i, ∃ x : Fin 4, colour i = .inr x := by
    intro i
    have t := typed i
    generalize colour i = w at t
    rcases w with x | x
    · exact absurd t (by simp [shoreSide])
    · exact ⟨x, rfl⟩
  choose col hcol using hr
  have bij : Function.Bijective col := by
    refine ⟨fun i j h => colour.injective (by rw [hcol, hcol, h]), fun x => ?_⟩
    obtain ⟨i, hi⟩ := complete (.inr x) rfl
    exact ⟨i, Sum.inr.inj ((hcol i).symm.trans hi)⟩
  let e : I ≃ ZMod 4 := Equiv.ofBijective col bij
  have he : ∀ i, colour i = .inr (e i) := hcol
  have trans : translationTwo e = wireTranslationTwo colour := by
    ext i j
    simp only [translationTwo, wireTranslationTwo, Matrix.of_apply, he]
    show (if e j = e i + 2 then (1 : ℂ) else 0) = if Sum.inr (e j) = Sum.inr (e i + 2) then 1 else 0
    simp only [Sum.inr.injEq]
  have hd0 : (C.split.size C.codeVacuum : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (C.split.size_pos _).ne'
  have par : ParityProperty e (adjacentTensor C.codeAtoms) := by
    refine parityProperty_of_read e (parityProperty_right G.gadget channelContour_true hd
      (neutral_of_operator G)) (div_ne_zero embedLive hd0) fun u => ?_
    have h := entry (u 2, u 3) (u 1, u 0)
    have lhs : (G.gadget.tensor fun j => .inr (e (u j))) =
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

/-- **The labels of the colour wire for even weights read modulo two** (Section 13.4,
Lemma 13.7): for `C = (i^{xy})` on `ℤ/4` with sides, even period, no weight at the odd degree classes
and weights depending on the colour modulo `2` only, on either shore, under finite type at the
four-leg neutral contour, the span of the atoms of the code of the least expectation of the wire
lies in the span of the identity and of the translation by `2`: there are at most two labels, and
if two, they are the cosets of `{0, 2}`. -/
theorem code_le_span_wireTranslationTwo (hd : EvenWeightsData P R embed) {side : Bool}
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (C : NativeUniformCodeModel R side colour embed)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour
      (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side))).Finite) :
    C.codeAtoms.code ≤ Submodule.span ℂ {(1 : Matrix I I ℂ), wireTranslationTwo colour} := by
  cases side
  · exact code_le_span_wireTranslationTwo_left hd complete C finite
  · exact code_le_span_wireTranslationTwo_right hd complete C finite

end SymPlGH.Paper.EvenWeights
