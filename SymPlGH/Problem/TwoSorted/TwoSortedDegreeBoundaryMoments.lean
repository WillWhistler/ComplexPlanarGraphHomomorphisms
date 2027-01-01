module

public import SymPlGH.Problem.PinnedTwinMoments
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedPins

/-!
# The same-graph boundary comparison for a phased block

The original graph and ordered ports are retained. Only the private
vertices receive degree moments on classes. The boundary reading
keeps the exposed twin phases as an explicit invertible diagonal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open scoped Classical BigOperators

variable {field : ExactFieldPresentation} {l r c d n : ℕ}
    (D : TwinPhaseCompletionData field l r c d) {word : Fin n → Bool}

/-- An empty unary palette is the bare actual phased-block language.
Its trivial residue law allows every typed ordinary plane graph. -/
def bareBoundaryPalette : ResiduePalette D.originalPresentation where
  leftOrder := 1
  rightOrder := 1
  leftPositive := Nat.one_pos
  rightPositive := Nat.one_pos
  left_grade := fun _ => 0
  right_grade := fun _ => 0
  leftGrade_lt := fun _ => Nat.one_pos
  rightGrade_lt := fun _ => Nat.one_pos

private theorem bareLeftMarks_empty (input : FieldedInput D.originalPresentation)
    (v : Fin input.graph.val.leftVertices) : input.leftMarks v = [] :=
  List.eq_nil_iff_forall_not_mem.mpr (fun mark _ => (show Fin 0 from mark).elim0)

private theorem bareRightMarks_empty (input : FieldedInput D.originalPresentation)
    (v : Fin input.graph.val.rightVertices) : input.rightMarks v = [] :=
  List.eq_nil_iff_forall_not_mem.mpr (fun mark _ => (show Fin 0 from mark).elim0)

set_option backward.isDefEq.respectTransparency false in
private theorem bare_pinnedValue (input : FieldedInput D.originalPresentation)
    (left : Fin input.graph.val.leftVertices → Option (Fin l))
    (right : Fin input.graph.val.rightVertices → Option (Fin r)) :
    input.pinnedValue left right =
      (noFieldsInput D.originalPresentation input.graph).pinnedValue left right := by
  rw [FieldedInput.pinnedValue_eq_weightedBaseValue_pinIndicator input,
    FieldedInput.pinnedValue_eq_weightedBaseValue_pinIndicator (noFieldsInput D.originalPresentation input.graph)]
  simp only [D.bareLeftMarks_empty,D.bareRightMarks_empty,noFieldsInput,
    List.map_nil,List.prod_nil,one_mul]

/-- The same plane graph, with the canonical degree-moment label at
each private vertex and an empty field word at every terminal. -/
def degreeMomentBoundary (G : ResidueBoundaryGadget D.bareBoundaryPalette word) :
    ResidueBoundaryGadget D.completedPalette word := by
  let degree := D.degreeInput G.input.graph
  let input : FieldedInput D.completedPresentation :=
    { graph := G.input.graph
      leftMarks := fun v => if Sum.inl v ∈ Set.range G.ports then [] else degree.val.leftMarks v
      rightMarks := fun v => if Sum.inr v ∈ Set.range G.ports then [] else degree.val.rightMarks v }
  refine ⟨input,G.ports,G.typed,G.ordered,?_⟩
  constructor
  · intro v privateVertex
    change ((input.leftMarks v).map D.completedPalette.left_grade).sum % D.completedPalette.leftOrder =
      G.input.graph.val.leftDegree v % D.completedPalette.leftOrder
    obtain ⟨mark,singleton,legal⟩ := degree.property.1 v
    simp only [input,ite_eq_right privateVertex,singleton,List.map_singleton,List.sum_singleton]
    rw [Nat.mod_eq_of_lt (D.completedPalette.leftGrade_lt mark)]
    exact legal
  · intro v privateVertex
    change ((input.rightMarks v).map D.completedPalette.right_grade).sum % D.completedPalette.rightOrder =
      G.input.graph.val.rightDegree v % D.completedPalette.rightOrder
    obtain ⟨mark,singleton,legal⟩ := degree.property.2 v
    simp only [input,ite_eq_right privateVertex,singleton,List.map_singleton,List.sum_singleton]
    rw [Nat.mod_eq_of_lt (D.completedPalette.rightGrade_lt mark)]
    exact legal

/-- Project physical states to classes while keeping their shores. -/
def boundaryClass : Fin l ⊕ Fin r → Fin c ⊕ Fin d := Sum.map D.leftClass D.rightClass

/-- Boundary classes keep the shore. -/
@[simp] theorem shoreSide_boundaryClass (x : Fin l ⊕ Fin r) :
    shoreSide (D.boundaryClass x) = shoreSide x := by cases x <;> rfl

/-- The physical phase of a colour, on its shore. -/
def physicalPhase : Fin l ⊕ Fin r → field.K := Sum.elim D.leftPhase D.rightPhase

/-- Physical phases are roots of unity of the period. -/
theorem physicalPhase_pow (x : Fin l ⊕ Fin r) : D.physicalPhase x ^ D.period = 1 := by
  rcases x with a | b
  · exact D.leftPhase_pow a
  · exact D.rightPhase_pow b

/-- Physical phases are nonzero. -/
theorem physicalPhase_ne_zero (x : Fin l ⊕ Fin r) : D.physicalPhase x ≠ 0 := by
  intro zero
  have period := D.physicalPhase_pow x
  rw [zero,zero_pow D.period_pos.ne'] at period
  exact zero_ne_one period

/-- The degree of a vertex of a graph code, on its shore. -/
def boundaryVertexDegree (g : GraphCode) : ShoreVertices g → ℕ :=
  Sum.elim g.leftDegree g.rightDegree

/-- The full twin residues along the ordered ports. -/
def fullBoundaryResidues (G : ResidueBoundaryGadget D.bareBoundaryPalette word) : Fin n → Fin D.period :=
  fun i => ⟨boundaryVertexDegree G.input.graph.val (G.ports i) % D.period,
    Nat.mod_lt _ D.period_pos⟩

/-- For one fixed residue pattern the exposed phase is a fixed
nonzero multiplier at each physical assignment. -/
def boundaryPhaseGauge (residue : Fin n → Fin D.period) (colour : Fin n → Fin l ⊕ Fin r) : field.K :=
  ∏ i, D.physicalPhase (colour i) ^ (residue i).val

/-- Boundary phase gauges are nonzero. -/
theorem boundaryPhaseGauge_ne_zero (residue : Fin n → Fin D.period) (colour : Fin n → Fin l ⊕ Fin r) :
    D.boundaryPhaseGauge residue colour ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (D.physicalPhase_ne_zero (colour i)))

set_option backward.isDefEq.respectTransparency false in
private theorem degreeMomentValue_left (graph : PlaneInput)
    (v : Fin graph.val.leftVertices) (x : Fin c) :
    (((D.degreeInput graph).val.leftMarks v).map
      (fun mark => D.completedPresentation.leftFields.get mark x)).prod =
        classMoment D.leftClass D.leftPhase x (graph.val.leftDegree v) := by
  rw [(D.degreeInput graph).leftMarks_eq_literalSingleton]
  simp only [List.map_singleton,List.prod_singleton,completedPresentation,List.get_ofFn]
  change classMoment D.leftClass D.leftPhase x (D.leftResidue (D.degreeInput graph) v).val = _
  exact classMoment_eq_of_modEq D.leftClass D.leftPhase D.period D.leftPhase_pow
    (by rw [D.degreeInput_leftResidue,Nat.mod_mod]) x

set_option backward.isDefEq.respectTransparency false in
private theorem degreeMomentValue_right (graph : PlaneInput)
    (v : Fin graph.val.rightVertices) (y : Fin d) :
    (((D.degreeInput graph).val.rightMarks v).map
      (fun mark => D.completedPresentation.rightFields.get mark y)).prod =
        classMoment D.rightClass D.rightPhase y (graph.val.rightDegree v) := by
  rw [(D.degreeInput graph).rightMarks_eq_literalSingleton]
  simp only [List.map_singleton,List.prod_singleton,completedPresentation,List.get_ofFn]
  change classMoment D.rightClass D.rightPhase y (D.rightResidue (D.degreeInput graph) v).val = _
  exact classMoment_eq_of_modEq D.rightClass D.rightPhase D.period D.rightPhase_pow
    (by rw [D.degreeInput_rightResidue,Nat.mod_mod]) y

set_option backward.isDefEq.respectTransparency false in
private theorem degreeMomentBoundary_tensor_eq_classWeights
    (G : ResidueBoundaryGadget D.bareBoundaryPalette word) (colour : Fin n → Fin l ⊕ Fin r)
    (correct : ∀ i, shoreSide (colour i) = word i) :
    (D.degreeMomentBoundary G).tensor (D.boundaryClass ∘ colour) =
      G.input.graph.val.weightedBaseValue (Classical.choose G.input.graph.property) D.core
        (fun v => pinnedClassWeight D.leftClass D.leftPhase (G.input.graph.val.leftDegree v)
          (boundaryLeftPin G.ports colour v))
        (fun v => pinnedClassWeight D.rightClass D.rightPhase (G.input.graph.val.rightDegree v)
          (boundaryRightPin G.ports colour v)) := by
  let H := D.degreeMomentBoundary G
  have matching (i : Fin n) : shoreSide (colour i) = shoreSide (G.ports i) :=
    (correct i).trans (G.typed i).symm
  have correctClass (i : Fin n) : shoreSide ((D.boundaryClass ∘ colour) i) = word i := by
    simpa only [Function.comp_apply,D.shoreSide_boundaryClass] using correct i
  rw [H.tensor_eq_boundaryPins _ correctClass, FieldedInput.pinnedValue_eq_weightedBaseValue_pinIndicator]
  change G.input.graph.val.weightedBaseValue (Classical.choose G.input.graph.property) D.core _ _ = _
  congr 1
  · funext v i
    change
      ((H.input.leftMarks v).map (fun mark => D.completedPresentation.leftFields.get mark i)).prod *
        pinIndicator (boundaryLeftPin G.ports (D.boundaryClass ∘ colour) v) i =
      pinnedClassWeight D.leftClass D.leftPhase (G.input.graph.val.leftDegree v)
        (boundaryLeftPin G.ports colour v) i
    rw [show boundaryLeftPin G.ports (D.boundaryClass ∘ colour) v =
        (boundaryLeftPin G.ports colour v).map D.leftClass from boundaryLeftPin_mapClass _ _ _ _ _]
    cases pin : boundaryLeftPin G.ports colour v with
    | none =>
      have privateVertex := (boundaryLeftPin_eq_none_iff G.ports colour matching v).mp pin
      simp only [H,degreeMomentBoundary,ite_eq_right privateVertex,Option.map_none,pinIndicator,mul_one]
      exact D.degreeMomentValue_left G.input.graph v i
    | some a =>
      have terminal : Sum.inl v ∈ Set.range G.ports := by
        by_contra h
        have empty := (boundaryLeftPin_eq_none_iff G.ports colour matching v).mpr h
        rw [pin] at empty
        cases empty
      simp [H,degreeMomentBoundary,terminal,pinnedClassWeight]
  · funext v j
    change
      ((H.input.rightMarks v).map (fun mark => D.completedPresentation.rightFields.get mark j)).prod *
        pinIndicator (boundaryRightPin G.ports (D.boundaryClass ∘ colour) v) j =
      pinnedClassWeight D.rightClass D.rightPhase (G.input.graph.val.rightDegree v)
        (boundaryRightPin G.ports colour v) j
    rw [show boundaryRightPin G.ports (D.boundaryClass ∘ colour) v =
        (boundaryRightPin G.ports colour v).map D.rightClass from boundaryRightPin_mapClass _ _ _ _ _]
    cases pin : boundaryRightPin G.ports colour v with
    | none =>
      have privateVertex := (boundaryRightPin_eq_none_iff G.ports colour matching v).mp pin
      simp only [H,degreeMomentBoundary,ite_eq_right privateVertex,Option.map_none,pinIndicator,mul_one]
      exact D.degreeMomentValue_right G.input.graph v j
    | some b =>
      have terminal : Sum.inr v ∈ Set.range G.ports := by
        by_contra h
        have empty := (boundaryRightPin_eq_none_iff G.ports colour matching v).mpr h
        rw [pin] at empty
        cases empty
      simp [H,degreeMomentBoundary,terminal,pinnedClassWeight]

/-- For a correctly typed colouring, the product of the pinned phases at all vertices is the
    boundary phase gauge of the boundary residues. -/
theorem product_pinnedPhase_eq_boundaryPhaseGauge
    (G : ResidueBoundaryGadget D.bareBoundaryPalette word) (colour : Fin n → Fin l ⊕ Fin r)
    (correct : ∀ i, shoreSide (colour i) = word i) :
    ((∏ v, pinnedPhase D.leftPhase (G.input.graph.val.leftDegree v) (boundaryLeftPin G.ports colour v)) *
      ∏ v, pinnedPhase D.rightPhase (G.input.graph.val.rightDegree v) (boundaryRightPin G.ports colour v)) =
      D.boundaryPhaseGauge (D.fullBoundaryResidues G) colour := by
  let incident (v : ShoreVertices G.input.graph.val) (x : Fin l ⊕ Fin r) : field.K :=
    match v,x with
    | .inl v,.inl a => D.leftPhase a ^ G.input.graph.val.leftDegree v
    | .inr v,.inr b => D.rightPhase b ^ G.input.graph.val.rightDegree v
    | _,_ => 1
  calc
    _ = ∏ v : ShoreVertices G.input.graph.val, ((portState G.ports colour v).map (incident v)).getD 1 := by
      rw [Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl
        intro v _
        unfold boundaryLeftPin pinnedPhase
        rcases portState G.ports colour (.inl v) with _ | (a | b) <;> rfl
      · apply Finset.prod_congr rfl
        intro v _
        unfold boundaryRightPin pinnedPhase
        rcases portState G.ports colour (.inr v) with _ | (a | b) <;> rfl
    _ = ∏ i, incident (G.ports i) (colour i) := prod_portState G.ports colour incident
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      have side := (correct i).trans (G.typed i).symm
      rcases hv : G.ports i with v | v <;> rcases hc : colour i with x | x
      · simpa only [incident,hv,hc,boundaryVertexDegree,fullBoundaryResidues,physicalPhase,Sum.elim_inl] using
          pow_eq_pow_mod (G.input.graph.val.leftDegree v) (D.leftPhase_pow x)
      · simp [hv,hc,shoreSide] at side
      · simp [hv,hc,shoreSide] at side
      · simpa only [incident,hv,hc,boundaryVertexDegree,fullBoundaryResidues,physicalPhase,Sum.elim_inr] using
          pow_eq_pow_mod (G.input.graph.val.rightDegree v) (D.rightPhase_pow x)

set_option backward.isDefEq.respectTransparency false in
/-- The actual original tensor and its degree-moment class tensor
agree after the fixed diagonal and class pullback. Wrong-shore
assignments vanish on both sides. -/
theorem tensor_eq_degreeMomentBoundary (G : ResidueBoundaryGadget D.bareBoundaryPalette word)
    (colour : Fin n → Fin l ⊕ Fin r) :
    G.tensor colour =
      Mul.mul (α := field.K) (D.boundaryPhaseGauge (D.fullBoundaryResidues G) colour)
        ((D.degreeMomentBoundary G).tensor (D.boundaryClass ∘ colour)) := by
  by_cases correct : ∀ i, shoreSide (colour i) = word i
  · rw [G.tensor_eq_boundaryPins colour correct, D.bare_pinnedValue,
      D.noFieldsInput_pinnedValue_eq_classMoments,
      D.product_pinnedPhase_eq_boundaryPhaseGauge G colour correct,
      D.degreeMomentBoundary_tensor_eq_classWeights G colour correct]
    rfl
  · simp [ResidueBoundaryGadget.tensor, correct, Function.comp_apply]
    exact (mul_zero _).symm

end SymPlGH.TwoSorted.TwinPhaseCompletionData
