module

public import SymPlGH.Evaluation.Odd.Record.Assembly

/-!
# The table of every instance (Section 15: reduction to admitted instances, Lemma 15.18)

The odd record evaluation (`OddRecordEvaluation`) gives the table `F` of an *admitted* instance
(`IsAdmitted`): a legal input of the local palette (with coefficients in the record field) whose
graph is connected, has at least one edge, and has no vertex at which the product of the weights of
its list is the zero function. This file gives the table of every legal input:

* for an admitted instance it is the table of the evaluation;
* for any other instance it is the product of the tables of its connected components, each read
  on its own block of labels (disjoint sets of labels, concatenated in the order of the
  components), where a component with an edge contributes its table and a component without an
  edge contributes its value; and it is zero if the product of the weights vanishes at some
  vertex.

* `everyInstanceTable`, `everyInstanceArity`, `everyInstanceKind`: the table, the number of its
  labels and the kind of each label, for every instance;
* `everyInstanceTable_of_admitted`, `everyInstanceTable_of_not_admitted`,
  `everyInstanceTable_of_zeroState`, `componentData_of_edgeless`,
  `componentAdmitted_of_edge`: the table is the one described above;
* `everyInstance_value` (**Lemma 15.18, the value**): for every instance,
  `Z(G) = √n^{|E|} ∑_z F(z)`;
* `everyInstanceTable_gate` (**Lemma 15.18, the gate**): `F(z) = 0` unless every label of `z` is
  a block of its kind;
* `edges_eq_sum_components`: the numbers of edges of the components add up to that of the instance;
* `connectedLaw_of_connected`, `component_connected`, `connected_iff_one_component`: a connected
  instance with an edge is read by the odd record evaluation, every component is connected, and an
  instance with an edge is connected exactly when it has one component.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
open scoped BigOperators Classical

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} (E : OddRecordEvaluation D period)

/-- An instance: a legal input of the local palette, read in the record field. -/
abbrev Instance := ResidueInput (recordPalette D period E.ι)

/-- The value of an instance, read in the record field. -/
abbrev instanceValue (x : Instance E) : E.L.K :=
  fieldedValue (recordPresentation D E.ι) x.val

/-- The number of edges of an instance. -/
abbrev instanceEdges (x : Instance E) : ℕ := x.val.graph.val.edges.length

/-- The graph of an instance. -/
abbrev instanceGraph (x : Instance E) :=
  x.val.graph.val.toGraph (Classical.choose x.val.graph.property)

/-- **A connected instance**: any two vertices of its graph are joined by a path of edges. -/
def IsConnected (x : Instance E) : Prop := (instanceGraph E x).Preconnected

/-- **Admitted instances**: the graph is connected and has at least one edge, and at no vertex is
the product of the weights of its list the zero function. -/
def IsAdmitted (x : Instance E) : Prop :=
  0 < instanceEdges E x ∧ IsConnected E x ∧ ¬ x.val.HasZeroMarkState

section Connected

open PlanarCounting.Statement
open SymPlGH.Algorithm.Pfaffian (EndpointStep)
open SymPlGH.Bridge SymPlGH.Record

/-- Connectedness of a plane input is the equivalence closure of its endpoint steps. -/
theorem preconnected_iff_completionConnected (g : PlaneInput) :
    (g.val.toGraph (Classical.choose g.property)).Preconnected ↔ ∀ u v, g.CompletionConnected u v := by
  let G := g.val.toGraph (Classical.choose g.property)
  constructor
  · intro hc u v
    induction hc u v with
    | refl => exact Relation.EqvGen.refl _
    | tail _ step ih =>
      obtain ⟨e, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩ := step
      · exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ⟨e, hs, hd⟩)
      · exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e, hs, hd⟩))
  · intro hc u v
    have path := hc u v
    change Relation.EqvGen (EndpointStep G.src G.dst) u v at path
    rw [← Relation.EqvGen.reflTransGen_symmGen] at path
    apply Relation.ReflTransGen.mono _ u v path
    intro a b step
    rcases step with ⟨e, src, dst⟩ | ⟨e, src, dst⟩
    · exact ⟨e, Or.inl ⟨src, dst⟩⟩
    · exact ⟨e, Or.inr ⟨src, dst⟩⟩

private theorem preconnected_incident' {V F : Type} (G : MultiGraph V F)
    (connected : G.Preconnected) (edge : F) (v : V) :
    ∃ e, G.src e = v ∨ G.dst e = v := by
  by_contra absent
  have stays (u : V) (walk : Relation.ReflTransGen G.EdgeStep v u) : u = v := by
    induction walk with
    | refl => rfl
    | tail _ step same =>
      rcases step with ⟨e,⟨src,_⟩ | ⟨_,dst⟩⟩
      · exact (absent ⟨e,Or.inl (src.trans same)⟩).elim
      · exact (absent ⟨e,Or.inr (dst.trans same)⟩).elim
  exact absent ⟨edge,Or.inl (stays _ (connected v (G.src edge)))⟩

/-- A connected instance with an edge has a connected plane map covering its vertices, which is
the hypothesis under which the odd record evaluation reads it. -/
theorem connectedLaw_of_connected (x : Instance E) (h : 0 < instanceEdges E x)
    (hc : IsConnected E x) : ResidueConnectedLaw (recordPalette D period E.ι) ⟨x, h⟩ := by
  let part := x.val.graph
  refine ⟨?_, ?_⟩
  · let g := part.toOrdinaryInput
    let valid := Classical.choose g.property
    have ordinaryEdges : 0 < g.val.edges.length := by
      change 0 < (part.val.edges.map _).length
      rwa [List.length_map]
    have vertices : 0 < g.val.vertices :=
      (Nat.zero_le _).trans_lt ((g.val.toGraph valid).src ⟨0,ordinaryEdges⟩).isLt
    have ordinary : (g.val.toGraph valid).Preconnected := by
      let good := Classical.choose part.property
      change (part.val.toOrdinaryCode.toGraph (part.val.toOrdinaryCode_valid good)).Preconnected
      rw [part.val.toOrdinaryGraph_eq_relabel good]
      exact (show (part.val.toGraph good).Preconnected from hc).relabel finSumFinEquiv part.val.edgeEquiv
    have support := g.val.sourceSupport_connected valid ordinary vertices
    change (g.val.computedMap valid).IsPlane
    exact SymPlGH.Medial.computedRotationMap_isPlane g.val.toPlanarHomMixedCode
      ((g.val.toPlanarHomMixedCode_planarValid_iff valid).mpr (Classical.choose_spec g.property)) support
      (by simpa [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode] using ordinaryEdges)
  · let G := part.val.toGraph (Classical.choose part.property)
    change HasOriginalIncidences part
    intro v
    obtain ⟨e,src | dst⟩ := preconnected_incident' G hc ⟨0,h⟩ v
    · exact ⟨publicBlockEdgeDart part e true,(publicBlockEdgeDart_host part e true).trans src⟩
    · exact ⟨publicBlockEdgeDart part e false,(publicBlockEdgeDart_host part e false).trans dst⟩

/-- Every numbered component of an instance is connected. -/
theorem component_connected (x : Instance E) (i : Fin x.val.graph.completionComponentParts.length) :
    IsConnected E (residueNumberedComponent (recordPalette D period E.ι) x i) := by
  let g := x.val.graph
  let S := g.completionComponentSelection i
  let earlier := S.code.toGraph S.code_valid
  have connected : earlier.Preconnected := by
    intro u v
    have path := g.completionComponentSelection_connected i u v
    rw [← Relation.EqvGen.reflTransGen_symmGen] at path
    apply Relation.ReflTransGen.mono _ u v path
    intro a b step
    rcases step with ⟨e,src,dst⟩ | ⟨e,src,dst⟩
    · exact ⟨e,Or.inl ⟨src,dst⟩⟩
    · exact ⟨e,Or.inr ⟨src,dst⟩⟩
  have read := connected.relabel (g.numberedComponentSiteEquiv i).symm (g.numberedComponentEdgeEquiv i).symm
  exact Eq.mp (congrArg MultiGraph.Preconnected (g.numberedComponent_relabel i)) read

/-- A plane input with an edge is connected exactly when it has one component. -/
theorem planeInput_connected_iff_one_component (g : PlaneInput) (h : 0 < g.val.edges.length) :
    (g.val.toGraph (Classical.choose g.property)).Preconnected ↔
      g.completionComponentParts.length = 1 := by
  rw [preconnected_iff_completionConnected g]
  have own (i : Fin g.completionComponentParts.length) :
      (g.completionVertexNumber (g.completionComponentAnchor i)).val ∈ g.completionComponentParts.get i :=
    (g.completionComponentParts_mem_iff_connected_anchor i _).mpr (Relation.EqvGen.refl _)
  constructor
  · intro hc
    let v0 := (g.val.toGraph (Classical.choose g.property)).src ⟨0, h⟩
    obtain ⟨i0, _, _⟩ := g.existsUnique_completionComponent v0
    have hall (i j : Fin g.completionComponentParts.length) : i = j := by
      obtain ⟨k, _, hk⟩ := g.existsUnique_completionComponent (g.completionComponentAnchor j)
      have hi := (g.completionComponentParts_mem_iff_connected_anchor i
        (g.completionComponentAnchor j)).mpr (hc _ _)
      exact (hk i hi).trans (hk j (own j)).symm
    have hpos : 0 < g.completionComponentParts.length := i0.pos
    by_contra hne
    have h2 : 1 < g.completionComponentParts.length := by omega
    exact absurd (hall ⟨0, hpos⟩ ⟨1, h2⟩) (by simp [Fin.ext_iff])
  · intro h1 u v
    obtain ⟨iu, hu, _⟩ := g.existsUnique_completionComponent u
    obtain ⟨iv, hv, _⟩ := g.existsUnique_completionComponent v
    have hsame : iu = iv := Fin.ext (by have := iu.isLt; have := iv.isLt; omega)
    subst hsame
    have cu := (g.completionComponentParts_mem_iff_connected_anchor iu u).mp hu
    have cv := (g.completionComponentParts_mem_iff_connected_anchor iu v).mp hv
    exact Relation.EqvGen.trans _ _ _ cu (Relation.EqvGen.symm _ _ cv)

/-- **An instance with an edge is connected exactly when it has one component.** -/
theorem connected_iff_one_component (x : Instance E) (h : 0 < instanceEdges E x) :
    IsConnected E x ↔ x.val.graph.completionComponentParts.length = 1 :=
  planeInput_connected_iff_one_component x.val.graph h

end Connected

/-- The context of the odd record evaluation of an admitted instance. -/
def admittedContext (x : Instance E) (h : IsAdmitted E x) : OddContext D period E.ι :=
  ⟨⟨⟨x, h.1⟩, connectedLaw_of_connected E x h.1 h.2.1⟩, h.2.2⟩

@[simp] theorem admittedContext_val (x : Instance E) (h : IsAdmitted E x) :
    (admittedContext E x h).val.val.val = x := rfl

theorem oddValue_admittedContext (x : Instance E) (h : IsAdmitted E x) :
    oddValue E.ι (admittedContext E x h) = instanceValue E x := rfl

theorem edgeCount_admittedContext (x : Instance E) (h : IsAdmitted E x) :
    edgeCount (admittedContext E x h) = instanceEdges E x := rfl

/-- A table with its number of labels and the kind of each label. -/
abbrev LabelledTable := Σ n : ℕ, ((Fin n → Fin E.d) → E.L.K) × (Fin n → Fin E.kinds)

/-- The table of a component: the table of the evaluation if it is admitted, and otherwise the
constant table without labels whose one entry is its value. -/
def componentData (y : Instance E) : LabelledTable E :=
  if h : IsAdmitted E y then
    ⟨compiledArity E.compilation (admittedContext E y h),
      compiledRecord E.compilation E.laws E.code (admittedContext E y h),
      E.kindOf (admittedContext E y h)⟩
  else ⟨0, fun _ => instanceValue E y, Fin.elim0⟩

theorem componentData_of_admitted (y : Instance E) (h : IsAdmitted E y) :
    componentData E y = ⟨compiledArity E.compilation (admittedContext E y h),
      compiledRecord E.compilation E.laws E.code (admittedContext E y h),
      E.kindOf (admittedContext E y h)⟩ := dite_eq_left_of_eq_true (eq_true h)

theorem componentData_of_not_admitted (y : Instance E) (h : ¬ IsAdmitted E y) :
    componentData E y = ⟨0, fun _ => instanceValue E y, Fin.elim0⟩ := dite_eq_right_of_eq_false (eq_false h)

/-- The numbered connected components of an instance. -/
abbrev component (x : Instance E) (i : Fin x.val.graph.completionComponentParts.length) :
    Instance E :=
  residueNumberedComponent (recordPalette D period E.ι) x i

/-- The block of labels of the `i`-th component inside a labelling of the concatenation. -/
def block (x : Instance E) {α : Type} (z : Fin (∑ i, (componentData E (component E x i)).1) → α)
    (i : Fin x.val.graph.completionComponentParts.length) :
    Fin (componentData E (component E x i)).1 → α :=
  fun j => z (finSigmaFinEquiv ⟨i, j⟩)

/-- The table of an instance that is not admitted: the product of the tables of its components on
disjoint blocks of labels, and zero if the product of the weights vanishes at some vertex. -/
def productData (x : Instance E) : LabelledTable E :=
  ⟨∑ i, (componentData E (component E x i)).1,
    fun z => if x.val.HasZeroMarkState then 0
      else ∏ i, (componentData E (component E x i)).2.1 (block E x z i),
    fun k => (componentData E (component E x (finSigmaFinEquiv.symm k).1)).2.2
      (finSigmaFinEquiv.symm k).2⟩

/-- The labelled table of every instance. -/
def instanceData (x : Instance E) : LabelledTable E :=
  if IsAdmitted E x then componentData E x else productData E x

/-- **The number of labels of the table of an instance.** -/
def everyInstanceArity (x : Instance E) : ℕ := (instanceData E x).1

/-- **The table `F` of every instance** (Section 15, reduction to admitted instances). -/
def everyInstanceTable (x : Instance E) : (Fin (everyInstanceArity E x) → Fin E.d) → E.L.K :=
  (instanceData E x).2.1

/-- The kind of each label of the table of an instance. -/
def everyInstanceKind (x : Instance E) : Fin (everyInstanceArity E x) → Fin E.kinds :=
  (instanceData E x).2.2

/-- For an admitted instance the table is the table of the odd record evaluation, with its kinds. -/
theorem everyInstanceTable_of_admitted (x : Instance E) (h : IsAdmitted E x) :
    instanceData E x = ⟨compiledArity E.compilation (admittedContext E x h),
      compiledRecord E.compilation E.laws E.code (admittedContext E x h),
      E.kindOf (admittedContext E x h)⟩ := by
  rw [instanceData, ite_eq_left h, componentData_of_admitted E x h]

/-- For an instance that is not admitted the table is the product over the components. -/
theorem everyInstanceTable_of_not_admitted (x : Instance E) (h : ¬ IsAdmitted E x) :
    instanceData E x = productData E x := by
  rw [instanceData, ite_eq_right h]

/-- An instance with a vertex at which the product of the weights vanishes has the zero table. -/
theorem everyInstanceTable_of_zeroState (x : Instance E) (h : x.val.HasZeroMarkState)
    (z : Fin (everyInstanceArity E x) → Fin E.d) : everyInstanceTable E x z = 0 := by
  have hna : ¬ IsAdmitted E x := fun ha => ha.2.2 h
  revert z
  unfold everyInstanceTable everyInstanceArity
  rw [everyInstanceTable_of_not_admitted E x hna]
  intro z
  exact ite_eq_left h

/-- A component without an edge contributes its value, with no labels. -/
theorem componentData_of_edgeless (y : Instance E) (h : instanceEdges E y = 0) :
    componentData E y = ⟨0, fun _ => instanceValue E y, Fin.elim0⟩ :=
  componentData_of_not_admitted E y (fun ha => by have := ha.1; omega)

/-- A zero state of a component is a zero state of the instance. -/
theorem zeroState_of_component (x : Instance E) (i : Fin x.val.graph.completionComponentParts.length)
    (h : (component E x i).val.HasZeroMarkState) : x.val.HasZeroMarkState := by
  rcases h with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact .inl ⟨_, hv⟩
  · exact .inr ⟨_, hv⟩

/-- In an instance without a zero state, every component with an edge is admitted, so that it
contributes the table of the odd record evaluation. -/
theorem componentAdmitted_of_edge (x : Instance E) (hx : ¬ x.val.HasZeroMarkState)
    (i : Fin x.val.graph.completionComponentParts.length) (h : 0 < instanceEdges E (component E x i)) :
    IsAdmitted E (component E x i) :=
  ⟨h, component_connected E x i, fun z => hx (zeroState_of_component E x i z)⟩

/-! ## The numbers of edges add up -/

/-- **The numbers of edges of the components add up to the number of edges of the instance.** -/
theorem edges_eq_sum_components (x : Instance E) :
    ∑ i, instanceEdges E (component E x i) = instanceEdges E x := by
  let g := x.val.graph
  let S := g.completionComponentSelection
  have hcomp (i : Fin g.completionComponentParts.length) :
      instanceEdges E (component E x i) = Fintype.card (S i).Edge := by
    rw [← Fintype.card_fin (instanceEdges E (component E x i))]
    exact Fintype.card_congr (g.numberedComponentEdge i)
  let src := (g.val.toGraph (Classical.choose g.property)).src
  let idx : Fin g.val.edges.length → Fin g.completionComponentParts.length := fun e =>
    Classical.choose (g.existsUnique_completionComponentSelection (src e))
  have hidx (e : Fin g.val.edges.length) (i : Fin g.completionComponentParts.length) :
      src e ∈ (S i).vertices ↔ idx e = i := by
    have spec := Classical.choose_spec (g.existsUnique_completionComponentSelection (src e))
    constructor
    · intro hm; exact (spec.2 i hm).symm
    · rintro rfl; exact spec.1
  have hcard (i : Fin g.completionComponentParts.length) :
      Fintype.card (S i).Edge = (Finset.univ.filter (fun e => idx e = i)).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hidx e i
  change ∑ i, instanceEdges E (component E x i) = g.val.edges.length
  rw [Finset.sum_congr rfl (fun i _ => (hcomp i).trans (hcard i))]
  rw [← Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (idx e))]
  simp

/-! ## Lemma 15.18 for every instance -/

/-- The value of a component, with its number of edges, from its table: `Z = √n^{|E|} ∑_z F(z)`,
for every instance whose graph, if it has an edge, is connected. -/
theorem componentData_value (y : Instance E) (hy : 0 < instanceEdges E y → IsConnected E y) :
    instanceValue E y = E.root ^ instanceEdges E y * ∑ z, (componentData E y).2.1 z := by
  by_cases ha : IsAdmitted E y
  · rw [componentData_of_admitted E y ha]
    exact compiledRecord_sum E.compilation E.laws E.code E.hr (admittedContext E y ha)
  · rw [componentData_of_not_admitted E y ha]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    by_cases he : instanceEdges E y = 0
    · rw [he, pow_zero, one_mul]
    · have hpos : 0 < instanceEdges E y := Nat.pos_of_ne_zero he
      have hz : y.val.HasZeroMarkState := by
        by_contra hz
        exact ha ⟨hpos, hy hpos, hz⟩
      rw [show instanceValue E y = 0 from fieldedValue_eq_zero_of_zeroMarkState _ hz, mul_zero]

/-- The sum over the concatenated labels of a product of block tables. -/
theorem sum_prod_block (x : Instance E) {α : Type} [Fintype α] [DecidableEq α]
    (f : ∀ i, (Fin (componentData E (component E x i)).1 → α) → E.L.K) :
    ∑ z : Fin (∑ i, (componentData E (component E x i)).1) → α, ∏ i, f i (block E x z i) =
      ∏ i, ∑ w, f i w := by
  rw [Finset.prod_univ_sum]
  let e : (Fin (∑ i, (componentData E (component E x i)).1) → α) ≃
      ((i : Fin x.val.graph.completionComponentParts.length) →
        Fin (componentData E (component E x i)).1 → α) :=
    (Equiv.arrowCongr finSigmaFinEquiv.symm (Equiv.refl α)).trans (Equiv.piCurry (fun _ _ => α))
  refine Fintype.sum_equiv e _ _ (fun z => ?_)
  apply Finset.prod_congr rfl
  intro i _
  congr 1

/-- **Lemma 15.18 (the value), for every instance**: `Z(G) = √n^{|E|} ∑_z F(z)`, with `F` the table
of the instance and `|E|` its number of edges. -/
theorem everyInstance_value (x : Instance E) :
    instanceValue E x = E.root ^ instanceEdges E x * ∑ z, everyInstanceTable E x z := by
  unfold everyInstanceTable everyInstanceArity
  by_cases ha : IsAdmitted E x
  · rw [everyInstanceTable_of_admitted E x ha]
    exact compiledRecord_sum E.compilation E.laws E.code E.hr (admittedContext E x ha)
  · rw [everyInstanceTable_of_not_admitted E x ha]
    by_cases hz : x.val.HasZeroMarkState
    · simp only [productData, ite_eq_left hz, Finset.sum_const_zero, mul_zero]
      exact fieldedValue_eq_zero_of_zeroMarkState _ hz
    · simp only [productData, ite_eq_right hz]
      have hs := sum_prod_block E x (fun i => (componentData E (component E x i)).2.1)
      change instanceValue E x = E.root ^ instanceEdges E x *
        ∑ z : Fin (∑ i, (componentData E (component E x i)).1) → Fin E.d,
          ∏ i, (componentData E (component E x i)).2.1 (block E x z i)
      rw [hs]
      have hv : instanceValue E x = ∏ i, instanceValue E (component E x i) :=
        residueValue_eq_numberedComponentsProduct _ x
      rw [hv, ← edges_eq_sum_components E x, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => componentData_value E _ (fun _ => component_connected E x i))

/-- **Lemma 15.18 (the gate), for every instance**: `F(z) = 0` unless every label of `z` is a block
of its kind. -/
theorem everyInstanceTable_gate (x : Instance E) (z : Fin (everyInstanceArity E x) → Fin E.d)
    (hz : everyInstanceTable E x z ≠ 0) (j : Fin (everyInstanceArity E x)) :
    ∃ b, E.decode (everyInstanceKind E x j) (z j) = some b := by
  have key : ∀ y : Instance E, ∀ z : Fin (componentData E y).1 → Fin E.d,
      (componentData E y).2.1 z ≠ 0 → ∀ j, ∃ b, E.decode ((componentData E y).2.2 j) (z j) = some b := by
    intro y
    by_cases ha : IsAdmitted E y
    · rw [componentData_of_admitted E y ha]
      exact E.support (admittedContext E y ha)
    · rw [componentData_of_not_admitted E y ha]
      intro _ _ j
      exact j.elim0
  revert z j
  unfold everyInstanceTable everyInstanceKind everyInstanceArity
  by_cases ha : IsAdmitted E x
  · rw [instanceData, ite_eq_left ha]
    exact key x
  · rw [instanceData, ite_eq_right ha]
    intro z hz k
    simp only [productData] at hz ⊢
    split_ifs at hz with h0
    · exact absurd rfl hz
    · have hi := Finset.prod_ne_zero_iff.mp hz (finSigmaFinEquiv.symm k).1 (Finset.mem_univ _)
      obtain ⟨b, hb⟩ := key _ _ hi (finSigmaFinEquiv.symm k).2
      refine ⟨b, ?_⟩
      have hk : block E x z (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 = z k := by
        simp only [block, Sigma.eta]
        exact congrArg z (Equiv.apply_symm_apply _ _)
      rw [← hk]
      exact hb

end SymPlGH.Paper.OddWeightEveryInstance
