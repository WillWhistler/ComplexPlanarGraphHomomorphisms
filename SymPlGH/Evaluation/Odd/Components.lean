module

public import SymPlGH.Problem.Fielded.FieldedNonzeroRouting

/-!
# Components and zero states of a residue input of any parity

Theorem 15.1 (in its proof the component values and the isolated-vertex sums are multiplied: the value is the
product over components, and an isolated vertex uses the sum of its field product).

The routing (`SymPlGHFieldedComponentProgram`, `SymPlGHFieldedConnectedRouting`,
`SymPlGHFieldedNonzeroRouting`) carries the even degree law of the checkerboard
evaluator. The odd evaluator receives inputs with odd degrees, so this file repeats the
same three steps for the residue law alone: the paid list of printed components, the
isolated branch, and the zero-state test. The proofs are those of the files
with `FieldedEvenLaw R` replaced by `R.Law`.

* `ResidueConnectedInput R`: a connected edgeful legal input with its plane map.
* `ResidueNonzeroConnectedInput R`: the same with every mark state nonzero.
* `residueValue_polytime_of_nonzeroConnected`: a polynomial-time solver on these inputs
  gives one on every legal input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian (EndpointStep)
open scoped BigOperators Classical

variable {l r : ℕ} {P : SymPlGH.TwoSorted.Presentation l r}

/-- The residue law survives restriction to a closed selection. -/
theorem law_restrictToComponents (R : ResiduePalette P)
    (input : FieldedInput P) (law : R.Law input)
    (S : input.graph.val.ClosedSelection (Classical.choose input.graph.property)) :
    R.Law (input.restrictToComponents S) := by
  refine ⟨?_,?_⟩
  · intro v
    change ((input.leftMarks (S.leftNumbering v).val).map R.left_grade).sum % R.leftOrder =
      S.code.leftDegree v % R.leftOrder
    exact (law.1 (S.leftNumbering v).val).trans
      (congrArg (fun a => a % R.leftOrder) (S.leftDegree v).symm)
  · intro v
    change ((input.rightMarks (S.rightNumbering v).val).map R.right_grade).sum % R.rightOrder =
      S.code.rightDegree v % R.rightOrder
    exact (law.2 (S.rightNumbering v).val).trans
      (congrArg (fun a => a % R.rightOrder) (S.rightDegree v).symm)

/-- The literal printed component of a legal input is legal. -/
def residueNumberedComponent (R : ResiduePalette P) (input : ResidueInput R)
    (i : Fin input.val.graph.completionComponentParts.length) : ResidueInput R := by
  let part := input.val.numberedComponent i
  let S := input.val.graph.completionComponentSelection i
  have old := law_restrictToComponents R input.val input.property S
  let L := input.val.graph.numberedComponentLeftEquiv i
  let H := input.val.graph.numberedComponentRightEquiv i
  refine ⟨part,⟨?_,?_⟩⟩
  · intro v
    have bound := old.1 (L v)
    change ((part.leftMarks v).map R.left_grade).sum % R.leftOrder =
      part.graph.val.leftDegree v % R.leftOrder
    exact (congrArg (fun marks => (marks.map R.left_grade).sum % R.leftOrder)
      (input.val.numberedComponent_leftMarks i v)).trans
      (bound.trans (congrArg (· % R.leftOrder) (input.val.numberedComponent_leftDegree i v)).symm)
  · intro v
    have bound := old.2 (H v)
    change ((part.rightMarks v).map R.right_grade).sum % R.rightOrder =
      part.graph.val.rightDegree v % R.rightOrder
    exact (congrArg (fun marks => (marks.map R.right_grade).sum % R.rightOrder)
      (input.val.numberedComponent_rightMarks i v)).trans
      (bound.trans (congrArg (· % R.rightOrder) (input.val.numberedComponent_rightDegree i v)).symm)

/-- The underlying input of a numbered residue component is the numbered component of the input. -/
@[simp] theorem residueNumberedComponent_val (R : ResiduePalette P) (input : ResidueInput R)
    (i : Fin input.val.graph.completionComponentParts.length) :
    (residueNumberedComponent R input i).val = input.val.numberedComponent i := rfl

/-- The value of a legal input is the product over its printed components. -/
theorem residueValue_eq_numberedComponentsProduct (R : ResiduePalette P) (input : ResidueInput R) :
    fieldedValue P input.val =
      ∏ i : Fin input.val.graph.completionComponentParts.length,
        fieldedValue P (residueNumberedComponent R input i).val := by
  let graph := input.val.graph
  let S := graph.completionComponentSelection
  have partition := GraphCode.ClosedSelection.weightedEdgeTableValue_partition
    S graph.existsUnique_completionComponentSelection (fun _ => P.block)
    (fun v x => ((input.val.leftMarks v).map (fun label => P.leftFields.get label x)).prod)
    (fun v y => ((input.val.rightMarks v).map (fun label => P.rightFields.get label y)).prod)
  refine partition.trans ?_
  apply Finset.prod_congr rfl
  intro i _
  exact (input.val.numberedComponent_value i).symm

private theorem numberedComponent_preconnected (g : PlaneInput)
    (i : Fin g.completionComponentParts.length) :
    let h := g.numberedComponentPlaneInput i
    (h.val.toGraph (Classical.choose h.property)).Preconnected := by
  let S := g.completionComponentSelection i
  let earlier := S.code.toGraph S.code_valid
  let vertices := g.numberedComponentSiteEquiv i
  let edges := g.numberedComponentEdgeEquiv i
  have connected : earlier.Preconnected := by
    intro u v
    have path := g.completionComponentSelection_connected i u v
    rw [← Relation.reflTransGen_symmGen] at path
    apply Relation.ReflTransGen.mono _ u v path
    intro a b step
    rcases step with ⟨e,src,dst⟩ | ⟨e,src,dst⟩
    · exact ⟨e,Or.inl ⟨src,dst⟩⟩
    · exact ⟨e,Or.inr ⟨src,dst⟩⟩
  have read := connected.relabel vertices.symm edges.symm
  exact Eq.mp (congrArg MultiGraph.Preconnected (g.numberedComponent_relabel i)) read

private theorem numberedComponent_toOrdinary_preconnected (g : PlaneInput)
    (i : Fin g.completionComponentParts.length) :
    let h := (g.numberedComponentPlaneInput i).toOrdinaryInput
    (h.val.toGraph (Classical.choose h.property)).Preconnected := by
  let part := g.numberedComponentPlaneInput i
  let good := Classical.choose part.property
  change (part.val.toOrdinaryCode.toGraph (part.val.toOrdinaryCode_valid good)).Preconnected
  rw [part.val.toOrdinaryGraph_eq_relabel good]
  exact (numberedComponent_preconnected g i).relabel finSumFinEquiv part.val.edgeEquiv

private theorem preconnected_incident {V E : Type} (G : MultiGraph V E)
    (connected : G.Preconnected) (edge : E) (v : V) :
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

/-- A numbered residue component with edges has an origin incident edge. -/
theorem residueNumberedComponent_incident (R : ResiduePalette P) (input : ResidueInput R)
    (i : Fin input.val.graph.completionComponentParts.length)
    (edges : 0 < (residueNumberedComponent R input i).val.graph.val.edges.length) :
    HasOriginalIncidences (residueNumberedComponent R input i).val.graph := by
  let part := input.val.graph.numberedComponentPlaneInput i
  let G := part.val.toGraph (Classical.choose part.property)
  change HasOriginalIncidences part
  intro v
  obtain ⟨e,src | dst⟩ := preconnected_incident G (numberedComponent_preconnected input.val.graph i)
    ⟨0,edges⟩ v
  · exact ⟨publicBlockEdgeDart part e true,(publicBlockEdgeDart_host part e true).trans src⟩
  · exact ⟨publicBlockEdgeDart part e false,(publicBlockEdgeDart_host part e false).trans dst⟩

/-- A numbered residue component with edges is plane. -/
theorem residueNumberedComponent_isPlane (R : ResiduePalette P) (input : ResidueInput R)
    (i : Fin input.val.graph.completionComponentParts.length)
    (edges : 0 < (residueNumberedComponent R input i).val.graph.val.edges.length) :
    (publicBlockFaceMap (residueNumberedComponent R input i).val.graph).IsPlane := by
  let part := (residueNumberedComponent R input i).val.graph
  let g := part.toOrdinaryInput
  let valid := Classical.choose g.property
  have ordinaryEdges : 0 < g.val.edges.length := by
    change 0 < (part.val.edges.map _).length
    rwa [List.length_map]
  have vertices : 0 < g.val.vertices :=
    (Nat.zero_le _).trans_lt ((g.val.toGraph valid).src ⟨0,ordinaryEdges⟩).isLt
  have support := g.val.sourceSupport_connected valid
    (numberedComponent_toOrdinary_preconnected input.val.graph i) vertices
  change (g.val.computedMap valid).IsPlane
  exact SymPlGH.Medial.computedRotationMap_isPlane g.val.toPlanarHomMixedCode
    ((g.val.toPlanarHomMixedCode_planarValid_iff valid).mpr (Classical.choose_spec g.property)) support
    (by simpa [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode] using ordinaryEdges)

/-! ## Connected and nonzero inputs -/

/-- A legal input with at least one edge. -/
abbrev ResidueEdgefulInput (R : ResiduePalette P) :=
  {input : ResidueInput R // 0 < input.val.graph.val.edges.length}

/-- The bit encoding of `ResidueEdgefulInput R`. -/
abbrev residueEdgefulInputBits (R : ResiduePalette P) : BitEncoding (ResidueEdgefulInput R) :=
  BitEncoding.restrict (residueInputBits R) (fun input => 0 < input.val.graph.val.edges.length)

/-- A connected plane map together with its coverage of the declared vertices. -/
abbrev ResidueConnectedLaw (R : ResiduePalette P) (input : ResidueEdgefulInput R) : Prop :=
  (publicBlockFaceMap input.val.val.graph).IsPlane ∧ HasOriginalIncidences input.val.val.graph

/-- A connected edgeful legal input (no parity condition). -/
abbrev ResidueConnectedInput (R : ResiduePalette P) := Subtype (ResidueConnectedLaw R)

/-- The bit encoding of `ResidueConnectedInput R`. -/
abbrev residueConnectedInputBits (R : ResiduePalette P) : BitEncoding (ResidueConnectedInput R) :=
  BitEncoding.restrict (residueEdgefulInputBits R) (ResidueConnectedLaw R)

def conditionalConnected_components (R : ResiduePalette P) (input : ResidueInput R) : Prop :=
  ∀ used : 0 < input.val.graph.val.edges.length, ResidueConnectedLaw R ⟨input,used⟩

abbrev ComponentInput (R : ResiduePalette P) := {input : ResidueInput R // conditionalConnected_components R input}

private abbrev componentInputBits (R : ResiduePalette P) : BitEncoding (ComponentInput R) :=
  BitEncoding.restrict (residueInputBits R) (conditionalConnected_components R)

def Components.numberedComponent (R : ResiduePalette P) (input : ResidueInput R)
    (i : Fin input.val.graph.completionComponentParts.length) : ComponentInput R :=
  ⟨residueNumberedComponent R input i,fun used =>
    ⟨residueNumberedComponent_isPlane R input i used,residueNumberedComponent_incident R input i used⟩⟩
open Components

private def rawRecord {R : ResiduePalette P} (input : ComponentInput R) : FieldedComponentRecord :=
  input.val.val.componentNumericRecord

private theorem rawRecord_injective (R : ResiduePalette P) :
    Function.Injective (rawRecord (R := R)) := by
  intro a b same
  apply Subtype.ext
  apply Subtype.ext
  exact FieldedInput.componentNumericRecord_injective same

private def recordPromise (R : ResiduePalette P) (raw : FieldedComponentRecord) : Prop :=
  ∃ input : ComponentInput R, rawRecord input = raw

private def rawComponents (R : ResiduePalette P) :
    Program (ResidueInput R) (List FieldedComponentRecord) (residueInputBits R)
      (listBitEncoding fieldedComponentRecordBits) :=
  (fieldedComponentRecordsProgram P).restrictInput (predicate := R.Law)

private theorem rawComponents_correct (R : ResiduePalette P) (input : ResidueInput R) :
    ∀ row ∈ (rawComponents R).run input, recordPromise R row := by
  intro row member
  change row ∈ (fieldedComponentRecordsProgram P).run input.val at member
  rw [fieldedComponentRecordsProgram_exact] at member
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
  exact ⟨numberedComponent R input i,rfl⟩

private def certifiedRawComponents (R : ResiduePalette P) :=
  (proofErasedForallListProgram (recordPromise R) fieldedComponentRecordBits).comp
    ((rawComponents R).certifyOutput (rawComponents_correct R))

private theorem certifiedRawComponents_values (R : ResiduePalette P) (input : ResidueInput R) :
    ((certifiedRawComponents R).run input).map Subtype.val = (rawComponents R).run input :=
  listSubtypeOfForall_map_val _ _ _

private def parseComponent (R : ResiduePalette P) (row : Subtype (recordPromise R)) :
    ComponentInput R := Classical.choose row.property

private theorem parseComponent_record (R : ResiduePalette P) (row : Subtype (recordPromise R)) :
    rawRecord (parseComponent R row) = row.val := Classical.choose_spec row.property

private def publicComponent (R : ResiduePalette P) :
    Program (Subtype (recordPromise R)) (ComponentInput R)
      (BitEncoding.restrict fieldedComponentRecordBits (recordPromise R)) (componentInputBits R) := by
  let read := fieldedComponentCanonicalProgram P (recordPromise R)
    (fun x => (parseComponent R x).val.val) (parseComponent_record R)
  let writer := (certifiedRecordToFieldedProgram P).comp read
  exact Program.ofPolytime _ _ (parseComponent R) (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (function := parseComponent R)
      (raw := writer.polytime)
    · intro _; rfl
    · intro row
      change (fieldedInputBits P).encode ((parseComponent R row).val.val.certifiedRecord.toFieldedInput) =
        (fieldedInputBits P).encode (parseComponent R row).val.val
      rw [FieldedInput.certifiedRecord_toFieldedInput])

private def componentsProgram (R : ResiduePalette P) :
    Program (ResidueInput R) (List (ComponentInput R))
      (residueInputBits R) (listBitEncoding (componentInputBits R)) :=
  (mapFramedList (publicComponent R)).comp (certifiedRawComponents R)

private theorem componentsProgram_exact (R : ResiduePalette P) (input : ResidueInput R) :
    (componentsProgram R).run input = List.ofFn (fun i => numberedComponent R input i) := by
  apply (rawRecord_injective R).list_map
  change (((certifiedRawComponents R).run input).map (parseComponent R)).map rawRecord = _
  rw [List.map_map]
  have read : rawRecord ∘ parseComponent R = Subtype.val :=
    funext (parseComponent_record R)
  rw [read,certifiedRawComponents_values,List.map_ofFn]
  change (fieldedComponentRecordsProgram P).run input.val =
    List.ofFn (fun i => (input.val.numberedComponent i).componentNumericRecord)
  exact fieldedComponentRecordsProgram_exact P input.val

private theorem value_eq_paidComponentsProduct (R : ResiduePalette P) (input : ResidueInput R) :
    fieldedValue P input.val =
      (((componentsProgram R).run input).map (fun part => fieldedValue P part.val.val)).prod := by
  rw [componentsProgram_exact,List.map_ofFn,List.prod_ofFn]
  exact residueValue_eq_numberedComponentsProduct R input

/-! ## Isolated sites and the connected branch -/

private abbrev F := P.field.toValueCodecPresentation
private abbrev V := valueBitEncoding (F (P := P))

private abbrev Empty (R : ResiduePalette P) (input : ComponentInput R) :=
  input.val.val.graph.val.edges = []
private abbrev Used (R : ResiduePalette P) (input : ComponentInput R) :=
  0 < input.val.val.graph.val.edges.length

private def view (R : ResiduePalette P) :
    Program (ComponentInput R) (FieldedInput P) (componentInputBits R) (fieldedInputBits P) :=
  (Program.eraseSubtype (fieldedInputBits P) R.Law).comp
    (Program.eraseSubtype (residueInputBits R) _)

private def edgeless (R : ResiduePalette P) : Program (ComponentInput R) Bool (componentInputBits R) boolBitEncoding :=
  (fieldedCheckerboardEdgelessTest P).comp (view R)

private theorem readEdgeless (R : ResiduePalette P) (input : ComponentInput R) :
    (edgeless R).run input = true ↔ Empty R input :=
  fieldedCheckerboardEdgelessTest_run P input.val.val

private theorem empty_or_used (R : ResiduePalette P) (input : ComponentInput R) :
    Empty R input ∨ Used R input := by
  by_cases empty : Empty R input
  · exact Or.inl empty
  · exact Or.inr (Nat.pos_of_ne_zero (fun zero => empty (List.length_eq_zero_iff.mp zero)))

private def classify (R : ResiduePalette P) :
    Program (ComponentInput R) ({x // Empty R x} ⊕ {x // Used R x}) (componentInputBits R)
      (sumBitEncoding (BitEncoding.restrict (componentInputBits R) (Empty R))
        (BitEncoding.restrict (componentInputBits R) (Used R))) :=
  checkerboardTaggedProgram (Program.identity (componentInputBits R)) (edgeless R) (Empty R) (Used R)
    (readEdgeless R) (empty_or_used R)

private def connectedInput (R : ResiduePalette P) (input : Subtype (Used R)) : ResidueConnectedInput R :=
  ⟨⟨input.val.val,input.property⟩,input.val.property input.property⟩

private def connectedInputProgram (R : ResiduePalette P) :
    Program (Subtype (Used R)) (ResidueConnectedInput R)
      (BitEncoding.restrict (componentInputBits R) (Used R)) (residueConnectedInputBits R) :=
  Program.ofPolytime _ _ (connectedInput R) (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (function := connectedInput R)
      (raw := (Program.identity (BitEncoding.restrict (componentInputBits R) (Used R))).polytime)
    · intro _; rfl
    · intro _; rfl)

private def isolatedValue (R : ResiduePalette P) :
    Program (Subtype (Empty R)) (F (P := P)).K (BitEncoding.restrict (componentInputBits R) (Empty R)) V :=
  ((fieldedIsolatedRowsProgram P).comp (view R)).restrictInput

private def oneValue (R : ResiduePalette P)
    (solve : Program (ResidueConnectedInput R) (F (P := P)).K (residueConnectedInputBits R) V) :
    Program (ComponentInput R) (F (P := P)).K (componentInputBits R) V :=
  (twoWaySumProgram (isolatedValue R) (solve.comp (connectedInputProgram R))).comp (classify R)

private theorem oneValue_exact (R : ResiduePalette P)
    (solve : Program (ResidueConnectedInput R) (F (P := P)).K (residueConnectedInputBits R) V)
    (correct : ∀ x : ResidueConnectedInput R, solve.run x = fieldedValue P x.val.val.val)
    (input : ComponentInput R) :
    (oneValue R solve).run input = fieldedValue P input.val.val := by
  change (twoWaySumProgram (isolatedValue R) (solve.comp (connectedInputProgram R))).run
    ((classify R).run input) = _
  by_cases empty : Empty R input
  · have tag : (classify R).run input = .inl ⟨input,empty⟩ :=
      checkerboardTaggedProgram_run_inl (Program.identity (componentInputBits R)) (edgeless R) (Empty R)
        (Used R) (readEdgeless R) (empty_or_used R) input ((readEdgeless R input).mpr empty)
    rw [tag,twoWaySumProgram_run_inl]
    exact fieldedIsolatedRowsProgram_exact P input.val.val empty
  · have used : Used R input := (empty_or_used R input).resolve_left empty
    have tag : (classify R).run input = .inr ⟨input,used⟩ :=
      checkerboardTaggedProgram_run_inr (Program.identity (componentInputBits R)) (edgeless R) (Empty R)
        (Used R) (readEdgeless R) (empty_or_used R) input (fun yes => empty ((readEdgeless R input).mp yes))
    rw [tag,twoWaySumProgram_run_inr]
    exact correct (connectedInput R ⟨input,used⟩)

/-- A polynomial-time algorithm on connected edgeful legal inputs suffices for every
legal input: the isolated sites are evaluated directly and the values multiplied. -/
theorem residueValue_polytime_of_connected (R : ResiduePalette P)
    (solve : PolytimeComputable (residueConnectedInputBits R) (valueBitEncoding P.field.toValueCodecPresentation)
      (fun x => fieldedValue P x.val.val.val)) :
    PolytimeComputable (residueInputBits R) (valueBitEncoding P.field.toValueCodecPresentation)
      (residueValue R) := by
  let value (x : ResidueConnectedInput R) : (F (P := P)).K := fieldedValue P x.val.val.val
  let solver := Program.ofPolytime (residueConnectedInputBits R) V value solve
  let all : Program (ResidueInput R) (F (P := P)).K (residueInputBits R) V :=
    (bitizedFieldListProductProgram (F (P := P))).comp
      ((mapFramedList (oneValue R solver)).comp (componentsProgram R))
  have exactResult : all.run = residueValue R := by
    funext input
    change (bitizedFieldListProductProgram (F (P := P))).run
      (((componentsProgram R).run input).map (oneValue R solver).run) = _
    rw [bitizedFieldListProductProgram_run,funext (oneValue_exact R solver (fun _ => rfl))]
    exact (value_eq_paidComponentsProduct R input).symm
  rw [← exactResult]
  exact all.polytime

/-! ## Zero states -/

abbrev dead_components (R : ResiduePalette P) (input : ResidueConnectedInput R) :=
  input.val.val.val.HasZeroMarkState
abbrev supported_components (R : ResiduePalette P) (input : ResidueConnectedInput R) := ¬dead_components R input

/-- A connected edgeful legal input whose mark states are all nonzero. -/
abbrev ResidueNonzeroConnectedInput (R : ResiduePalette P) := Subtype (supported_components R)

/-- The bit encoding of `ResidueNonzeroConnectedInput R`. -/
abbrev residueNonzeroConnectedInputBits (R : ResiduePalette P) :
    BitEncoding (ResidueNonzeroConnectedInput R) :=
  BitEncoding.restrict (residueConnectedInputBits R) (supported_components R)

/-- Every mark state of a nonzero connected input is a nonzero function. -/
theorem residueNonzeroConnectedInput_states (R : ResiduePalette P) (input : ResidueNonzeroConnectedInput R) :
    let old := input.val.val.val.val
    (∀ v, (fun x => ((old.leftMarks v).map (fun a => P.leftFields.get a x)).prod) ≠ 0) ∧
    (∀ v, (fun x => ((old.rightMarks v).map (fun a => P.rightFields.get a x)).prod) ≠ 0) := by
  refine ⟨?_,?_⟩
  · intro v zero
    exact input.property (.inl ⟨v,fun x => congrFun zero x⟩)
  · intro v zero
    exact input.property (.inr ⟨v,fun x => congrFun zero x⟩)

private def test (R : ResiduePalette P) :
    Program (ResidueConnectedInput R) Bool (residueConnectedInputBits R) boolBitEncoding :=
  (((fieldedZeroStateProgram P).restrictInput (predicate := R.Law)).restrictInput
    (predicate := fun input => 0 < input.val.graph.val.edges.length)).restrictInput

private theorem readTest (R : ResiduePalette P) (input : ResidueConnectedInput R) :
    (test R).run input = true ↔ dead_components R input :=
  fieldedZeroStateProgram_exact input.val.val.val

private def branch (R : ResiduePalette P) :=
  checkerboardTaggedProgram (Program.identity (residueConnectedInputBits R)) (test R) (dead_components R)
    (supported_components R) (readTest R) (fun input => Classical.em (dead_components R input))

/-- A solver for connected edgeful legal inputs with nonzero states gives a solver for
every legal input (Lemma 15.7: zero states, isolated vertices, components). -/
theorem residueValue_polytime_of_nonzeroConnected (R : ResiduePalette P)
    (solve : PolytimeComputable (residueNonzeroConnectedInputBits R)
      (valueBitEncoding P.field.toValueCodecPresentation) (fun x => fieldedValue P x.val.val.val.val)) :
    PolytimeComputable (residueInputBits R) (valueBitEncoding P.field.toValueCodecPresentation)
      (residueValue R) := by
  let value (x : ResidueNonzeroConnectedInput R) : (F (P := P)).K := fieldedValue P x.val.val.val.val
  let solver := Program.ofPolytime (residueNonzeroConnectedInputBits R) V value solve
  let zeroValue : Program (Subtype (dead_components R)) (F (P := P)).K
      (BitEncoding.restrict (residueConnectedInputBits R) (dead_components R)) V := constant _ _ 0
  let all := (twoWaySumProgram zeroValue solver).comp (branch R)
  have exactResult : all.run = (fun x : ResidueConnectedInput R => fieldedValue P x.val.val.val) := by
    funext input
    change (twoWaySumProgram zeroValue solver).run ((branch R).run input) = _
    by_cases zero : dead_components R input
    · have tag : (branch R).run input = .inl ⟨input,zero⟩ :=
        checkerboardTaggedProgram_run_inl (Program.identity (residueConnectedInputBits R)) (test R) (dead_components R)
          (supported_components R) (readTest R) (fun input => Classical.em (dead_components R input)) input ((readTest R input).mpr zero)
      rw [tag,twoWaySumProgram_run_inl]
      exact (fieldedValue_eq_zero_of_zeroMarkState input.val.val.val zero).symm
    · have tag : (branch R).run input = .inr ⟨input,zero⟩ :=
        checkerboardTaggedProgram_run_inr (Program.identity (residueConnectedInputBits R)) (test R) (dead_components R)
          (supported_components R) (readTest R) (fun input => Classical.em (dead_components R input)) input
          (fun yes => zero ((readTest R input).mp yes))
      rw [tag,twoWaySumProgram_run_inr]
      rfl
  apply residueValue_polytime_of_connected R
  rw [← exactResult]
  exact all.polytime

end SymPlGH.Evaluation.Odd
