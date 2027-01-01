module

public import SymPlGH.Paper.Section15ExpansionProgram

/-!
# The expansion of every instance at a record compilation (Lemma 15.7, every period)

The expression of every plane instance, its value and its printer, at a record field `L` with the embedding `ι`,
a record datum, a root and a record compilation of the connected inputs (`ExpansionFrame`), at any entry period:

* `instancePiecesAt`: the compiled expression of an admitted instance, and otherwise the juxtaposition over its
  components, an admitted componentAt contributing its compiled expression and any other componentAt the trunks of its
  vertices;
* `instanceValue_eq_juxtValueAt`: for every instance, `Z = root^{|E|} · value(expression)`;
* `expansionProgram_runAt`: a polynomial-time program prints the expression of every instance.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryPeriod

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen
open SymPlGH.Algorithm.Pfaffian (EndpointStep)
open scoped BigOperators Classical

/-- **A record compilation of the connected inputs at an entry period**: a record field with the embedding of the
field of the presentation, a record datum, a root, and a record compilation of the connected inputs of the local
palette read in the field. -/
structure ExpansionFrame {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
    (period : ℕ) where
  L : ExactFieldPresentation
  ι : D.presentation.field.K →ₐ[ℚ] L.K
  datum : RecordDatum L
  root : L.K
  compilation : RecordCompilation (period := period) ι datum root

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} (E : ExpansionFrame D period)

/-- An instance: a legal input of the local palette, read in the record field. -/
abbrev InstanceAt := ResidueInput (recordPalette D period E.ι)

/-- The value of an instance, read in the record field. -/
abbrev instanceValueAt (x : InstanceAt E) : E.L.K :=
  fieldedValue (recordPresentation D E.ι) x.val

/-- The number of edges of an instance. -/
abbrev instanceEdgesAt (x : InstanceAt E) : ℕ := x.val.graph.val.edges.length

/-- The graph of an instance. -/
abbrev instanceGraphAt (x : InstanceAt E) :=
  x.val.graph.val.toGraph (Classical.choose x.val.graph.property)

/-- **A connected instance**: any two vertices of its graph are joined by a path of edges. -/
def IsConnectedAt (x : InstanceAt E) : Prop := (instanceGraphAt E x).Preconnected

/-- **Admitted instances**: the graph is connected and has at least one edge, and at no vertex is
the product of the weights of its list the zero function. -/
def IsAdmittedAt (x : InstanceAt E) : Prop :=
  0 < instanceEdgesAt E x ∧ IsConnectedAt E x ∧ ¬ x.val.HasZeroMarkState

private theorem preconnected_incident' {V F : Type} (G : PlanarCounting.Statement.MultiGraph V F)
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
theorem connectedLaw_of_connectedAt (x : InstanceAt E) (h : 0 < instanceEdgesAt E x)
    (hc : IsConnectedAt E x) : ResidueConnectedLaw (recordPalette D period E.ι) ⟨x, h⟩ := by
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

/-- Every numbered componentAt of an instance is connected. -/
theorem component_connectedAt (x : InstanceAt E) (i : Fin x.val.graph.completionComponentParts.length) :
    IsConnectedAt E (residueNumberedComponent (recordPalette D period E.ι) x i) := by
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
  exact Eq.mp (congrArg PlanarCounting.Statement.MultiGraph.Preconnected (g.numberedComponent_relabel i)) read

/-- **An instance with an edge is connected exactly when it has one componentAt.** -/
theorem connected_iff_one_componentAt (x : InstanceAt E) (h : 0 < instanceEdgesAt E x) :
    IsConnectedAt E x ↔ x.val.graph.completionComponentParts.length = 1 :=
  SymPlGH.Paper.OddWeightEveryInstance.planeInput_connected_iff_one_component x.val.graph h

/-- The context of the odd record evaluation of an admitted instance. -/
def admittedContextAt (x : InstanceAt E) (h : IsAdmittedAt E x) : OddContext D period E.ι :=
  ⟨⟨⟨x, h.1⟩, connectedLaw_of_connectedAt E x h.1 h.2.1⟩, h.2.2⟩

@[simp] theorem admittedContext_valAt (x : InstanceAt E) (h : IsAdmittedAt E x) :
    (admittedContextAt E x h).val.val.val = x := rfl

theorem oddValue_admittedContextAt (x : InstanceAt E) (h : IsAdmittedAt E x) :
    oddValue E.ι (admittedContextAt E x h) = instanceValueAt E x := rfl

theorem edgeCount_admittedContextAt (x : InstanceAt E) (h : IsAdmittedAt E x) :
    edgeCount (admittedContextAt E x h) = instanceEdgesAt E x := rfl

/-- The numbered connected components of an instance. -/
abbrev componentAt (x : InstanceAt E) (i : Fin x.val.graph.completionComponentParts.length) :
    InstanceAt E :=
  residueNumberedComponent (recordPalette D period E.ι) x i

/-- **The numbers of edges of the components add up to the number of edges of the instance.** -/
theorem edges_eq_sum_componentsAt (x : InstanceAt E) :
    ∑ i, instanceEdgesAt E (componentAt E x i) = instanceEdgesAt E x := by
  let g := x.val.graph
  let S := g.completionComponentSelection
  have hcomp (i : Fin g.completionComponentParts.length) :
      instanceEdgesAt E (componentAt E x i) = Fintype.card (S i).Edge := by
    rw [← Fintype.card_fin (instanceEdgesAt E (componentAt E x i))]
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
  change ∑ i, instanceEdgesAt E (componentAt E x i) = g.val.edges.length
  rw [Finset.sum_congr rfl (fun i _ => (hcomp i).trans (hcard i))]
  rw [← Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (idx e))]
  simp

/-- The bits of an instance: those of the legal input. -/
abbrev instanceBitsAt : BitEncoding (InstanceAt E) := residueInputBits (recordPalette D period E.ι)

/-- The input of an instance, with the certificate of legality erased. -/
def viewProgramAt : Program (InstanceAt E) (FieldedInput (recordPresentation D E.ι)) (instanceBitsAt E)
    (fieldedInputBits (recordPresentation D E.ι)) :=
  Program.eraseSubtype _ _

@[simp] theorem viewProgram_runAt (x : InstanceAt E) : (viewProgramAt E).run x = x.val := rfl

/-- The numeric graph code of an instance. -/
def graphCodeProgramAt : Program (InstanceAt E) GraphCode (instanceBitsAt E) graphNumericEncoding :=
  PlaneInput.publicToNumericProgram.comp ((fieldedGraphProgram _).comp (viewProgramAt E))

@[simp] theorem graphCodeProgram_runAt (x : InstanceAt E) :
    (graphCodeProgramAt E).run x = x.val.graph.val := by
  show PlaneInput.publicToNumericProgram.run ((fieldedGraphProgram _).run x.val) = _
  rw [fieldedGraphProgram_run]
  rfl

/-- Whether an instance has exactly one componentAt. -/
def onePartProgramAt : Program (InstanceAt E) Bool (instanceBitsAt E) boolBitEncoding :=
  let parts := (lengthFramedList _).comp
    (PlaneInput.completionComponentPartsProgram.comp ((fieldedGraphProgram _).comp (viewProgramAt E)))
  equal.comp (parts.fanout (constant (instanceBitsAt E) natBitEncoding 1))

theorem onePartProgram_runAt (x : InstanceAt E) :
    (onePartProgramAt E).run x = true ↔ x.val.graph.completionComponentParts.length = 1 := by
  show equal.run ((lengthFramedList (listBitEncoding natBitEncoding)).run (PlaneInput.completionComponentPartsProgram.run
    ((fieldedGraphProgram _).run x.val)), 1) = true ↔ _
  rw [equal_run, lengthFramedList_run, PlaneInput.completionComponentPartsProgram_run,
    fieldedGraphProgram_run, decide_eq_true_iff]

/-- Whether an instance has no edge. -/
def edgelessProgramAt : Program (InstanceAt E) Bool (instanceBitsAt E) boolBitEncoding :=
  (fieldedCheckerboardEdgelessTest _).comp (viewProgramAt E)

theorem edgelessProgram_runAt (x : InstanceAt E) :
    (edgelessProgramAt E).run x = true ↔ instanceEdgesAt E x = 0 :=
  (fieldedCheckerboardEdgelessTest_run _ x.val).trans List.length_eq_zero_iff.symm

/-- Whether some vertex of an instance has the zero function as the product of its weights. -/
def zeroStateProgramAt : Program (InstanceAt E) Bool (instanceBitsAt E) boolBitEncoding :=
  (fieldedZeroStateProgram _).comp (viewProgramAt E)

theorem zeroStateProgram_runAt (x : InstanceAt E) :
    (zeroStateProgramAt E).run x = true ↔ x.val.HasZeroMarkState :=
  fieldedZeroStateProgram_exact x.val

/-- The program deciding whether an instance is admitted. -/
def admittedTestAt : Program (InstanceAt E) Bool (instanceBitsAt E) boolBitEncoding :=
  let combine := ofFiniteDomain (prodBitEncoding boolBitEncoding
    (prodBitEncoding boolBitEncoding boolBitEncoding)) boolBitEncoding
    (fun s : Bool × Bool × Bool => !s.1 && s.2.1 && !s.2.2)
  combine.comp ((edgelessProgramAt E).fanout ((onePartProgramAt E).fanout (zeroStateProgramAt E)))

/-- **Admission is decided in polynomial time.** -/
theorem admittedTest_runAt (x : InstanceAt E) : (admittedTestAt E).run x = true ↔ IsAdmittedAt E x := by
  have hedge := edgelessProgram_runAt E x
  have hzero := zeroStateProgram_runAt E x
  have hpart := onePartProgram_runAt E x
  show (!((edgelessProgramAt E).run x) && (onePartProgramAt E).run x && !((zeroStateProgramAt E).run x))
    = true ↔ _
  unfold IsAdmittedAt
  cases ha : (edgelessProgramAt E).run x <;> cases hb : (onePartProgramAt E).run x <;>
    cases hc : (zeroStateProgramAt E).run x <;>
    simp only [ha, hb, hc, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, true_iff, false_iff] at hedge hzero hpart ⊢
  all_goals first
    | (intro ⟨h1, h2, h3⟩; first
        | omega
        | exact hpart ((connected_iff_one_componentAt E x h1).mp h2)
        | exact h3 hzero)
    | (have hpos : 0 < instanceEdgesAt E x := Nat.pos_of_ne_zero hedge
       exact ⟨hpos, (connected_iff_one_componentAt E x hpos).mpr hpart, hzero⟩)

/-- A componentAt: an instance which is connected if it has an edge. -/
abbrev PartAt := {y : InstanceAt E // 0 < instanceEdgesAt E y → IsConnectedAt E y}

abbrev partBitsAt : BitEncoding (PartAt E) :=
  BitEncoding.restrict (instanceBitsAt E) (fun y => 0 < instanceEdgesAt E y → IsConnectedAt E y)

/-- The `i`-th numbered componentAt of an instance, with its certificate. -/
def numberedPartAt (x : InstanceAt E) (i : Fin x.val.graph.completionComponentParts.length) : PartAt E :=
  ⟨componentAt E x i, fun _ => component_connectedAt E x i⟩

def EveryPeriodParts.rawRecord (y : PartAt E) : FieldedComponentRecord := y.val.val.componentNumericRecord
open EveryPeriodParts

private theorem rawRecord_injective : Function.Injective (rawRecord E) := by
  intro a b same
  apply Subtype.ext
  apply Subtype.ext
  exact FieldedInput.componentNumericRecord_injective same

def EveryPeriodParts.recordPromise (raw : FieldedComponentRecord) : Prop := ∃ y : PartAt E, rawRecord E y = raw

def EveryPeriodParts.rawComponents :
    Program (InstanceAt E) (List FieldedComponentRecord) (instanceBitsAt E)
      (listBitEncoding fieldedComponentRecordBits) :=
  (fieldedComponentRecordsProgram _).restrictInput

theorem EveryPeriodParts.rawComponents_correct (x : InstanceAt E) :
    ∀ row ∈ (rawComponents E).run x, recordPromise E row := by
  intro row member
  change row ∈ (fieldedComponentRecordsProgram _).run x.val at member
  rw [fieldedComponentRecordsProgram_exact] at member
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
  exact ⟨numberedPartAt E x i, rfl⟩

def EveryPeriodParts.certifiedRawComponents :=
  (proofErasedForallListProgram (recordPromise E) fieldedComponentRecordBits).comp
    ((rawComponents E).certifyOutput (rawComponents_correct E))

private theorem certifiedRawComponents_values (x : InstanceAt E) :
    ((certifiedRawComponents E).run x).map Subtype.val = (rawComponents E).run x :=
  listSubtypeOfForall_map_val _ _ _

def EveryPeriodParts.parseComponent (row : Subtype (recordPromise E)) : PartAt E :=
  Classical.choose row.property

theorem EveryPeriodParts.parseComponent_record (row : Subtype (recordPromise E)) :
    rawRecord E (parseComponent E row) = row.val := Classical.choose_spec row.property

def EveryPeriodParts.publicComponent :
    Program (Subtype (recordPromise E)) (PartAt E)
      (BitEncoding.restrict fieldedComponentRecordBits (recordPromise E)) (partBitsAt E) := by
  let read := fieldedComponentCanonicalProgram _ (recordPromise E)
    (fun x => (parseComponent E x).val.val) (parseComponent_record E)
  let writer := (certifiedRecordToFieldedProgram _).comp read
  exact Program.ofPolytime _ _ (parseComponent E) (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (function := parseComponent E)
      (raw := writer.polytime)
    · intro _; rfl
    · intro row
      change (fieldedInputBits _).encode
          ((parseComponent E row).val.val.certifiedRecord.toFieldedInput) =
        (fieldedInputBits _).encode (parseComponent E row).val.val
      rw [FieldedInput.certifiedRecord_toFieldedInput])

/-- The program writing out the numbered components of an instance. -/
def partsProgramAt : Program (InstanceAt E) (List (PartAt E)) (instanceBitsAt E) (listBitEncoding (partBitsAt E)) :=
  (mapFramedList (publicComponent E)).comp (certifiedRawComponents E)

/-- The program writes out exactly the numbered components, in their order. -/
theorem partsProgram_exactAt (x : InstanceAt E) :
    (partsProgramAt E).run x = List.ofFn (numberedPartAt E x) := by
  apply (rawRecord_injective E).list_map
  change (((certifiedRawComponents E).run x).map (parseComponent E)).map (rawRecord E) = _
  rw [List.map_map]
  have read : rawRecord E ∘ parseComponent E = Subtype.val := funext (parseComponent_record E)
  rw [read, certifiedRawComponents_values, List.map_ofFn]
  change (fieldedComponentRecordsProgram _).run x.val =
    List.ofFn (fun i => (x.val.numberedComponent i).componentNumericRecord)
  exact fieldedComponentRecordsProgram_exact _ x.val

/-- The instance of a componentAt. -/
def partViewAt : Program (PartAt E) (InstanceAt E) (partBitsAt E) (instanceBitsAt E) := Program.eraseSubtype _ _

/-- The context of an admitted instance, at zero cost. -/
def contextProgramAt :
    Program {x : InstanceAt E // IsAdmittedAt E x} (OddContext D period E.ι)
      (BitEncoding.restrict (instanceBitsAt E) (IsAdmittedAt E)) (oddContextBits D period E.ι) :=
  Program.ofPolytime _ _ (fun x => admittedContextAt E x.val x.property) (by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (function := fun x : {x : InstanceAt E // IsAdmittedAt E x} => admittedContextAt E x.val x.property)
      (raw := (Program.identity (BitEncoding.restrict (instanceBitsAt E) (IsAdmittedAt E))).polytime)
    · intro _; rfl
    · intro _; rfl)

@[simp] theorem contextProgram_runAt (x : {x : InstanceAt E // IsAdmittedAt E x}) :
    (contextProgramAt E).run x = admittedContextAt E x.val x.property := rfl

/-- The tag of a componentAt: admitted, or not. -/
def partTagAt :
    Program (PartAt E) ({y : PartAt E // IsAdmittedAt E y.val} ⊕ {y : PartAt E // ¬ IsAdmittedAt E y.val})
      (partBitsAt E) (sumBitEncoding (BitEncoding.restrict (partBitsAt E) (fun y => IsAdmittedAt E y.val))
        (BitEncoding.restrict (partBitsAt E) (fun y => ¬ IsAdmittedAt E y.val))) :=
  checkerboardTaggedProgram (Program.identity (partBitsAt E)) ((admittedTestAt E).comp (partViewAt E))
    (fun y => IsAdmittedAt E y.val) (fun y => ¬ IsAdmittedAt E y.val)
    (fun y => admittedTest_runAt E y.val) (fun _ => Classical.em _)

theorem partTag_inlAt (y : PartAt E) (h : IsAdmittedAt E y.val) : (partTagAt E).run y = .inl ⟨y, h⟩ :=
  checkerboardTaggedProgram_run_inl _ _ _ _ _ _ y ((admittedTest_runAt E y.val).mpr h)

theorem partTag_inrAt (y : PartAt E) (h : ¬ IsAdmittedAt E y.val) : (partTagAt E).run y = .inr ⟨y, h⟩ :=
  checkerboardTaggedProgram_run_inr _ _ _ _ _ _ y (fun yes => h ((admittedTest_runAt E y.val).mp yes))

/-- The context of an admitted componentAt. -/
def partContextProgramAt :
    Program {y : PartAt E // IsAdmittedAt E y.val} (OddContext D period E.ι)
      (BitEncoding.restrict (partBitsAt E) (fun y => IsAdmittedAt E y.val)) (oddContextBits D period E.ι) :=
  Program.ofPolytime _ _ (fun y => admittedContextAt E y.val.val y.property) (by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (function := fun y : {y : PartAt E // IsAdmittedAt E y.val} => admittedContextAt E y.val.val y.property)
      (raw := (Program.identity (BitEncoding.restrict (partBitsAt E) (fun y => IsAdmittedAt E y.val))).polytime)
    · intro _; rfl
    · intro _; rfl)

/-- The weights of the left side of the palette, read in the record field. -/
abbrev left_weightsAt : List (Fin p → E.L.K) := (recordPresentation D E.ι).leftFields

/-- The weights of the right side of the palette, read in the record field. -/
abbrev right_weightsAt : List (Fin p → E.L.K) := (recordPresentation D E.ι).rightFields

/-- A closed plane expression over one of the three signatures: the record datum, the left
side, the right side. -/
abbrev PieceAt :=
  Expr E.datum.signature [] [] ⊕
    (Expr (sideSignature (left_weightsAt E).length) [] [] ⊕ Expr (sideSignature (right_weightsAt E).length) [] [])

/-- The value of a piece. -/
def pieceValueAt : PieceAt E → E.L.K
  | .inl e => Expr.value E.datum.letterDim E.datum.signatureMat e () ()
  | .inr (.inl e) => sideValue (left_weightsAt E) e
  | .inr (.inr e) => sideValue (right_weightsAt E) e

/-- The value of a juxtaposition of closed pieces: the product of their values. -/
def juxtValueAt (es : List (PieceAt E)) : E.L.K := (es.map (pieceValueAt E)).prod

theorem juxtValue_appendAt (a b : List (PieceAt E)) :
    juxtValueAt E (a ++ b) = juxtValueAt E a * juxtValueAt E b := by
  simp [juxtValueAt, List.map_append, List.prod_append]

theorem juxtValue_flattenAt (es : List (List (PieceAt E))) :
    juxtValueAt E es.flatten = (es.map (juxtValueAt E)).prod := by
  induction es with
  | nil => simp [juxtValueAt]
  | cons a es ih => rw [List.flatten_cons, juxtValue_appendAt, ih, List.map_cons, List.prod_cons]

/-- The juxtaposition of the trunks of all vertices of an instance, the left vertices first. -/
def vertexPiecesAt (y : InstanceAt E) : List (PieceAt E) :=
  List.ofFn (fun v => (.inr (.inl (sideTrunk (left_weightsAt E) (y.val.leftMarks v))) : PieceAt E)) ++
    List.ofFn (fun v => (.inr (.inr (sideTrunk (right_weightsAt E) (y.val.rightMarks v))) : PieceAt E))

/-- The trunks of all vertices have, as product of values, the product of the values of the
vertices on their own. -/
theorem juxtValue_vertexPiecesAt (y : InstanceAt E) :
    juxtValueAt E (vertexPiecesAt E y) =
      (∏ v, ∑ x : Fin p, ((y.val.leftMarks v).map (fun k => (left_weightsAt E).get k x)).prod) *
        ∏ v, ∑ x : Fin p, ((y.val.rightMarks v).map (fun k => (right_weightsAt E).get k x)).prod := by
  rw [vertexPiecesAt, juxtValue_appendAt]
  simp only [juxtValueAt, List.map_ofFn, List.prod_ofFn, Function.comp_def, pieceValueAt,
    sideValue_trunk]

/-- The expression of a componentAt: its compiled expression if it is admitted, and otherwise the
trunks of its vertices. -/
def partPiecesAt (y : InstanceAt E) : List (PieceAt E) :=
  if h : IsAdmittedAt E y then [.inl (E.compilation.expr (admittedContextAt E y h))]
  else vertexPiecesAt E y

/-- **The expression of an instance** (Lemma 15.7, with the reduction to admitted instances):
the compiled expression of an admitted instance, and otherwise the juxtaposition of the
expressions of its components. -/
def instancePiecesAt (x : InstanceAt E) : List (PieceAt E) :=
  if h : IsAdmittedAt E x then [.inl (E.compilation.expr (admittedContextAt E x h))]
  else (List.ofFn (fun i => partPiecesAt E (componentAt E x i))).flatten

theorem instanceValue_admittedAt (y : InstanceAt E) (h : IsAdmittedAt E y) :
    instanceValueAt E y = E.root ^ instanceEdgesAt E y *
      juxtValueAt E [.inl (E.compilation.expr (admittedContextAt E y h))] := by
  have := E.compilation.value_eq (admittedContextAt E y h)
  simp only [juxtValueAt, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    pieceValueAt]
  exact this

/-- The value of a componentAt is `√n^{|E|}` times the value of its expression. -/
theorem instanceValue_partPiecesAt (y : InstanceAt E) (hy : 0 < instanceEdgesAt E y → IsConnectedAt E y) :
    instanceValueAt E y = E.root ^ instanceEdgesAt E y * juxtValueAt E (partPiecesAt E y) := by
  unfold partPiecesAt
  by_cases ha : IsAdmittedAt E y
  · rw [dif_pos ha]
    exact instanceValue_admittedAt E y ha
  · rw [dif_neg ha, juxtValue_vertexPiecesAt]
    by_cases he : instanceEdgesAt E y = 0
    · rw [he, pow_zero, one_mul]
      have edgeless : y.val.graph.val.edges = [] := List.length_eq_zero_iff.mp he
      rw [instanceValueAt, ← fieldedIsolatedRowsProgram_exact _ _ edgeless,
        fieldedIsolatedRowsProgram_run]
      rfl
    · have hpos : 0 < instanceEdgesAt E y := Nat.pos_of_ne_zero he
      have hz : y.val.HasZeroMarkState := by
        by_contra hz
        exact ha ⟨hpos, hy hpos, hz⟩
      rw [show instanceValueAt E y = 0 from fieldedValue_eq_zero_of_zeroMarkState _ hz]
      rcases hz with ⟨v, hv⟩ | ⟨v, hv⟩
      · rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp only [hv, Finset.sum_const_zero]),
          zero_mul, mul_zero]
      · rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp only [hv, Finset.sum_const_zero]),
          mul_zero, mul_zero]

/-- **Lemma 15.7 (the expansion), the value, for every instance**: the value of an instance is
`√n^{|E|}` times the value of its expression. -/
theorem instanceValue_eq_juxtValueAt (x : InstanceAt E) :
    instanceValueAt E x = E.root ^ instanceEdgesAt E x * juxtValueAt E (instancePiecesAt E x) := by
  unfold instancePiecesAt
  by_cases ha : IsAdmittedAt E x
  · rw [dif_pos ha]
    exact instanceValue_admittedAt E x ha
  · rw [dif_neg ha, juxtValue_flattenAt, List.map_ofFn, List.prod_ofFn]
    have hv : instanceValueAt E x = ∏ i, instanceValueAt E (componentAt E x i) :=
      residueValue_eq_numberedComponentsProduct _ x
    rw [hv, ← edges_eq_sum_componentsAt E x, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ =>
      instanceValue_partPiecesAt E _ (fun _ => component_connectedAt E x i))

/-- The encoding of a token. -/
abbrev tokenBitsAt : BitEncoding ExprToken := prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)

/-- The encoding of a printed piece: its tag and its token word. -/
abbrev printedPieceBitsAt : BitEncoding (ℕ × List ExprToken) := prodBitEncoding natBitEncoding tokensBits

/-- The encoding of a printed expression. -/
abbrev printedBitsAt : BitEncoding (List (ℕ × List ExprToken)) := listBitEncoding printedPieceBitsAt

/-- The printed form of a piece: the tag of its signature and its token word. -/
def pieceTokensAt : PieceAt E → ℕ × List ExprToken
  | .inl e => (0, e.tokens)
  | .inr (.inl e) => (1, e.tokens)
  | .inr (.inr e) => (2, e.tokens)

/-- The tokens of one weight in a trunk: the coupon, then a composition. -/
def letterTokensProgramAt : Program ℕ (List ExprToken) natBitEncoding tokensBits :=
  (consFramedList tokenBitsAt).comp
    (((constant natBitEncoding natBitEncoding 0).fanout (singletonFramedList natBitEncoding)).fanout
      (constant natBitEncoding tokensBits [((3 : ℕ), ([] : List ℕ))]))

theorem letterTokensProgram_runAt (k : ℕ) :
    letterTokensProgramAt.run k = [((0 : ℕ), [k]), ((3 : ℕ), ([] : List ℕ))] := rfl

/-- The token word of the trunk of a vertex from its mark row, for a side with `m` weights. -/
def trunkTokensProgramAt (m : ℕ) : Program (List ℕ) (List ExprToken) (listBitEncoding natBitEncoding) tokensBits :=
  (appendFramedList tokenBitsAt).comp
    (((appendFramedList tokenBitsAt).comp
        ((constant (listBitEncoding natBitEncoding) tokensBits [((0 : ℕ), [m])]).fanout
          ((flattenFramedList tokenBitsAt).comp (mapFramedList letterTokensProgramAt)))).fanout
      (constant (listBitEncoding natBitEncoding) tokensBits
        [((0 : ℕ), [m + 1]), ((3 : ℕ), ([] : List ℕ))]))

theorem trunkTokensProgram_runAt (m : ℕ) (row : List ℕ) :
    (trunkTokensProgramAt m).run row =
      [((0 : ℕ), [m])] ++ (row.map fun k => [((0 : ℕ), [k]), ((3 : ℕ), ([] : List ℕ))]).flatten ++
        [((0 : ℕ), [m + 1]), ((3 : ℕ), ([] : List ℕ))] := by
  change (_ ++ (List.map letterTokensProgramAt.run row).flatten) ++ _ = _
  rfl

/-- A tagged trunk. -/
def taggedTrunkProgramAt (tag m : ℕ) :
    Program (List ℕ) (ℕ × List ExprToken) (listBitEncoding natBitEncoding) printedPieceBitsAt :=
  (constant (listBitEncoding natBitEncoding) natBitEncoding tag).fanout (trunkTokensProgramAt m)

/-- The printed trunks of all vertices of an instance, read off its mark rows. -/
def vertexPiecesProgramAt : Program (InstanceAt E) (List (ℕ × List ExprToken)) (instanceBitsAt E) printedBitsAt :=
  let rows := (projectSecond _ _).comp
    ((fieldedCanonicalRecordProgram (recordPresentation D E.ι)).comp (viewProgramAt E))
  (appendFramedList printedPieceBitsAt).comp
    (((mapFramedList (taggedTrunkProgramAt 1 (left_weightsAt E).length)).parallel
      (mapFramedList (taggedTrunkProgramAt 2 (right_weightsAt E).length))).comp rows)

theorem tokens_sideTrunk_eq_runAt (fields : List (Fin p → E.L.K)) (ks : List (Fin fields.length)) :
    (sideTrunk fields ks).tokens = (trunkTokensProgramAt fields.length).run (ks.map Fin.val) := by
  rw [tokens_sideTrunk, trunkTokensProgram_runAt, List.map_map]
  rfl

theorem vertexPiecesProgram_runAt (y : InstanceAt E) :
    (vertexPiecesProgramAt E).run y = (vertexPiecesAt E y).map (pieceTokensAt E) := by
  change ((y.val.publicRecord.2.1).map (taggedTrunkProgramAt 1 (left_weightsAt E).length).run) ++
    ((y.val.publicRecord.2.2).map (taggedTrunkProgramAt 2 (right_weightsAt E).length).run) = _
  simp only [FieldedInput.publicRecord, vertexPiecesAt, List.map_append, List.map_ofFn]
  congr 1
  · congr 1
    funext v
    simp only [Function.comp_apply, pieceTokensAt]
    change ((1 : ℕ), (trunkTokensProgramAt (left_weightsAt E).length).run _) = _
    rw [← tokens_sideTrunk_eq_runAt]
  · congr 1
    funext v
    simp only [Function.comp_apply, pieceTokensAt]
    change ((2 : ℕ), (trunkTokensProgramAt (right_weightsAt E).length).run _) = _
    rw [← tokens_sideTrunk_eq_runAt]

variable (C : Program (OddContext D period E.ι) (List ExprToken) (oddContextBits D period E.ι) tokensBits)
  (hC : ∀ x, C.run x = (E.compilation.expr x).tokens)

/-- The printed compiled expression of an admitted context. -/
def compiledPieceProgramAt :
    Program (OddContext D period E.ι) (List (ℕ × List ExprToken)) (oddContextBits D period E.ι) printedBitsAt :=
  (singletonFramedList printedPieceBitsAt).comp
    ((constant _ natBitEncoding 0).fanout C)

include hC in
theorem compiledPieceProgram_runAt (x : OddContext D period E.ι) :
    (compiledPieceProgramAt E C).run x = [pieceTokensAt E (.inl (E.compilation.expr x))] := by
  change [((0 : ℕ), C.run x)] = _
  rw [hC]
  rfl

/-- The printed expression of a componentAt. -/
def partPiecesProgramAt : Program (PartAt E) (List (ℕ × List ExprToken)) (partBitsAt E) printedBitsAt :=
  (twoWaySumProgram ((compiledPieceProgramAt E C).comp (partContextProgramAt E))
    ((vertexPiecesProgramAt E).comp ((partViewAt E).comp (Program.eraseSubtype _ _)))).comp (partTagAt E)

include hC in
theorem partPiecesProgram_runAt (y : PartAt E) :
    (partPiecesProgramAt E C).run y = (partPiecesAt E y.val).map (pieceTokensAt E) := by
  unfold partPiecesAt
  by_cases h : IsAdmittedAt E y.val
  · change (twoWaySumProgram _ _).run ((partTagAt E).run y) = _
    rw [partTag_inlAt E y h, twoWaySumProgram_run_inl, dif_pos h]
    exact compiledPieceProgram_runAt E C hC _
  · change (twoWaySumProgram _ _).run ((partTagAt E).run y) = _
    rw [partTag_inrAt E y h, twoWaySumProgram_run_inr, dif_neg h]
    exact vertexPiecesProgram_runAt E y.val

/-- The tag of an instance: admitted, or not. -/
def instanceTagAt :=
  checkerboardTaggedProgram (Program.identity (instanceBitsAt E)) (admittedTestAt E)
    (fun x : InstanceAt E => IsAdmittedAt E x) (fun x => ¬ IsAdmittedAt E x)
    (fun x => admittedTest_runAt E x) (fun _ => Classical.em _)

/-- **The program printing the expression of every instance** (Lemma 15.7). -/
def expansionProgramAt : Program (InstanceAt E) (List (ℕ × List ExprToken)) (instanceBitsAt E) printedBitsAt :=
  (twoWaySumProgram ((compiledPieceProgramAt E C).comp (contextProgramAt E))
    (((flattenFramedList printedPieceBitsAt).comp (mapFramedList (partPiecesProgramAt E C))).comp
      ((partsProgramAt E).comp (Program.eraseSubtype _ _)))).comp (instanceTagAt E)

include hC in
/-- **Lemma 15.7, the computation**: the program prints the expression of every instance. -/
theorem expansionProgram_runAt (x : InstanceAt E) :
    (expansionProgramAt E C).run x = (instancePiecesAt E x).map (pieceTokensAt E) := by
  unfold instancePiecesAt
  by_cases h : IsAdmittedAt E x
  · have tag := checkerboardTaggedProgram_run_inl (Program.identity (instanceBitsAt E)) (admittedTestAt E)
      (fun x : InstanceAt E => IsAdmittedAt E x) (fun x => ¬ IsAdmittedAt E x)
      (fun x => admittedTest_runAt E x) (fun _ => Classical.em _) x ((admittedTest_runAt E x).mpr h)
    change (twoWaySumProgram _ _).run ((instanceTagAt E).run x) = _
    erw [tag, twoWaySumProgram_run_inl]
    rw [dif_pos h]
    exact compiledPieceProgram_runAt E C hC _
  · have tag := checkerboardTaggedProgram_run_inr (Program.identity (instanceBitsAt E)) (admittedTestAt E)
      (fun x : InstanceAt E => IsAdmittedAt E x) (fun x => ¬ IsAdmittedAt E x)
      (fun x => admittedTest_runAt E x) (fun _ => Classical.em _) x
      (fun yes => h ((admittedTest_runAt E x).mp yes))
    change (twoWaySumProgram _ _).run ((instanceTagAt E).run x) = _
    erw [tag, twoWaySumProgram_run_inr]
    rw [dif_neg h]
    change (((partsProgramAt E).run x).map (partPiecesProgramAt E C).run).flatten = _
    rw [partsProgram_exactAt, List.map_ofFn, List.map_flatten, List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    exact partPiecesProgram_runAt E C hC (numberedPartAt E x i)

include hC in
/-- **Lemma 15.7 (the expansion), for every plane instance.** The value of every instance is
`√n^{|E|}` times the value of a closed plane expression over one finite set of tensors (the
record datum and the copying calculus of each side, fixed by the datum and the palette), and a
polynomial-time program prints that expression from the instance. -/
theorem expansion_everyInstanceAt :
    ∃ expr : InstanceAt E → List (PieceAt E),
      (∀ x, instanceValueAt E x = E.root ^ instanceEdgesAt E x * juxtValueAt E (expr x)) ∧
      ∃ program : Program (InstanceAt E) (List (ℕ × List ExprToken)) (instanceBitsAt E) printedBitsAt,
        ∀ x, program.run x = (expr x).map (pieceTokensAt E) :=
  ⟨instancePiecesAt E, instanceValue_eq_juxtValueAt E, expansionProgramAt E C,
    expansionProgram_runAt E C hC⟩


end SymPlGH.Paper.OddWeightEveryPeriod
