module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWNandCubicMixedCompiler
public import PlanarHom.GraphDegreeSemantics

/-! The cubic source promise in graph-incidence terms. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom.Complexity
open PlanarHom.PlanarityLRDirect
open PlanarHom.PlanarityRotationCode

private theorem range_map_getD {α : Type*} (l : List α) (default : α) :
    (List.range l.length).map (fun index => l[index]?.getD default) = l := by
  induction l with
  | nil => rfl
  | cons item rest ih =>
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.map_map, List.getElem?_cons_zero, Option.getD_some]
      congr 1

private theorem countProgram_eq_sum_if {α : Type*} (edges : List α) (p : α → Prop)
    [DecidablePred p] :
    edges.countP (fun edge => decide (p edge)) =
      (edges.map (fun edge => if p edge then 1 else 0)).sum := by
  induction edges with
  | nil => simp
  | cons edge rest ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons]
      by_cases hp : p edge <;> simp [hp, ih]; omega

private theorem endpoint_countP_sum (edges : List (ℕ × ℕ × ℕ))
    (vertex : ℕ) :
    edges.countP (fun edge => decide (edge.1 = vertex)) +
      edges.countP (fun edge => decide (edge.2.1 = vertex)) =
      (edges.map (fun edge =>
        (if edge.1 = vertex then 1 else 0) +
          if edge.2.1 = vertex then 1 else 0)).sum := by
  rw [countProgram_eq_sum_if edges (fun edge => edge.1 = vertex),
    countProgram_eq_sum_if edges (fun edge => edge.2.1 = vertex),
    List.sum_map_add]

/-- The graph-degree machine counts the same two darts per loop as the
literal planar incidence list. -/
theorem caiFuGWNand_incidentRow_length_eq_degree
    (g : MixedCode) (vertex : ℕ) :
    (incidentRow g vertex).length =
      PlanarHom.GraphDegreeMachines.degree g vertex := by
  unfold incidentRow allDarts
  rw [← List.countP_eq_length_filter, List.countP_append,
    List.countP_map, List.countP_map]
  change
    (List.range g.edges.length).countP
        (fun index => decide ((g.edges[index]?.getD (0, 0, 0)).1 = vertex)) +
      (List.range g.edges.length).countP
        (fun index => decide ((g.edges[index]?.getD (0, 0, 0)).2.1 = vertex)) = _
  have hfirst := congrArg
    (fun edges : List (ℕ × ℕ × ℕ) =>
      edges.countP (fun edge => decide (edge.1 = vertex)))
    (range_map_getD g.edges (0, 0, 0))
  have hsecond := congrArg
    (fun edges : List (ℕ × ℕ × ℕ) =>
      edges.countP (fun edge => decide (edge.2.1 = vertex)))
    (range_map_getD g.edges (0, 0, 0))
  rw [List.countP_map] at hfirst hsecond
  change
    (List.range g.edges.length).countP
        ((fun edge => decide (edge.1 = vertex)) ∘
          fun index => g.edges[index]?.getD (0, 0, 0)) =
      g.edges.countP (fun edge => decide (edge.1 = vertex)) at hfirst
  change
    (List.range g.edges.length).countP
        ((fun edge => decide (edge.2.1 = vertex)) ∘
          fun index => g.edges[index]?.getD (0, 0, 0)) =
      g.edges.countP (fun edge => decide (edge.2.1 = vertex)) at hsecond
  simp only [Function.comp_def] at hfirst hsecond
  rw [hfirst, hsecond, PlanarHom.GraphDegreeMachines.degree_sum]
  exact endpoint_countP_sum g.edges vertex

/-- Without unary constraints every unary row of the signed NAND code is empty. -/
theorem caiFuSignedNandUnaryRows_nil
    (g : MixedCode) (hunary : g.unaries = [])
    (vertex : Fin g.vertices) :
    (caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
      rw [caiFuSignedNandUnaryRowsProgram_length]
      exact vertex.isLt) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro id hid
  obtain ⟨hlower, ⟨hupper, _⟩⟩ :=
    (caiFuSignedNandUnaryRowsProgram_mem g vertex id).mp hid
  have hlength := caiFuSignedNand_scopeOccurrenceRow_length g
  rw [hunary] at hlength
  simp only [List.length_nil, Nat.add_zero] at hlength
  omega

/-- Without unary constraints the candidate row of a vertex has one entry per incident edge. -/
theorem caiFuSignedNandCandidateRows_length_eq_incident
    (input : CaiFuSignedNandPlanarSource)
    (hunary : input.val.unaries = [])
    (vertex : Fin input.val.vertices) :
    ((caiFuSignedNandPlanarCandidateRows input.val)[vertex.val]'(by
      rw [caiFuSignedNandPlanarCandidateRows_length]
      exact vertex.isLt)).length =
      (incidentRow input.val vertex.val).length := by
  rw [caiFuSignedNandPlanarCandidateRows_get,
    caiFuSignedNandUnaryRows_nil input.val hunary vertex,
    List.append_nil]
  have hperm := directRow_perm_incident input.val input.property.1
    (PlanarHom.PlanarityLRConstraints.decideAligned input.val).2
    vertex.isLt
  simpa [caiFuSignedNandLREdgeRows] using hperm.length_eq

/-- Every printed physical vertex row has precisely the original
graph incidence degree, including two darts at a loop. -/
theorem caiFuSignedNandCubic_physicalRow_length_eq_incident
    (input : CaiFuSignedNandPlanarSource)
    (hunary : input.val.unaries = [])
    {row} (hrow : row ∈ (caiFuSignedNandCandidateRawCode
      caiFuGWNandDegree34Palette input).left) :
    ∃ vertex : Fin input.val.vertices,
      row.ports.length =
        (incidentRow input.val vertex.val).length := by
  let raw := caiFuSignedNandCandidateRawCode
    caiFuGWNandDegree34Palette input
  have hrows := caiFuSignedNandCandidateRawCode_leftRows
    caiFuGWNandDegree34Palette input
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hrow
  have hlen : raw.left.length = input.val.vertices := by
    have h := congrArg List.length hrows
    simpa [raw] using h
  change i < raw.left.length at hi
  let vertex : Fin input.val.vertices := ⟨i, by omega⟩
  have hget :
      (raw.left[i]'hi).ports.map Fin.val =
        (caiFuSignedNandPlanarCandidateRows input.val)[i]'(by
          rw [caiFuSignedNandPlanarCandidateRows_length]
          omega) := by
    have h := congrArg (fun rows : List (List ℕ) => rows[i]?) hrows
    simp only [List.getElem?_map] at h
    rw [List.getElem?_eq_getElem hi] at h
    have hright : i < (caiFuSignedNandPlanarCandidateRows input.val).length := by
      rw [caiFuSignedNandPlanarCandidateRows_length]
      omega
    rw [List.getElem?_eq_getElem hright] at h
    exact Option.some.inj h
  refine ⟨vertex, ?_⟩
  have hlength := congrArg List.length hget
  simp only [List.length_map] at hlength
  rw [← heq, hlength]
  exact caiFuSignedNandCandidateRows_length_eq_incident input hunary vertex

/-- A unary-free abstract planar graph whose incidence list has degree
three at every vertex. This formulation is independent of the
printed rotation order. -/
abbrev CaiFuGWNandGraphCubicSource :=
  {input : CaiFuSignedNandPlanarSource //
    input.val.unaries = [] ∧
      ∀ vertex : Fin input.val.vertices,
        (incidentRow input.val vertex.val).length = 3 }

/-- Any unary-free planar mixed graph with ordinary multigraph degree
three satisfies the graph-cubic source promise. -/
def CaiFuGWNandGraphCubicSource.ofDegree
    (input : CaiFuSignedNandPlanarSource)
    (hunary : input.val.unaries = [])
    (hdegree : ∀ vertex : Fin input.val.vertices,
      PlanarHom.GraphDegreeMachines.degree input.val vertex.val = 3) :
    CaiFuGWNandGraphCubicSource :=
  ⟨input, hunary, fun vertex => by
    rw [caiFuGWNand_incidentRow_length_eq_degree]
    exact hdegree vertex⟩

/-- The bit encoding of `CaiFuGWNandGraphCubicSource`. -/
noncomputable def caiFuGWNandGraphCubicSourceBitEncoding :
    SymPlGH.BitEncoding CaiFuGWNandGraphCubicSource :=
  SymPlGH.BitEncoding.restrict
    (SymPlGH.BitEncoding.restrict
      MixedCode.encoding.toFinEncoding (MixedCode.PlanarValid 1 1))
    (fun input => input.val.unaries = [] ∧
      ∀ vertex : Fin input.val.vertices,
        (incidentRow input.val vertex.val).length = 3)

/-- Graph incidence degree three implies that every physically printed
left row has three ports, even when a loop supplies two of them. -/
def CaiFuGWNandGraphCubicSource.toPrintedCubic
    (input : CaiFuGWNandGraphCubicSource) :
    CaiFuGWNandCubicMixedSource := by
  refine ⟨input.val, input.property.1, ?_⟩
  intro row hrow
  obtain ⟨vertex, hdegree⟩ :=
    caiFuSignedNandCubic_physicalRow_length_eq_incident
      input.val input.property.1 hrow
  rw [hdegree]
  exact input.property.2 vertex

/-- An identity-byte source cast from graph incidence degree three to
the physical row promise used by the paid planar compiler. -/
noncomputable def caiFuGWNandGraphCubicToPrintedProgram :
    SymPlGH.Complexity.Structured.Program
      CaiFuGWNandGraphCubicSource CaiFuGWNandCubicMixedSource
      caiFuGWNandGraphCubicSourceBitEncoding
      caiFuGWNandCubicMixedSourceBitEncoding := by
  let sourceBits := SymPlGH.BitEncoding.restrict
    MixedCode.encoding.toFinEncoding (MixedCode.PlanarValid 1 1)
  let erased := SymPlGH.Complexity.Structured.Program.eraseSubtype
    sourceBits
    (fun input : CaiFuSignedNandPlanarSource =>
      input.val.unaries = [] ∧
        ∀ vertex : Fin input.val.vertices,
          (incidentRow input.val vertex.val).length = 3)
  exact erased.certifyOutput (fun input =>
    (CaiFuGWNandGraphCubicSource.toPrintedCubic input).property)

/-- The cubic graph program computes the printed cubic source. -/
@[simp] theorem caiFuGWNandGraphCubicToPrintedProgram_run
    (input : CaiFuGWNandGraphCubicSource) :
    caiFuGWNandGraphCubicToPrintedProgram.run input =
      CaiFuGWNandGraphCubicSource.toPrintedCubic input := by
  apply Subtype.ext
  rfl

/-- One standard-TM2 compilation from an ordinary cubic planar graph
source into the exact one-binary degree-{3,4} encoded incidence source. -/
noncomputable def caiFuGWNandGraphCubicToDegree34Program :
    SymPlGH.Complexity.Structured.Program
      CaiFuGWNandGraphCubicSource
      (CaiFuGWBinaryDegree34Source caiFuGWNandSinglePresentation)
      caiFuGWNandGraphCubicSourceBitEncoding
      (caiFuGWBinaryDegree34SourceBitEncoding
        caiFuGWNandSinglePresentation) :=
  caiFuGWNandCubicMixedToDegree34Program.comp
    caiFuGWNandGraphCubicToPrintedProgram

/-- The cubic-to-degree-three-and-four program preserves the value. -/
theorem caiFuGWNandGraphCubicToDegree34Program_value
    (input : CaiFuGWNandGraphCubicSource) :
    SymPlGH.Bridge.fixedLanguageRawPlanarIncidenceCSPValue
        caiFuGWNandSinglePresentation
        (languageOfList
          caiFuGWNandSinglePresentation.palette.right)
        (caiFuGWNandGraphCubicToDegree34Program.run input).val =
      (Nat.card {cover : Finset
          (Fin (SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
            input.val.val.underlying
            (input.val.val.underlying_valid input.val.property.1)).val.variableCount) //
        GraphVertexCover
          (SymPlGH.Problem.GraphMatrix.edgesOfCode
            (SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
              input.val.val.underlying
              (input.val.val.underlying_valid input.val.property.1))) cover} : ℚ) := by
  simpa [caiFuGWNandGraphCubicToDegree34Program,
    CaiFuGWNandGraphCubicSource.toPrintedCubic] using
    caiFuGWNandCubicMixed_sourceValue
      (CaiFuGWNandGraphCubicSource.toPrintedCubic input)

end SymPlGH.Bridge
