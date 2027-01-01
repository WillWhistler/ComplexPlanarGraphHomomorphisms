module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourRegularCoverPublic
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWNandFixedDegreeSource

/-!
# The regular degree-four NAND model

A paid perfect matching mask regularizes the checked cubic cover
query. The fixed-copy printer reads the planarized graph incidences
and emits the official model with every equality row of arity four.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarCounting.Statement (PlaneGraphInput)
open SymPlGH.GHStatement (publicInputBits publicMixedCode_fp mixedToBinaryUnaryRaw)
open PlanarHom.Complexity
open SymPlGH.Statement SymPlGH.Problem.CSP SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

noncomputable section

abbrev P_booleanCSPCaiFuGWNandFixedFourSource := caiFuGWNandSinglePresentation
abbrev BooleanCSPCaiFuGWNandFixedFourSource.PublicBits := publicInputBits.toFinEncoding
open BooleanCSPCaiFuGWNandFixedFourSource
abbrev BooleanCSPCaiFuGWNandFixedFourSource.MaskBits := SymPlGH.listBitEncoding SymPlGH.boolBitEncoding
abbrev BooleanCSPCaiFuGWNandFixedFourSource.CubicBits := caiFuXZZCubicBipartitePlaneSourceBitEncoding
abbrev BooleanCSPCaiFuGWNandFixedFourSource.Model := CaiFuGWBinaryPlaneFixedDegreeModel P_booleanCSPCaiFuGWNandFixedFourSource 4
abbrev ModelBits := caiFuGWBinaryPlaneFixedDegreeModelBitEncoding P_booleanCSPCaiFuGWNandFixedFourSource 4
abbrev BooleanCSPCaiFuGWNandFixedFourSource.Answer := valueBitEncoding P_booleanCSPCaiFuGWNandFixedFourSource

def RegularFour (input : PlaneGraphInput) : Prop :=
  ∀ vertex : Fin input.val.vertices,
    PlanarHom.GraphDegreeMachines.degree input.val.toPlanarHomMixedCode vertex.val = 4

/-- Four-regular public plane graph inputs. -/
abbrev CaiFuGWFourRegularPlaneSource := {input : PlaneGraphInput // RegularFour input}

/-- The bit encoding of `CaiFuGWFourRegularPlaneSource`. -/
def caiFuGWFourRegularPlaneSourceBitEncoding :
    SymPlGH.BitEncoding CaiFuGWFourRegularPlaneSource :=
  SymPlGH.BitEncoding.restrict PublicBits RegularFour

abbrev RegularBits := caiFuGWFourRegularPlaneSourceBitEncoding

def publicMixedAsSignedNand (input : PlaneGraphInput) : CaiFuSignedNandPlanarSource := by
  let graph := input.val.toPlanarHomMixedCode
  have planar := input.to_planar_hom_mixed_planar_valid
  refine ⟨graph, ⟨⟨planar.1.1, ?_⟩, planar.2⟩⟩
  intro unary hunary
  simp [graph, PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode] at hunary

def publicMixedAsSignedNandProgram :
    Program PlaneGraphInput CaiFuSignedNandPlanarSource PublicBits
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding
        (MixedCode.PlanarValid 1 1)) :=
  (publicMixedCode_fp.toLocalProgram MixedCode.encoding.toFinEncoding (fun _ => rfl)).certifyOutput
    (fun input => (publicMixedAsSignedNand input).property)

private theorem publicLocalGraphCode_eq_underlying (input : PlaneGraphInput) :
    SymPlGH.GHStatement.PlaneGraphInput.toLocalGraphCode input =
      GraphCode.toLocalCode input.val.toPlanarHomMixedCode.underlying
        (input.val.toPlanarHomMixedCode.underlying_valid input.to_planar_hom_mixed_planar_valid.1) := by
  rw [SymPlGH.GHStatement.PlaneGraphInput.toLocalGraphCode_eq_ofEdges, GraphCode.toLocalCode]
  change ofEdges input.val.vertices (SymPlGH.GHStatement.publicEndpointRow input) =
    ofEdges input.val.vertices _
  congr 1
  simp [SymPlGH.GHStatement.publicEndpointRow, sourceEdges,
    PlanarCounting.Statement.GraphCode.toGraph,
    PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode, MixedCode.underlying]
  funext edge
  rfl

/-- The public vertex cover value of a cubic bipartite plane source is its general cover value. -/
theorem caiFuXZZPublicVertexCoverValue_eq_general (input : CaiFuXZZCubicBipartitePlaneSource) :
    caiFuXZZPublicVertexCoverValue input = caiFuXZZGeneralPublicCoverValue input.val := by
  unfold caiFuXZZPublicVertexCoverValue
  rw [← publicLocalGraphCode_eq_underlying]
  rfl

theorem fourRegularRaw_leftDegree (input : CaiFuGWFourRegularPlaneSource)
    (row : Row (caiFuSignedNandCandidateRawCode caiFuGWNandDegree34Palette
      (publicMixedAsSignedNand input.val)).edgeCount)
    (hrow : row ∈ (caiFuSignedNandCandidateRawCode caiFuGWNandDegree34Palette
      (publicMixedAsSignedNand input.val)).left) :
    row.ports.length = 4 := by
  obtain ⟨vertex, hdegree⟩ := caiFuSignedNandCubic_physicalRow_length_eq_incident
    (publicMixedAsSignedNand input.val) rfl hrow
  rw [hdegree, caiFuGWNand_incidentRow_length_eq_degree]
  exact input.property vertex

def fourRegularIncidenceProgram :
    Program CaiFuGWFourRegularPlaneSource (CaiFuGWBinaryDegree34Source P_booleanCSPCaiFuGWNandFixedFourSource) RegularBits
      (caiFuGWBinaryDegree34SourceBitEncoding P_booleanCSPCaiFuGWNandFixedFourSource) := by
  let mixed := publicMixedAsSignedNandProgram.comp (Program.eraseSubtype PublicBits RegularFour)
  let pair := (caiFuSignedNandCandidatePairProgram caiFuGWNandDegree34Palette).comp mixed
  let source := pair.certifyOutput (fun input =>
    caiFuGWNandMixed_rawPlanarValid (publicMixedAsSignedNand input.val) rfl)
  exact source.certifyOutput (by
    intro input row hrow
    exact Or.inr (fourRegularRaw_leftDegree input row hrow))

/-- The official one-binary planar model query for a four-regular
graph has exactly the original graph's ordered edge incidence. -/
def caiFuGWFourRegularToNandModelProgram :
    Program CaiFuGWFourRegularPlaneSource Model RegularBits ModelBits :=
  ((caiFuGWBinaryDegree34ToPlaneModelProgram P_booleanCSPCaiFuGWNandFixedFourSource).comp fourRegularIncidenceProgram).certifyOutput (by
    intro input row hrow
    let incidence := fourRegularIncidenceProgram.run input
    have hlen : row.ports.length ∈
        ((caiFuGWBinaryDegree34ToPlaneModelProgram P_booleanCSPCaiFuGWNandFixedFourSource).run incidence).val.val.left.map
          (fun old => old.ports.length) :=
      List.mem_map.mpr ⟨row, hrow, rfl⟩
    rw [caiFuGWBinaryDegree34ToPlaneModel_leftDegrees] at hlen
    obtain ⟨old, hold, hdegree⟩ := List.mem_map.mp hlen
    exact hdegree.symm.trans (fourRegularRaw_leftDegree input old hold))

/-- The planar Holant value of the compiled NAND model of a four-regular plane source is its
    general cover value. -/
theorem caiFuGWFourRegularToNandModel_value (input : CaiFuGWFourRegularPlaneSource) :
    planarHolantTarget (caiFuBoundedCopyPresentation P_booleanCSPCaiFuGWNandFixedFourSource 4)
        (caiFuGWFourRegularToNandModelProgram.run input).val.val =
      caiFuXZZGeneralPublicCoverValue input.val := by
  let incidence := fourRegularIncidenceProgram.run input
  change planarHolantTarget (caiFuBoundedCopyPresentation P_booleanCSPCaiFuGWNandFixedFourSource 4)
    ((caiFuGWBinaryDegree34ToPlaneModelProgram P_booleanCSPCaiFuGWNandFixedFourSource).run incidence).val = _
  rw [caiFuGWBinaryDegree34ToPlaneModel_value, caiFuGWNandDegree34_value_eq_independentSets]
  have hcode : caiFuGWNandDegree34GraphCode incidence =
      SymPlGH.GHStatement.PlaneGraphInput.toLocalGraphCode input.val := by
    apply Subtype.ext
    rw [publicLocalGraphCode_eq_underlying]
    change mixedToBinaryUnaryRaw (publicMixedAsSignedNand input.val).val = _
    exact caiFuGWNandMixed_numeric_eq_graphCode _ rfl
  rw [hcode]
  exact congrArg (fun n : ℕ => (n : ℚ)) (graphIndependent_card_eq_vertexCover_card _)

abbrev MaskProgram :=
  Program CaiFuXZZCubicBipartitePlaneSource (List Bool) CubicBits MaskBits

def PerfectMask (matcher : MaskProgram) : Prop :=
  ∀ input : CaiFuXZZCubicBipartitePlaneSource,
    PlanarHom.MultiGraph.PerfectMatching
      (input.val.val.toPlanarHomMixedCode.toMultiGraph input.val.to_planar_hom_mixed_planar_valid.1)
      (Finset.univ.filter
        (fun edge : Fin input.val.val.toPlanarHomMixedCode.edges.length =>
          (matcher.run input)[edge.val]?.getD false = true))

/-- The only source algorithm needed at this seam supplies a mask
proved perfect on the literal ordered mixed graph. -/
def caiFuGWPublicCubicToFourRegularProgram (matcher : MaskProgram) (sound : PerfectMask matcher) :
    Program CaiFuXZZCubicBipartitePlaneSource CaiFuGWFourRegularPlaneSource CubicBits RegularBits :=
  let source := Program.eraseSubtype PublicBits _
  (publicFourRegularCoverInputProgram.comp (source.fanout matcher)).certifyOutput
    (fun input => publicFourRegularCoverInput_degree input.val (matcher.run input)
      input.property.1 (publicPlainPerfectMatching_of_mixedMask _ _ (sound input)))

/-- The finite-query reduction from public cubic graphs to the four-regular NAND model, given a
    perfect-matching program. -/
def caiFuGWPublicCubicToNandFixedFourFiniteQuery
    (matcher : MaskProgram) (sound : PerfectMask matcher) :
    StructuredFiniteQuery CubicBits ModelBits Answer Answer
      caiFuXZZPublicVertexCoverValue
      (fun input : Model =>
        planarHolantTarget (caiFuBoundedCopyPresentation P_booleanCSPCaiFuGWNandFixedFourSource 4) input.val.val) :=
  ({ transformProgram := caiFuGWFourRegularToNandModelProgram.comp
       (caiFuGWPublicCubicToFourRegularProgram matcher sound)
     recoverProgram := projectSecond CubicBits Answer
     correct := by
       intro input
       rw [Program.comp_run, caiFuGWFourRegularToNandModel_value]
       change caiFuXZZGeneralPublicCoverValue
         (publicFourRegularCoverInput input.val (matcher.run input)) =
         caiFuXZZPublicVertexCoverValue input
       rw [publicFourRegularCoverInput_value, caiFuXZZPublicVertexCoverValue_eq_general] } :
    ProgramRecovery CubicBits ModelBits Answer Answer
      caiFuXZZPublicVertexCoverValue
      (fun input : Model =>
        planarHolantTarget (caiFuBoundedCopyPresentation P_booleanCSPCaiFuGWNandFixedFourSource 4) input.val.val)).toStructuredFiniteQuery 0

/-- A sound perfect-matching mask program makes the fixed degree-four model encoded hard. -/
theorem caiFuGWNandFixedFourEncodedHard_of_matchingMask
    (matcher : MaskProgram) (sound : PerfectMask matcher) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard P_booleanCSPCaiFuGWNandFixedFourSource 4 := by
  intro problem
  obtain ⟨source⟩ := caiFuXZZPublicCubicCover_finiteHard problem
  let reduction := (caiFuGWPublicCubicToNandFixedFourFiniteQuery matcher sound).comp source
  obtain ⟨constant, exponent, bound⟩ := caiFuGWBinaryPlaneDegree34_polynomialOutputSize P_booleanCSPCaiFuGWNandFixedFourSource
  exact ⟨reduction.toOneRoundAdaptive ⟨constant, exponent, fun input => bound input.val⟩⟩

end

end SymPlGH.Bridge
