module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourRegularCoverCode
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZGeneralPublicCoverValue
public import PlanarHom.FisherIncidenceAlgebra

/-!
# Public planar cover regularization

The numeric printer has the graph of the ribbon construction. Its
public code is planar, has the same cover count for every edge mask,
and is four-regular on a cubic source with a perfect matching mask.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarCounting.Statement
open SymPlGH.GHStatement (publicInputBits)
open PlanarHom MultiGraph PlanarHom.GraphDegreeMachines
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

abbrev plainGraph (input : PlaneGraphInput) :=
  input.val.toPlanarHomCode.toMultiGraph input.to_planar_hom_planar_valid.1

abbrev BooleanCSPCaiFuGWFourRegularCoverPublic.mixedGraph (input : PlaneGraphInput) :=
  input.val.toPlanarHomMixedCode.toMultiGraph input.to_planar_hom_mixed_planar_valid.1
open BooleanCSPCaiFuGWFourRegularCoverPublic

private def plainToMixed (input : PlaneGraphInput) :
    IncidenceEquiv (plainGraph input) (mixedGraph input) :=
  let valid := Classical.choose input.property
  (input.val.publicPlanarHomIncidenceEquiv valid).symm.trans
    (input.val.publicMixedIncidenceEquiv valid)

private theorem mixedDegree_eq_plain (input : PlaneGraphInput)
    (vertex : Fin input.val.vertices) :
    PlanarHom.GraphDegreeMachines.degree input.val.toPlanarHomMixedCode vertex.val =
      (plainGraph input).degree vertex :=
  (degree_toMultiGraph _ input.to_planar_hom_mixed_planar_valid.1 vertex).trans
    ((plainToMixed input).degree_eq vertex)

/-- Perfectness of a mask is independent of the fixed binary label
added by the public graph-to-mixed recoder. -/
theorem publicPlainPerfectMatching_of_mixedMask (input : PlaneGraphInput) (mask : List Bool)
    (perfect : (mixedGraph input).PerfectMatching
      (Finset.univ.filter (fun edge : Fin input.val.toPlanarHomMixedCode.edges.length =>
        mask[edge.val]?.getD false = true))) :
    (plainGraph input).PerfectMatching (fourRegularCoverMask input.val.toPlanarHomCode mask) := by
  let i := plainToMixed input
  apply (i.perfectMatching_map_iff _).mp
  have hmask : (fourRegularCoverMask input.val.toPlanarHomCode mask).map i.edge.toEmbedding =
      Finset.univ.filter (fun edge : Fin input.val.toPlanarHomMixedCode.edges.length =>
        mask[edge.val]?.getD false = true) := by
    ext edge
    obtain ⟨old, rfl⟩ := i.edge.surjective edge
    rw [Finset.mem_map_equiv, mem_fourRegularCoverMask]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hindex : (i.edge old).val = old.val := rfl
    rw [Equiv.symm_apply_apply, hindex]
  rwa [hmask]

theorem publicFourRegularCoverCode_planar (input : PlaneGraphInput) (mask : List Bool) :
    (fourRegularCoverNumericCode input.val.toPlanarHomCode mask).PlanarValid := by
  let valid := input.to_planar_hom_planar_valid
  refine ⟨fourRegularCoverNumericCode_valid _ valid.1 mask, ?_⟩
  exact (fourRegularCoverNumericCodeIncidenceEquiv _ valid.1 mask).planar_iff.mp
    (fourRegularCoverGraph_planar _ _ valid.2)

/-- The public plane graph input of the four-regular cover. -/
def publicFourRegularCoverInput (input : PlaneGraphInput) (mask : List Bool) :
    PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomPlanarValid
    (fourRegularCoverNumericCode input.val.toPlanarHomCode mask)
    (publicFourRegularCoverCode_planar input mask)

abbrev SourceBits_booleanCSPCaiFuGWFourRegularCoverPublic := publicInputBits.toFinEncoding
abbrev BooleanCSPCaiFuGWFourRegularCoverPublic.MaskBits := SymPlGH.listBitEncoding SymPlGH.boolBitEncoding

/-- Standard TM2 public graph printer. The mask and all vertex and
edge counts are paid for by the original physical frames. -/
def publicFourRegularCoverInputProgram :
    Program (PlaneGraphInput × List Bool) PlaneGraphInput
      (SymPlGH.prodBitEncoding SourceBits_booleanCSPCaiFuGWFourRegularCoverPublic MaskBits) SourceBits_booleanCSPCaiFuGWFourRegularCoverPublic := by
  let raw := xzzNumericGraphToPublicProgram.comp publicFourRegularCoverNumericProgram
  refine
    { run := fun input => publicFourRegularCoverInput input.1 input.2
      outputSize := ?_
      polytime := ?_ }
  · apply PolynomialOutputSize.transport_encoding (inputMap := id)
      (raw := raw.outputSize)
    · intro _; rfl
    · intro _; rfl
  · apply PolytimeComputable.transport_encoding (inputMap := id)
      (raw := raw.polytime)
    · intro _; rfl
    · intro _; rfl

/-- The public cover program computes the four-regular cover input. -/
@[simp] theorem publicFourRegularCoverInputProgram_run (input : PlaneGraphInput)
    (mask : List Bool) :
    publicFourRegularCoverInputProgram.run (input, mask) =
      publicFourRegularCoverInput input mask := rfl

/-- The public four-regular cover input of a cubic plane graph has all degrees four. -/
theorem publicFourRegularCoverInput_degree (input : PlaneGraphInput) (mask : List Bool)
    (cubic : ∀ vertex : Fin input.val.vertices,
      PlanarHom.GraphDegreeMachines.degree input.val.toPlanarHomMixedCode vertex.val = 3)
    (perfect : (plainGraph input).PerfectMatching
      (fourRegularCoverMask input.val.toPlanarHomCode mask)) :
    ∀ vertex : Fin (publicFourRegularCoverInput input mask).val.vertices,
      PlanarHom.GraphDegreeMachines.degree
        (publicFourRegularCoverInput input mask).val.toPlanarHomMixedCode vertex.val = 4 := by
  intro vertex
  rw [mixedDegree_eq_plain]
  let i := fourRegularCoverNumericCodeIncidenceEquiv
    input.val.toPlanarHomCode input.to_planar_hom_planar_valid.1 mask
  obtain ⟨body, hbody⟩ := i.vertex.surjective vertex
  change i.vertex body = vertex at hbody
  rw [← hbody]
  have hbase (v : Fin input.val.vertices) : (plainGraph input).degree v = 3 :=
    (mixedDegree_eq_plain input v).symm.trans (cubic v)
  exact (i.degree_eq body).trans (fourRegularCoverGraph_regular _ _ hbase perfect body)

/-- The public four-regular cover input has the same public cover value as the original input. -/
theorem publicFourRegularCoverInput_value (input : PlaneGraphInput) (mask : List Bool) :
    caiFuXZZGeneralPublicCoverValue (publicFourRegularCoverInput input mask) =
      caiFuXZZGeneralPublicCoverValue input := by
  unfold caiFuXZZGeneralPublicCoverValue
  rw [xzzPublicVertexCover_card_eq_planarHomCode, xzzPublicVertexCover_card_eq_planarHomCode]
  let i := fourRegularCoverNumericCodeIncidenceEquiv
    input.val.toPlanarHomCode input.to_planar_hom_planar_valid.1 mask
  let coverTransport := Equiv.subtypeEquiv
    (Equiv.arrowCongr i.vertex (Equiv.refl Bool))
    (fun selected => (xzzGraphCover_incidence_iff _ _ i selected).symm)
  let extend := fourRegularCoverGraphCoverEquiv
    (plainGraph input) (fourRegularCoverMask input.val.toPlanarHomCode mask)
  exact congrArg (fun n : ℕ => (n : ℚ)) (Nat.card_congr (extend.trans coverTransport).symm)

end

end SymPlGH.Bridge
