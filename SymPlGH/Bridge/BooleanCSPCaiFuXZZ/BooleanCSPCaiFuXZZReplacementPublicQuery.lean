module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3ReplacementGraphCode
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWNandPublicCubicCompiler
public import SymPlGH.Problem.Public.PublicMixedIncidence
public import SymPlGH.Problem.Public.PublicLocalCodeAlignment
public import PlanarHom.GraphDegreeSemantics

/-!
# Semantic public query for the literal XZZ replacement graph

From a planar doubled-polygon host and planar capped blocks, the
ordinal replacement graph is a public planar graph with cubic degree
and a proper bipartition. It can therefore enter the checked
public-cubic-to-NAND source compiler. The map from encoded source
graphs to these replacement words still requires a paid printer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.Complexity
open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Problem.GraphMatrix

variable {V E : Type} [DecidableEq (Dart E)]
    {G : PlanarHom.MultiGraph V E} [Fintype E]

/-- The plane input of the replacement graph, given planar host and gadgets. -/
noncomputable def xzzFig3ReplacementPlaneInput
    (R : RotationRows G) (s t : ℕ)
    (hhost : (caiFuXZZDoublePolygon R).Planar)
    (hcycle : TwoTerminal.PlanarEdgeGadget (xzzFig3SBlock s))
    (hcross : TwoTerminal.PlanarEdgeGadget (xzzFig3SBlock t)) :
    PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomPlanarValid
    (xzzFig3ReplacementGraphCode R s t)
    (xzzFig3ReplacementGraphCode_planarValid R s t hhost hcycle hcross)

/-- The replacement plane input has the replacement graph code. -/
@[simp] theorem xzzFig3ReplacementPlaneInput_code
    (R : RotationRows G) (s t : ℕ)
    (hhost : (caiFuXZZDoublePolygon R).Planar)
    (hcycle : TwoTerminal.PlanarEdgeGadget (xzzFig3SBlock s))
    (hcross : TwoTerminal.PlanarEdgeGadget (xzzFig3SBlock t)) :
    (xzzFig3ReplacementPlaneInput R s t hhost hcycle hcross).val.toPlanarHomCode =
      xzzFig3ReplacementGraphCode R s t := by
  simp [xzzFig3ReplacementPlaneInput]

private theorem graphVertexCover_publicEndpointRow_iff
    (input : PlaneGraphInput)
    (cover : Finset (Fin input.val.vertices)) :
    GraphVertexCover (edgesOfCode (PlaneGraphInput.toLocalGraphCode input)) cover ↔
      ∀ edge : Fin input.val.edges.length,
        (input.val.toGraph (Classical.choose input.property)).src edge ∈ cover ∨
          (input.val.toGraph (Classical.choose input.property)).dst edge ∈ cover := by
  rw [PlaneGraphInput.edgesOfCode_toLocalGraphCode]
  constructor
  · intro h edge
    exact h _ (List.mem_ofFn.mpr ⟨edge, rfl⟩)
  · intro h pair hpair
    obtain ⟨edge, rfl⟩ := List.mem_ofFn.mp hpair
    exact h edge

/-- The public local-NAND source counts the same covers as the
underlying occurrence graph, with no special handling of loops. -/
theorem xzzPublicVertexCover_card_eq_graphCover
    (input : PlaneGraphInput) :
    Nat.card {cover : Finset (Fin input.val.vertices) //
      GraphVertexCover (edgesOfCode (PlaneGraphInput.toLocalGraphCode input)) cover} =
      Nat.card {selected : Fin input.val.vertices → Bool //
        XzzGraphCover
          (toPlanarHomGraph
            (input.val.toGraph (Classical.choose input.property))) selected} := by
  let H := toPlanarHomGraph
    (input.val.toGraph (Classical.choose input.property))
  calc
    _ = Nat.card {cover : Finset (Fin input.val.vertices) //
        ∀ edge : Fin input.val.edges.length,
          H.src edge ∈ cover ∨ H.dst edge ∈ cover} := by
            apply Nat.card_congr
            exact Equiv.subtypeEquivRight
              (graphVertexCover_publicEndpointRow_iff input)
    _ = _ := (Nat.card_congr
      (caiFuXZZCoverBitsFinsetEquiv (G := H))).symm

/-- The number of vertex covers equals the planar homomorphism count of the corresponding code. -/
theorem xzzPublicVertexCover_card_eq_planarHomCode
    (input : PlaneGraphInput) :
    Nat.card {cover : Finset (Fin input.val.vertices) //
      GraphVertexCover (edgesOfCode (PlaneGraphInput.toLocalGraphCode input)) cover} =
      Nat.card {selected : Fin input.val.toPlanarHomCode.vertices → Bool //
        XzzGraphCover
          (input.val.toPlanarHomCode.toMultiGraph
            (input.val.to_planar_hom_valid (Classical.choose input.property))) selected} := by
  let i := input.val.publicPlanarHomIncidenceEquiv
    (Classical.choose input.property)
  calc
    _ = Nat.card {selected : Fin input.val.vertices → Bool //
        XzzGraphCover
          (toPlanarHomGraph
            (input.val.toGraph (Classical.choose input.property))) selected} :=
          xzzPublicVertexCover_card_eq_graphCover input
    _ = _ := by
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight (fun selected => by
        have hfun : (fun w => selected (i.vertex.symm w)) = selected := by
          funext w
          rfl
        simpa only [hfun] using
          (xzzGraphCover_incidence_iff _ _ i selected).symm)

end SymPlGH.Bridge
