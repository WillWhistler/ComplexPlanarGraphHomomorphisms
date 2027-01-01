module

public import SymPlGH.Problem.Bipartite.BipartiteConnectedReduction
public import SymPlGH.Complexity.Structured.Conditional
public import PlanarHom.ConditionalMachines
public import PlanarHom.LocalProgramBridge

/-!
# Public connected graph router for the bipartite block reduction

The computed two-colouring selects the original public graph when it is
proper. A fixed one-vertex plane graph provides a valid connected
proper-side input when the test rejects. The router prints exactly one
of those two public graph words with a standard polynomial-time TM2.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.TwoSorted
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

/-- Connected public GH graphs, including the empty graph. -/
def ConnectedPublicGraph (input : PlaneGraphInput) : Prop :=
  (input.val.toGraph
    (Classical.choose input.property)).Preconnected

/-- Connected public plane graph inputs. -/
abbrev ConnectedPublicGraphInput :=
  {input : PlaneGraphInput // ConnectedPublicGraph input}

/-- The bit encoding of `ConnectedPublicGraphInput`. -/
abbrev connectedPublicGraphBits :
    SymPlGH.BitEncoding ConnectedPublicGraphInput :=
  SymPlGH.BitEncoding.restrict
    publicInputBits.toFinEncoding ConnectedPublicGraph

def singletonPublicGraph : PlaneGraphInput := by
  let graph : PlanarCounting.Statement.GraphCode := ⟨1, []⟩
  have hvalid : graph.Valid := by
    intro edge
    exact Fin.elim0 edge
  refine ⟨graph, hvalid, ⟨{
    point := fun _ => (0, 0)
    point_injective := ?_
    curve := fun edge => Fin.elim0 edge
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_
  }⟩⟩
  · intro u v _
    exact Subsingleton.elim u v
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge

theorem singletonPublicGraph_proper :
    IsProperSide singletonPublicGraph
      (bipartiteSide singletonPublicGraph) := by
  intro edge
  exact Fin.elim0 edge

theorem singletonPublicGraph_connected :
    ConnectedPublicGraph singletonPublicGraph := by
  intro u v
  have hsub : Subsingleton (Fin singletonPublicGraph.val.vertices) := by
    change Subsingleton (Fin 1)
    infer_instance
  have heq : u = v := hsub.elim u v
  subst v
  exact Relation.ReflTransGen.refl

def fallbackConnectedProper :
    ConnectedProperBipartiteInput :=
  ⟨⟨singletonPublicGraph, singletonPublicGraph_proper⟩,
    singletonPublicGraph_connected⟩

/-- A connected public input becomes a connected proper-side input on
success, and the fixed singleton otherwise. -/
def routeConnectedPublicGraph
    (input : ConnectedPublicGraphInput) :
    ConnectedProperBipartiteInput :=
  if h : (bipartiteColoring input.val).1 = true then
    ⟨⟨input.val, bipartiteColoring_sound input.val h⟩,
      input.property⟩
  else fallbackConnectedProper

/-- When the bipartite colouring succeeds, routing a connected graph returns the same graph. -/
@[simp] theorem routeConnectedPublicGraph_of_success
    (input : ConnectedPublicGraphInput)
    (h : (bipartiteColoring input.val).1 = true) :
    (routeConnectedPublicGraph input).val.val = input.val := by
  simp [routeConnectedPublicGraph, h]

/-- A connected graph whose bipartite colouring fails is routed to the fixed fallback instance. -/
@[simp] theorem routeConnectedPublicGraph_of_failure
    (input : ConnectedPublicGraphInput)
    (h : (bipartiteColoring input.val).1 ≠ true) :
    (routeConnectedPublicGraph input) = fallbackConnectedProper := by
  simp [routeConnectedPublicGraph, h]

/-- The success bit of bipartite colouring is polynomial-time computable on connected public
    graphs. -/
theorem connectedPublicSuccess_fp :
    FP (publicInputBits.restrict ConnectedPublicGraph)
      BitEncoding.bool
      (fun input : ConnectedPublicGraphInput =>
        (bipartiteColoring input.val).1) := by
  have hcolor := publicMixedCode_fp.comp
    PlanarHom.BipartiteRankTwoTractability.fp_coloring
  have hflag := hcolor.comp
    (PlanarHom.Complexity.PairProjectionMachines.fp_fst
      BitEncoding.bool
      PlanarHom.PlanarityParitySolver.assignmentCode)
  have hsource : FP publicInputBits BitEncoding.bool
      (fun input : PlaneGraphInput =>
        (bipartiteColoring input).1) := hflag
  exact FP.transportInput Subtype.val (fun _ => rfl) hsource

/-- The polynomial-time program sending `input` to `(bipartiteColoring input.val).1`. -/
def connectedPublicSuccessProgram :
    Program ConnectedPublicGraphInput Bool
      connectedPublicGraphBits SymPlGH.boolBitEncoding :=
  connectedPublicSuccess_fp.toLocalProgram
    SymPlGH.boolBitEncoding (fun _ => rfl)

/-- The success program returns the success bit of the bipartite colouring of the graph. -/
@[simp] theorem connectedPublicSuccessProgram_run
    (input : ConnectedPublicGraphInput) :
    connectedPublicSuccessProgram.run input =
      (bipartiteColoring input.val).1 := rfl

/-- The routed graph is physically selected from two complete public
graph words. Its proof of connectedness and proper colouring has zero
encoded cost. -/
def routeConnectedPublicGraphProgram :
    Program ConnectedPublicGraphInput
      ConnectedProperBipartiteInput
      connectedPublicGraphBits connectedProperBipartiteBits := by
  let original := Program.eraseSubtype
    publicInputBits.toFinEncoding ConnectedPublicGraph
  let fixed := constant connectedPublicGraphBits
    publicInputBits.toFinEncoding singletonPublicGraph
  let raw := (selectByBool publicInputBits.toFinEncoding).comp
    (connectedPublicSuccessProgram.fanout
      (original.fanout fixed))
  have hproper : ∀ input : ConnectedPublicGraphInput,
      IsProperSide (raw.run input)
        (bipartiteSide (raw.run input)) := by
    intro input
    change IsProperSide
      (if (bipartiteColoring input.val).1 then input.val
        else singletonPublicGraph)
      (bipartiteSide
        (if (bipartiteColoring input.val).1 then input.val
          else singletonPublicGraph))
    cases h : (bipartiteColoring input.val).1 with
    | false => simpa [h] using singletonPublicGraph_proper
    | true => simpa [h] using
        bipartiteColoring_sound input.val h
  let proper := raw.certifyOutput
    (predicate := fun graph =>
      IsProperSide graph (bipartiteSide graph)) hproper
  have hconnected : ∀ input : ConnectedPublicGraphInput,
      ConnectedProperBipartite (proper.run input) := by
    intro input
    change ConnectedPublicGraph
      (if (bipartiteColoring input.val).1 then input.val
        else singletonPublicGraph)
    cases h : (bipartiteColoring input.val).1 with
    | false => simpa [h] using singletonPublicGraph_connected
    | true => simpa [h] using input.property
  exact (proper.certifyOutput
    (predicate := ConnectedProperBipartite) hconnected).transport
    routeConnectedPublicGraph (by
      intro input
      apply Subtype.ext
      apply Subtype.ext
      dsimp [proper]
      dsimp [raw]
      dsimp [original, fixed]
      by_cases h : (bipartiteColoring input.val).1 = true
      · simp [routeConnectedPublicGraph, h]
      · have hfalse : (bipartiteColoring input.val).1 = false := by
          cases hb : (bipartiteColoring input.val).1 <;> simp_all
        simp [routeConnectedPublicGraph, h,
          fallbackConnectedProper])

/-- The routing program routes a connected graph. -/
@[simp] theorem routeConnectedPublicGraphProgram_run
    (input : ConnectedPublicGraphInput) :
    routeConnectedPublicGraphProgram.run input =
      routeConnectedPublicGraph input := rfl

end
end SymPlGH.GHStatement
