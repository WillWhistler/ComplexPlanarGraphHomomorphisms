module

public import SymPlGH.Problem.Public.PublicBoundaryDiscWriter
public import SymPlGH.Problem.ComputedRotationCutLift

/-!
# Corner hosts and inherited charges on a public boundary

At a computed face successor the next corner is rooted at the other
end of the current edge. Darts that revisit an input vertex therefore
use the same address and the same inherited shore bit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarCounting.Statement SymPlGH.Source SymPlGH.Medial
open PlanarHom.RadialPotts.Assembly

abbrev PublicBoundaryDiscHosts.mixed (input : PlaneGraphInput) := input.val.toPlanarHomMixedCode
open PublicBoundaryDiscHosts
abbrev PublicBoundaryDiscHosts.valid (input : PlaneGraphInput) := Classical.choose input.property
abbrev PublicBoundaryDiscHosts.mixedValid (input : PlaneGraphInput) := input.val.toPlanarHomMixedCode_valid (valid input)

/-- Physical edge occurrence of a dart in the computed public map. -/
def publicDiscDartEdge (input : PlaneGraphInput)
    (dart : Fin (publicBoundaryDiscMap input).dartCount) : Fin input.val.edges.length :=
  ⟨dart.val / 2, by
    have count : (publicBoundaryDiscMap input).dartCount = 2 * input.val.edges.length :=
      GraphCode.computedMap_dartCount input.val (valid input)
    have hd : dart.val < 2 * input.val.edges.length := count ▸ dart.isLt
    omega⟩

/-- Original public vertex at the root of a computed-map dart. -/
def publicBoundaryDiscHost (input : PlaneGraphInput)
    (dart : Fin (publicBoundaryDiscMap input).dartCount) : Fin input.val.vertices :=
  computedRotationDartHost (mixed input) (mixedValid input) dart

/-- The current and successor corner are the two actual endpoints of
the original edge, in the order read by the dart. -/
theorem publicBoundaryDiscHosts_endpoints (input : PlaneGraphInput)
    (dart : Fin (publicBoundaryDiscMap input).dartCount) :
    let graph := input.val.toGraph (valid input)
    let edge := publicDiscDartEdge input dart
    (publicBoundaryDiscHost input dart,
      publicBoundaryDiscHost input ((publicBoundaryDiscMap input).faceRotation dart)) =
      if dart.val % 2 = 1 then (graph.src edge, graph.dst edge) else (graph.dst edge, graph.src edge) := by
  dsimp only
  have next : publicBoundaryDiscHost input ((publicBoundaryDiscMap input).faceRotation dart) =
      publicBoundaryDiscHost input ((publicBoundaryDiscMap input).pairing dart) :=
    computedRotationDartHost_rotation (mixed input) (mixedValid input) _
  rw [next]
  obtain ⟨⟨edge, side⟩, eq⟩ := (dartIndexEquiv (mixed input).edges.length).surjective dart
  subst dart
  have h := arithmeticDart_dartIndexEquiv (edge, side)
  have number : (publicDiscDartEdge input (dartIndexEquiv (mixed input).edges.length (edge, side))).val =
      edge.val := congrArg Prod.fst h
  have orient : decide ((dartIndexEquiv (mixed input).edges.length (edge, side)).val % 2 = 1) =
      side := congrArg Prod.snd h
  simp only [publicBoundaryDiscHost, publicBoundaryDiscMap, GraphCode.computedMap,
    computedRotationMap_pairing_apply]
  have source :
      (input.val.toGraph (valid input)).src
          (publicDiscDartEdge input (dartIndexEquiv (mixed input).edges.length (edge, side))) =
        ((mixed input).toMultiGraph (mixedValid input)).src edge := by
    apply Fin.ext
    simp only [GraphCode.toGraph, PlanarHom.Complexity.MixedCode.toMultiGraph,
      GraphCode.toPlanarHomMixedCode, List.get_eq_getElem, List.getElem_map, number]
  have target :
      (input.val.toGraph (valid input)).dst
          (publicDiscDartEdge input (dartIndexEquiv (mixed input).edges.length (edge, side))) =
        ((mixed input).toMultiGraph (mixedValid input)).dst edge := by
    apply Fin.ext
    simp only [GraphCode.toGraph, PlanarHom.Complexity.MixedCode.toMultiGraph,
      GraphCode.toPlanarHomMixedCode, List.get_eq_getElem, List.getElem_map, number]
  rw [source, target]
  cases side <;> simp_all only [decide_eq_false_iff_not, decide_eq_true_eq,
    PlanarHom.PlanarityLRRealization.reversePerm, Equiv.coe_fn_mk,
    Bool.not_false, Bool.not_true, computedRotationDartHost_first, computedRotationDartHost_second,
    ↓reduceIte]

end SymPlGH.Record
