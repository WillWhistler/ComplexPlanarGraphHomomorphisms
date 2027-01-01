module

public import SymPlGH.Problem.IsolateWeightTransfer
public import PlanarHom.UnaryNatConversionMachine
public import PlanarHom.MaterializedFieldListMachines
public import PlanarHom.ListMapMachines
public import SymPlGH.Problem.EvenDegreeMachine
public import PlanarHom.ListReverseMachines

/-!
# Public graph degree records for the no-field Ising-grid palette

The no-unary-field case has one record per public graph vertex: its
full incidence degree and an empty mark vector. The source degree
machine emits descending vertex order, so the physical list is
reversed before applying the local twin-moment programs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open scoped BigOperators

/-- The degree records of a public graph for the no-field Ising compiler. -/
def isingTwinPlainRecords (input : PlaneGraphInput) :
    List (ℕ × (Fin 0 → ℕ)) :=
  ((PlanarHom.GraphDegreeMachines.degrees
    input.val.toPlanarHomMixedCode).reverse).map
      (fun degree => (degree, fun index : Fin 0 => Fin.elim0 index))

/-- The public graph's full incidence degree agrees with the degree
counted by the physical mixed-code machine, including loops. -/
theorem public_siteDegree_eq_mixedDegree
    (graph : PlanarCounting.Statement.GraphCode)
    (hvalid : graph.Valid) (vertex : Fin graph.vertices) :
    siteIncidenceDegree (graph.toGraph hvalid)
        Finset.univ vertex =
      PlanarHom.GraphDegreeMachines.degree
        graph.toPlanarHomMixedCode vertex.val := by
  classical
  have hdegree :
      siteIncidenceDegree (graph.toGraph hvalid)
          Finset.univ vertex =
        (graph.edges.map (fun ends =>
          (if ends.1 = vertex.val then 1 else 0) +
            (if ends.2 = vertex.val then 1 else 0))).sum := by
    simp only [siteIncidenceDegree]
    rw [← Fin.sum_univ_fun_getElem]
    simp [GraphCode.toGraph, Fin.ext_iff,
      List.get_eq_getElem]
  rw [hdegree, PlanarHom.GraphDegreeMachines.degree_sum]
  simp [GraphCode.toPlanarHomMixedCode, List.map_map,
    Function.comp_def]

/-- The printed list is in the canonical order of the public vertex
carrier, including zero vertices and any number of isolates. -/
theorem isingTwinPlainRecords_eq_ofFn
    (input : PlaneGraphInput) :
    isingTwinPlainRecords input =
      List.ofFn (fun vertex : Fin input.val.vertices =>
        (siteIncidenceDegree
          (input.val.toGraph (Classical.choose input.property))
          Finset.univ vertex,
          fun index : Fin 0 => Fin.elim0 index)) := by
  classical
  simp only [isingTwinPlainRecords,
    PlanarHom.GraphDegreeMachines.degrees,
    List.map_reverse, List.reverse_reverse, List.map_map]
  apply List.ext_getElem
  · simp [GraphCode.toPlanarHomMixedCode]
  · intro index hleft hright
    simp only [List.getElem_map, List.getElem_range,
      List.getElem_ofFn]
    simp only [Function.comp_apply]
    congr 1
    exact (public_siteDegree_eq_mixedDegree input.val
      (Classical.choose input.property)
      ⟨index, by simpa using hright⟩).symm

/-- A standard polynomial-time TM2 prints the canonical degree
records directly from the public bitized graph word. -/
theorem fp_isingTwinPlainRecords :
    FP publicInputBits
      (isingTwinMomentEncoding 0).list
      isingTwinPlainRecords := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hinput : FP publicInputBits
      (PlanarHom.Complexity.MixedCode.encoding.restrict
        (PlanarHom.Complexity.MixedCode.PlanarValid 1 0))
      PlaneGraphInput.toPlanarHomMixedInput :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hdecode PlaneGraphInput.toPlanarHomMixedInput_polytime
  have hview : FP
      (PlanarHom.Complexity.MixedCode.encoding.restrict
        (PlanarHom.Complexity.MixedCode.PlanarValid 1 0))
      PlanarHom.Complexity.MixedCode.encoding Subtype.val :=
    fp_code_view _ _ _ (fun _ => rfl)
  have hdegrees := (hinput.comp hview).comp
    PlanarHom.GraphDegreeMachines.fp_degrees
  have hreverse := hdegrees.comp
    (PlanarHom.ListReverseMachines.fp_reverse BitEncoding.unaryNat)
  have hitem : FP BitEncoding.unaryNat
      (isingTwinMomentEncoding 0)
      (fun degree =>
        (degree, fun index : Fin 0 => Fin.elim0 index)) :=
    (fp_id BitEncoding.unaryNat).pair
      (fp_const BitEncoding.unaryNat
        (BitEncoding.unaryNat.vector 0)
        (fun index : Fin 0 => Fin.elim0 index))
  exact hreverse.comp
    (PlanarHom.ListMapMachines.fp_map
      BitEncoding.unaryNat (isingTwinMomentEncoding 0)
      (fun degree =>
        (degree, fun index : Fin 0 => Fin.elim0 index))
      hitem)

end SymPlGH.GHStatement
