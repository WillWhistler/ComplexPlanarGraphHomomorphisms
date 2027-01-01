module

public import SymPlGH.Problem.ComputedRotationEdgeBitsEquiv
public import PlanarHom.PlanarityLRDualReachability
public import SymPlGH.Source.Permutation.PermutationOrbitQuotient

/-!
# Vertex orbits of the computed rotation

The computed rotation row at an input vertex is one permutation
cycle. Two numbered darts therefore lie in one vertex orbit exactly
when they have the same input-graph host vertex. This excludes
isolated input vertices, which have no darts.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open SymPlGH.Source.Permutation
open PlanarHom.Complexity
open PlanarHom.PlanarityLRRealization
open PlanarHom.PlanarityLRConstraints
open PlanarHom.RadialPotts.Assembly
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open scoped Classical

private theorem rotationRows_sameCycle_iff_host_eq
    {V E : Type*} [Finite (Dart E)] [DecidableEq (Dart E)]
    {graph : PlanarHom.MultiGraph V E} (rows : RotationRows graph)
    (first second : Dart E) :
    rows.rotation.SameCycle first second ↔
      (graph.dartPair first).1 = (graph.dartPair second).1 := by
  constructor
  · intro hcycle
    obtain ⟨power, hpower⟩ := hcycle.exists_nat_pow_eq
    have hhost := rows.rotation_iterate_host first power
    rw [Equiv.Perm.iterate_eq_pow, hpower] at hhost
    exact hhost.symm
  · intro hhost
    obtain ⟨power, hpower⟩ :=
      rows.exists_rotation_iterate_of_sameHost first second hhost
    refine ⟨(power : ℤ), ?_⟩
    simpa [zpow_natCast, Equiv.Perm.iterate_eq_pow] using hpower

/-- Two darts of the computed map lie on the same rotation cycle
exactly when their input-graph endpoints coincide. -/
theorem computedRotationMap_rotation_sameCycle_iff_host_eq
    (code : MixedCode) {bt ut : ℕ} (hvalid : code.Valid bt ut)
    (first second : Fin (2 * code.edges.length)) :
    ((computedRotationMap code hvalid).rotationPermutation
      (computedRotationMap_wellFormed code hvalid)).SameCycle
        first second ↔
      computedRotationDartHost code hvalid first =
        computedRotationDartHost code hvalid second := by
  let index := dartIndexEquiv code.edges.length
  let rows : RotationRows (code.toMultiGraph hvalid) :=
    directRotationRows code hvalid (decideAligned code).2
  have hintertwines (dart : Dart (Fin code.edges.length)) :
      index (rows.rotation dart) =
        (computedRotationMap code hvalid).rotationPermutation
          (computedRotationMap_wellFormed code hvalid)
          (index dart) := by
    change index (rows.rotation dart) =
      (computedRotationMap code hvalid).rotation (index dart)
    rw [computedRotationMap_rotation_apply]
    rfl
  have htransport :=
    sameCycle_congr index hintertwines
      (index.symm first) (index.symm second)
  have htyped :=
    rotationRows_sameCycle_iff_host_eq rows
      (index.symm first) (index.symm second)
  change ((computedRotationMap code hvalid).rotationPermutation
      (computedRotationMap_wellFormed code hvalid)).SameCycle
        first second ↔
    ((code.toMultiGraph hvalid).dartPair (index.symm first)).1 =
      ((code.toMultiGraph hvalid).dartPair (index.symm second)).1
  convert htransport.symm.trans htyped using 1
  simp only [Equiv.apply_symm_apply]
  exact Iff.rfl

end SymPlGH.Medial
