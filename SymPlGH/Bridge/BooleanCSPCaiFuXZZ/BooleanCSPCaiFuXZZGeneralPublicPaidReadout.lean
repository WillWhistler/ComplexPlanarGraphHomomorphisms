module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZGeneralPublicPaidTypedGrid
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZGeneralPublicCoverValue

/-!
# Exact readout on the arbitrary-degree active XZZ source

The grid's complete typed cubic bipartite answer list is fed to the
source-paid interpolation program. The source cover count is compared
with the public endpoint-only graph word used by the hardness input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.Complexity

abbrev N_booleanCSPCaiFuXZZGeneralPublicPaidReadout := BitEncoding.nat
abbrev BooleanCSPCaiFuXZZGeneralPublicPaidReadout.SourceEdge := N_booleanCSPCaiFuXZZGeneralPublicPaidReadout.prod (N_booleanCSPCaiFuXZZGeneralPublicPaidReadout.prod N_booleanCSPCaiFuXZZGeneralPublicPaidReadout)
open BooleanCSPCaiFuXZZGeneralPublicPaidReadout
abbrev BooleanCSPCaiFuXZZGeneralPublicPaidReadout.Triple := SourceEdge.toFinEncoding

/-- Covers of the public endpoint list are exactly covers of its
one-label mixed occurrence graph, including loops and parallel edges. -/
theorem caiFuXZZGeneralPublicCoverValue_eq_mixedCovers
    (input : PlaneGraphInput) :
    caiFuXZZGeneralPublicCoverValue input =
      (Nat.card {cover : Finset (Fin input.val.vertices) //
        ∀ e : Fin input.val.toPlanarHomMixedCode.edges.length,
          (input.val.toPlanarHomMixedCode.toMultiGraph
            input.to_planar_hom_mixed_planar_valid.1).src e ∈ cover ∨
          (input.val.toPlanarHomMixedCode.toMultiGraph
            input.to_planar_hom_mixed_planar_valid.1).dst e ∈ cover} : ℚ) := by
  let G₀ := toPlanarHomGraph
    (input.val.toGraph (Classical.choose input.property))
  let G₁ := input.val.toPlanarHomMixedCode.toMultiGraph
    input.to_planar_hom_mixed_planar_valid.1
  let i := input.val.publicMixedIncidenceEquiv
    (Classical.choose input.property)
  have hcard :
      Nat.card {selected : Fin input.val.vertices → Bool //
        XzzGraphCover G₀ selected} =
      Nat.card {selected : Fin input.val.vertices → Bool //
        XzzGraphCover G₁ selected} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun selected => by
      have hfun : (fun w => selected (i.vertex.symm w)) = selected := by
        funext w
        rfl
      simpa only [hfun] using
        (xzzGraphCover_incidence_iff G₀ G₁ i selected).symm)
  calc
    caiFuXZZGeneralPublicCoverValue input =
        (Nat.card {selected : Fin input.val.vertices → Bool //
          XzzGraphCover G₀ selected} : ℚ) := by
            exact congrArg (fun n : ℕ => (n : ℚ))
              (xzzPublicVertexCover_card_eq_graphCover input)
    _ = (Nat.card {selected : Fin input.val.vertices → Bool //
          XzzGraphCover G₁ selected} : ℚ) :=
            congrArg (fun n : ℕ => (n : ℚ)) hcard
    _ = _ := by
      exact congrArg (fun n : ℕ => (n : ℚ))
        (Nat.card_congr (caiFuXZZCoverBitsFinsetEquiv (G := G₁)))

/-- The complete typed Fig. 3 query grid, evaluated in source-paid
order, recovers the public planar vertex-cover value on any source
with no isolated vertices. -/
theorem caiFuXZZGeneralPublicPaidTypedGridProgram_coverValue
    (hhost : CaiFuXZZGeneralPublicComputedHostPlanarity)
    (input : PlaneGraphInput)
    (hincident : ∀ v : Fin input.val.vertices,
      ∃ a : Dart (Fin input.val.toPlanarHomMixedCode.edges.length),
        ((input.val.toPlanarHomMixedCode.toMultiGraph
          input.to_planar_hom_mixed_planar_valid.1).dartPair a).1 = v) :
    (xzzSourcePaidPhysicalReadoutProgram Triple).run
      (input.val.toPlanarHomMixedCode.edges,
        ((caiFuXZZGeneralPublicPaidTypedGridProgram hhost).run
          input).map caiFuXZZPublicVertexCoverValue) =
      caiFuXZZGeneralPublicCoverValue input := by
  rw [caiFuXZZGeneralPublicPaidTypedGridProgram_readout
    hhost input hincident]
  exact (caiFuXZZGeneralPublicCoverValue_eq_mixedCovers input).symm

end SymPlGH.Bridge
