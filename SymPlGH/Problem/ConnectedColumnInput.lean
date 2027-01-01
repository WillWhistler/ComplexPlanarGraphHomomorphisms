module

public import SymPlGH.Problem.Native.NativeColumnForwardInput
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedPublicComparison

/-!
# Connected inputs to the column sector writer

A connected component with at least one edge has no isolated
vertices. The row-first writer gives the coverage and orientation
needed by the corner and rooted probe reductions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.GraphComponentCode (support)
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Every connected sorted input with an edge can be written directly
for the native sector reduction, in the original direction. -/
theorem nativeSectorValid_forwardCode (input : ConnectedHostNonemptyPlaneInput)
    (edgeful : 0 < input.val.val.edges.length) :
    NativeSectorValid BareDegreeGuard (forwardCode input.val) := by
  let g := forwardCode input.val
  let good := (forwardCode_plane input.val).1
  let G := g.toMultiGraph good
  let code := input.val.toOrdinaryInput.val
  let valid := Classical.choose input.val.toOrdinaryInput.property
  let host := code.toGraph valid
  let transport := code.publicMixedIncidenceEquiv valid
  have connect (u v : Fin g.vertices) : G.componentSetoid Finset.univ u v := by
    let other (a b : Fin code.vertices) := G.componentSetoid Finset.univ (transport.vertex a) (transport.vertex b)
    have step {a b : Fin code.vertices} (link : host.EdgeStep a b) : other a b := by
      obtain ⟨e, ⟨src,dst⟩ | ⟨src,dst⟩⟩ := link
      · exact .rel _ _ ⟨transport.edge e, Finset.mem_univ _,
          (transport.src_eq e).trans (congrArg transport.vertex src),
          (transport.dst_eq e).trans (congrArg transport.vertex dst)⟩
      · exact .symm _ _ (.rel _ _ ⟨transport.edge e, Finset.mem_univ _,
          (transport.src_eq e).trans (congrArg transport.vertex src),
          (transport.dst_eq e).trans (congrArg transport.vertex dst)⟩)
    have path := input.property.2 (transport.vertex.symm u) (transport.vertex.symm v)
    have related {x y : Fin code.vertices} (path : Relation.ReflTransGen host.EdgeStep x y) : other x y := by
      induction path with
      | refl => exact .refl _
      | tail _ h ih => exact .trans _ _ _ ih (step h)
    have reaches := related path
    change G.componentSetoid Finset.univ (transport.vertex (transport.vertex.symm u))
      (transport.vertex (transport.vertex.symm v)) at reaches
    simpa only [Equiv.apply_symm_apply] using reaches
  have someEdge : 0 < g.edges.length := Nat.zero_lt_of_lt
    ((forwardCodeIncidence input.val).edge ⟨0,edgeful⟩).isLt
  have someVertex : 0 < g.vertices := Nat.zero_lt_of_lt (G.src ⟨0,someEdge⟩).isLt
  have reachable (u v : Fin g.vertices) : (support g).Reachable u v :=
    (PlanarHom.GraphComponentCode.support_reachable_iff g good u v).mpr
      ((PlanarHom.GraphComponentCode.componentSetoid_univ_iff_reach g good u v).mp (connect u v))
  let side (v : ℕ) := decide (input.val.val.leftVertices ≤ v)
  refine ⟨⟨forwardCode_plane input.val, ?_, someEdge, ?_⟩, ⟨{
    shore := side
    typed := ?_
    degree := fun _ _ => one_dvd _
    covered := ?_ }⟩⟩
  · exact (SimpleGraph.connected_iff_exists_forall_reachable (support g)).mpr ⟨⟨0,someVertex⟩, reachable _⟩
  · exact ⟨input.val.val.leftVertices, Nat.le_add_right _ _, fun e he =>
      let read := forwardCode_reads input.val e he
      ⟨read.1,read.2.1⟩⟩
  · intro e he
    have read := forwardCode_reads input.val e he
    rw [EdgeTyped, ite_eq_left read.2.2]
    exact ⟨decide_eq_false (Nat.not_le_of_lt read.1), decide_eq_true read.2.1⟩
  · intro v hv
    let : Nonempty (Fin g.edges.length) := ⟨⟨0,someEdge⟩⟩
    obtain ⟨⟨e,port⟩,eq⟩ := PlanarHom.Fisher.incident_of_connected connect (⟨v,hv⟩ : Fin g.vertices)
    have present := List.get_mem g.edges e
    refine ⟨g.edges.get e,present,(forwardCode_reads input.val _ present).2.2,?_⟩
    cases port
    · exact Or.inr (congrArg Fin.val eq)
    · exact Or.inl (congrArg Fin.val eq)

end SymPlGH.TwoSorted.NativeColumnCoupon
