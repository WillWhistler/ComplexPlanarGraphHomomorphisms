module

public import SymPlGH.Paper.Witnesses.PinnedAssemblyOrdinaryFP
public import SymPlGH.Paper.Witnesses.PinnedShoresOfDoubleFP

/-!
# The vertex factors with shores in polynomial time

On a pinned input with shores, the edge scalar to the number of edges times
the product of the vertex factors, where each vertex takes the local factor of
its own shore, is computed in polynomial time on `shoreBits`, for local
factors given as exponential polynomials in the degree:

* `fp_sideVertexFormData`: the machine, on the multigraph code, the pins and the
  shore pairs;
* `sideVertexForm_record`: its value on the data read from a pinned input
  with shores;
* `fp_sideVertexForm`: the composite on `shoreBits`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Core SymPlGH.Problem SymPlGH.Paper.Formula
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines SymPlGH.Bridge
open scoped BigOperators

section Vertex

variable {K : Type} [Field K] [Algebra ℚ K] {dimension q : ℕ}

/-- The edge scalar and the vertex factors on the multigraph code, the pins
and the shore pairs: a vertex on the left shore takes the local factor `RL`,
a vertex on the right shore the local factor `RR`. -/
def sideVertexForm (c : K) (ratio : Fin q → K) (RL RR : ℕ → K)
    (data : (MixedCode × List (ℕ × ℕ)) × List (ℕ × ℕ)) : K :=
  c ^ data.1.1.edges.length *
    ((List.range data.1.1.vertices).reverse.map fun i =>
      if sideAt data.2 i then
        pinVertexFactor ratio RL (PlanarHom.GraphDegreeMachines.degree data.1.1 i)
          (pinColourList data.1.2 i)
      else
        pinVertexFactor ratio RR (PlanarHom.GraphDegreeMachines.degree data.1.1 i)
          (pinColourList data.1.2 i)).prod

/-- The context of a vertex with shores: the endpoint list of the edges, the
pins and the shore pairs. -/
abbrev sideContextBits := pinContextBits.prod (BitEncoding.nat.prod BitEncoding.nat).list

theorem fp_sideVertexFormData (basis : Module.Basis (Fin dimension) ℚ K) (c : K) (ratio : Fin q → K)
    {τL τR : Type} [Fintype τL] [DecidableEq τL] [Fintype τR] [DecidableEq τR]
    (aL βL : τL → K) (aR βR : τR → K) :
    FP ((MixedCode.encoding.prod pinPairBits.list).prod pinPairBits.list)
      (numberFieldEncoding basis)
      (sideVertexForm c ratio (fun d => ∑ i, aL i * βL i ^ d) (fun d => ∑ i, aR i * βR i ^ d)) := by
  let D := MixedCode.encoding.prod pinPairBits.list
  let E := D.prod pinPairBits.list
  let S := sideContextBits.prod BitEncoding.nat
  have hsub : FP S (pinContextBits.prod BitEncoding.nat)
      (fun p : ((List ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)) × ℕ => (p.1.1, p.2)) :=
    ((fp_fst sideContextBits BitEncoding.nat).comp
      (fp_fst pinContextBits (BitEncoding.nat.prod BitEncoding.nat).list)).pair
      (fp_snd sideContextBits BitEncoding.nat)
  have hside : FP S BitEncoding.bool
      (fun p : ((List ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)) × ℕ => decide (sideAt p.1.2 p.2 = true)) :=
    ((((fp_fst sideContextBits BitEncoding.nat).comp
      (fp_snd pinContextBits (BitEncoding.nat.prod BitEncoding.nat).list)).pair
      (fp_snd sideContextBits BitEncoding.nat)).comp fp_sideAt).congr fun p => by simp
  have hL := hsub.comp ((fp_degreeAt.pair fp_coloursAt).comp (fp_pinVertexFactor basis ratio aL βL))
  have hR := hsub.comp ((fp_degreeAt.pair fp_coloursAt).comp (fp_pinVertexFactor basis ratio aR βR))
  have hstep := FP.ite hside hL hR
  have hctx : FP E sideContextBits (fun data => ((PlanarHom.GraphDegreeMachines.endpoints
      data.1.1.edges, data.1.2), data.2)) :=
    (((fp_fst D pinPairBits.list).comp ((fp_fst MixedCode.encoding pinPairBits.list).comp
      (MixedCode.fp_edges.comp PlanarHom.GraphDegreeMachines.fp_endpoints))).pair
      ((fp_fst D pinPairBits.list).comp (fp_snd MixedCode.encoding pinPairBits.list))).pair
      (fp_snd D pinPairBits.list)
  have hrange : FP E BitEncoding.nat.list (fun data => (List.range data.1.1.vertices).reverse) :=
    (fp_fst D pinPairBits.list).comp ((fp_fst MixedCode.encoding pinPairBits.list).comp
      (MixedCode.fp_vertices.comp PlanarHom.UnaryRangeMachines.fp_range))
  have hlist := (hctx.pair hrange).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext sideContextBits BitEncoding.nat
      (numberFieldEncoding basis) _ hstep)
  have hprod := hlist.comp (PlanarHom.MaterializedFieldListMachines.fp_product basis)
  have hpow : FP E (numberFieldEncoding basis) (fun data => c ^ data.1.1.edges.length) :=
    ((fp_fst D pinPairBits.list).comp ((fp_fst MixedCode.encoding pinPairBits.list).comp
      (MixedCode.fp_edges.comp (PlanarHom.ListUnaryLengthMachine.fp_length _)))).comp
      (PlanarHom.FixedPowerMachines.fp_power basis c)
  exact ((hpow.pair hprod).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication basis)).congr
    fun data => rfl

omit [Algebra ℚ K] in
/-- The vertex form with shores on the data read from a pinned input with
shores is the edge scalar to the number of edges times the product of the
vertex factors, each vertex taking the local factor of its shore. -/
theorem sideVertexForm_record {l r : ℕ} (c : K) (ratio : Fin (l + r) → K) (RL RR : ℕ → K)
    (si : PinnedShoreInput l r) :
    sideVertexForm c ratio RL RR
        ((si.input.graph.toPlanarHomMixedCode, si.input.pinPairs), shorePairs si.shore) =
      c ^ si.input.graph.edges.length *
        ∏ w : Fin si.input.graph.vertices, pinVertexFactor ratio
          (fun d => if si.shore w then RL d else RR d)
          ((si.input.graph.toGraph si.input.valid).degree w)
          (pinColourList si.input.pinPairs w.val) := by
  unfold sideVertexForm
  rw [prod_map_range_reverse, toPlanarHomMixedCode_edges_length]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only
  rw [sideAt_shorePairs si.shore w, publicDegree_eq_mixedDegree si.input.graph si.input.valid w]
  by_cases h : si.shore w <;> simp [h]

end Vertex

/-- **The vertex factors with shores in polynomial time.** On a pinned input
with shores, the edge scalar `c` to the number of edges times the product over
the vertices of the vertex factors, where a vertex on the left shore takes the
local factor `d ↦ ∑ aL i * βL i ^ d` and a vertex on the right shore the local
factor `d ↦ ∑ aR i * βR i ^ d`, is computed in polynomial time. -/
theorem fp_sideVertexForm {K : Type} [Field K] [Algebra ℚ K] {dimension l r : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (c : K) (ratio : Fin (l + r) → K) {τL τR : Type} [Fintype τL] [DecidableEq τL] [Fintype τR]
    [DecidableEq τR] (aL βL : τL → K) (aR βR : τR → K) :
    FP (shoreBits l r) (numberFieldEncoding basis) (fun si : PinnedShoreInput l r =>
      c ^ si.input.graph.edges.length *
        ∏ w : Fin si.input.graph.vertices, pinVertexFactor ratio
          (fun d => if si.shore w then ∑ i, aL i * βL i ^ d else ∑ i, aR i * βR i ^ d)
          ((si.input.graph.toGraph si.input.valid).degree w)
              (pinColourList si.input.pinPairs w.val)) := by
  refine ((((fp_shoreInput (l := l) (r := r)).comp fp_pinnedRecord).pair fp_shorePairs).comp
    (fp_sideVertexFormData basis c ratio aL βL aR βR)).congr fun si => ?_
  exact sideVertexForm_record c ratio _ _ si

end SymPlGH.Paper.Witnesses
