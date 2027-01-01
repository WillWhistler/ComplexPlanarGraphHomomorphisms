module

public import SymPlGH.Problem.Ising.IsingTwoLabelAlgorithm
public import PlanarHom.ArithmeticCircuitPrimitives
public import PlanarHom.ListIndexMachines
public import PlanarHom.OccurrencePfaffianListPrimitives

/-!
# Costed edge-mask compiler for two-label Ising

The input is a graph code and one Boolean per ordered edge occurrence.
The total machine treats a missing mask bit as false. Under the equal-
length promise, its output is exactly the two-label code of the public
plane graph.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PairProjectionMachines
open PlanarHom.ArithmeticCircuitPrimitives

abbrev graphMaskCode :=
  GraphCode.encoding.prod BitEncoding.bool.list

private abbrev edgeCode :=
  BitEncoding.nat.prod BitEncoding.nat

private abbrev labelledEdgeCode :=
  BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)

private abbrev maskRowCode :=
  BitEncoding.bool.list.prod (edgeCode.prod BitEncoding.nat)

/-- Label each edge occurrence by its mask bit. -/
def twoLabelFromMaskCode
    (input : GraphCode × List Bool) : MixedCode where
  vertices := input.1.vertices
  edges := input.1.edges.zipIdx.map (fun item =>
    (item.1.1, (item.1.2,
      if input.2[item.2]?.getD false then 1 else 0)))
  unaries := []

private theorem fp_maskRow :
    FP maskRowCode labelledEdgeCode
      (fun p =>
        (p.2.1.1, (p.2.1.2,
          if p.1[p.2.2]?.getD false then 1 else 0))) := by
  have hm : FP maskRowCode BitEncoding.bool.list Prod.fst :=
    fp_fst BitEncoding.bool.list (edgeCode.prod BitEncoding.nat)
  have he : FP maskRowCode (edgeCode.prod BitEncoding.nat) Prod.snd :=
    fp_snd BitEncoding.bool.list (edgeCode.prod BitEncoding.nat)
  have hends : FP maskRowCode edgeCode (fun p => p.2.1) :=
    he.comp (fp_fst edgeCode BitEncoding.nat)
  have hi : FP maskRowCode BitEncoding.nat (fun p => p.2.2) :=
    he.comp (fp_snd edgeCode BitEncoding.nat)
  have hb : FP maskRowCode BitEncoding.bool
      (fun p => p.1[p.2.2]?.getD false) :=
    (hm.pair hi).comp (PlanarHom.PfaffianList.fp_at BitEncoding.bool false)
  have hlabel : FP maskRowCode BitEncoding.nat
      (fun p => if p.1[p.2.2]?.getD false then 1 else 0) :=
    hb.comp (fp_bool_unary BitEncoding.nat (fun flag => if flag then 1 else 0))
  have hsrc := hends.comp (fp_fst BitEncoding.nat BitEncoding.nat)
  have hdst := hends.comp (fp_snd BitEncoding.nat BitEncoding.nat)
  exact hsrc.pair (hdst.pair hlabel)

/-- The graph and mask are compiled to a two-label mixed code by an
actual standard-TM2 polynomial-time machine. -/
theorem fp_twoLabelFromMaskCode :
    FP graphMaskCode MixedCode.encoding twoLabelFromMaskCode := by
  have hg : FP graphMaskCode GraphCode.encoding Prod.fst :=
    fp_fst GraphCode.encoding BitEncoding.bool.list
  have hm : FP graphMaskCode BitEncoding.bool.list Prod.snd :=
    fp_snd GraphCode.encoding BitEncoding.bool.list
  have hv : FP graphMaskCode BitEncoding.unaryNat
      (fun p => p.1.vertices) :=
    hg.comp GraphCode.fp_vertices
  have he : FP graphMaskCode edgeCode.list
      (fun p => p.1.edges) :=
    hg.comp GraphCode.fp_edges
  have hi : FP graphMaskCode (edgeCode.prod BitEncoding.nat).list
      (fun p => p.1.edges.zipIdx) :=
    he.comp (PlanarHom.ListIndexMachines.fp_zipIdx edgeCode)
  have hrows : FP graphMaskCode labelledEdgeCode.list
      (fun p => p.1.edges.zipIdx.map (fun item =>
        (item.1.1, (item.1.2,
          if p.2[item.2]?.getD false then 1 else 0)))) :=
    (hm.pair hi).comp
      (PlanarHom.ListContextMachines.fp_mapWithContext
        BitEncoding.bool.list (edgeCode.prod BitEncoding.nat)
        labelledEdgeCode _ fp_maskRow)
  exact (hv.pair (hrows.pair
    (fp_const graphMaskCode MixedCode.unaryEncoding []))).transportOutput
    (fun _ => rfl)

end SymPlGH.GHStatement
