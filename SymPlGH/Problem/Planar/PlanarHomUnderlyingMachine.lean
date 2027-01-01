module

public import SymPlGH.Problem.Planar.PlanarHomMixedInverse
public import PlanarHom.MixedRelabelMachines

/-!
# Physical one-label mixed-to-graph projection

The source mixed word contains a unary vertex row, edge triples and a
unary-occurrence list. The checked source list machine projects each edge
triple to its endpoint pair and assembles PlanarHom's ordinary graph code.
This is an actual standard polynomial-time TM2 computation on the binary
source words.
-/

@[expose] public section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity

/-- Erasing edge labels and unary occurrences is polynomial-time under
the source's binary graph encodings. -/
theorem fp_underlying :
    FP encoding GraphCode.encoding underlying := by
  let n := BitEncoding.nat
  let edge := n.prod (n.prod n)
  let endpoints := n.prod n
  have hfirst : FP edge n Prod.fst :=
    PlanarHom.Complexity.PairProjectionMachines.fp_fst n (n.prod n)
  have hsecond : FP edge n
      (fun e : ℕ × (ℕ × ℕ) => e.2.1) :=
    (PlanarHom.Complexity.PairProjectionMachines.fp_snd n (n.prod n)).comp
      (PlanarHom.Complexity.PairProjectionMachines.fp_fst n n)
  have hitem : FP edge endpoints
      (fun e : ℕ × (ℕ × ℕ) => (e.1, e.2.1)) :=
    hfirst.pair hsecond
  have hedges : FP encoding endpoints.list
      (fun g : MixedCode => g.edges.map fun e => (e.1, e.2.1)) :=
    fp_edges.comp
      (PlanarHom.ListMapMachines.fp_map edge endpoints _ hitem)
  have htuple := fp_vertices.pair hedges
  exact htuple.transportOutput (by
    intro g
    rfl)

end PlanarHom.Complexity.MixedCode
