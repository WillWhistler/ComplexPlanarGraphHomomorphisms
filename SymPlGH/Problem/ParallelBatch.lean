/-
The batch-machine proof adapts the construction in
`planar-homomorphisms-lean/PlanarHom/GraphInterpolationQueries.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8`
(Apache 2.0). See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import SymPlGH.Problem.ParallelWordProgram
public import PlanarHom.GraphInterpolationQueries

/-!
# Public planar GH parallel-query batches

A unary query count and one public plane graph produce the ordered
positive edge-thickening queries. The compiler writes the exact public
graph words, including loops, parallel edges and isolated vertices.
-/

@[expose] public section

namespace SymPlGH.GHStatement

noncomputable section

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- The bit encoding of `ℕ × PlaneGraphInput`. -/
def parallelBatchInputBits : PlanarHom.Complexity.BitEncoding (ℕ × PlaneGraphInput) :=
  BitEncoding.unaryNat.prod publicInputBits

/-- The batch of parallel queries of a graph: its `i`-fold parallel versions for `i = 1, …, n`. -/
def parallelQueries (pair : ℕ × PlaneGraphInput) :
    List PlaneGraphInput :=
  (List.range pair.1).map (fun i => pair.2.parallel (i + 1))

/-- The physical public graph writer also supplies a bitized FP
machine for one positive or zero copy count. -/
theorem fp_parallel :
    FP parallelBatchInputBits publicInputBits
      (fun pair : ℕ × PlaneGraphInput => pair.2.parallel pair.1) := by
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    PlaneGraphInput.parallel_word_polytime
    ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  simpa only [FP, BitEncoding.toFinEncoding, parallelBatchInputBits,
    publicInputBits, BitEncoding.ofLocal, Function.comp_def, id_eq]
    using h

/-- A standard TM2 writes all positive parallel-copy queries in
ascending order, charging the complete framed list of public words. -/
theorem fp_parallelQueries :
    FP parallelBatchInputBits publicInputBits.list parallelQueries := by
  let I := parallelBatchInputBits
  have hc := PlanarHom.Complexity.PairProjectionMachines.fp_fst
    I BitEncoding.nat
  have hi := PlanarHom.Complexity.PairProjectionMachines.fp_snd
    I BitEncoding.nat
  have hn := hc.comp
    (PlanarHom.Complexity.PairProjectionMachines.fp_fst
      BitEncoding.unaryNat publicInputBits)
  have hg := hc.comp
    (PlanarHom.Complexity.PairProjectionMachines.fp_snd
      BitEncoding.unaryNat publicInputBits)
  have hs := hi.comp PlanarHom.BinaryArithmetic.fp_successor
  have he := (hn.pair hs).comp
    (show FP (BitEncoding.unaryNat.prod BitEncoding.nat)
      BitEncoding.unaryNat (fun p => min p.1 p.2) from
        ⟨PlanarHom.BoundedUnaryMachines.computer⟩)
  have body := (he.pair hg).comp fp_parallel
  have hm := PlanarHom.ListContextMachines.fp_mapWithContext
    I BitEncoding.nat publicInputBits
    (fun p => p.1.2.parallel (min p.1.1 (p.2 + 1))) body
  have hrange :=
    (PlanarHom.UnaryRangeMachines.fp_range.comp
      (PlanarHom.ListReverseMachines.fp_reverse BitEncoding.nat)).congr
      (fun n => List.reverse_reverse (List.range n))
  have hr :=
    (PlanarHom.Complexity.PairProjectionMachines.fp_fst
      BitEncoding.unaryNat publicInputBits).comp hrange
  have h := ((fp_id I).pair hr).comp hm
  apply h.congr
  intro p
  apply List.map_congr_left
  intro i hi
  have hi' : i < p.1 := List.mem_range.mp hi
  change p.2.parallel (min p.1 (i + 1)) =
    p.2.parallel (i + 1)
  rw [min_eq_right (by omega)]

end

end SymPlGH.GHStatement
