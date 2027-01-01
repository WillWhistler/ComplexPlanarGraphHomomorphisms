module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.ActualTwinReduction
public import PlanarHom.FisherExpansionMachines

/-!
# Costed identical-row quotient queries

The numerical row quotient retains every class, including a zero row,
and sums vertex weights within each class. Its partition function on
every planar multigraph equals the original one. The input graph is
submitted unchanged, so both quotient directions and fixed colour
reindexing use the same physical one-query compiler.
-/

@[expose] public section

noncomputable section
open Classical

namespace PlanarHom.ActualTwins

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact

variable {C D K : Type} [Fintype C] [Fintype D]
  [Field K] [Algebra ℚ K]
variable {dimension : ℕ}

/-- An exact homogeneous partition identity gives a costed one-query
reduction on the unchanged planar graph. Both values use the original
fixed-field basis. -/
def homogeneousIdentityStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Matrix C C K) (w : C → K)
    (N : Matrix D D K) (v : D → K)
    (he : ∀ (g : MixedCode) (hg : g.Valid 1 0),
      (g.toMultiGraph hg).partition M w =
        (g.toMultiGraph hg).partition N v) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid 1 0))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => M)
          (fun label : Fin 0 => label.elim0) w g.val)
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => N)
          (fun label : Fin 0 => label.elim0) v g.val) := by
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid 1 0) (PlanarValid 1 0)
    (totalEvaluation (fun _ : Fin 1 => M)
      (fun label : Fin 0 => label.elim0) w)
    (totalEvaluation (fun _ : Fin 1 => N)
      (fun label : Fin 0 => label.elim0) v)
    (fun g => [g]) (fun _ answers => answers.sum)
  · exact PlanarHom.FisherCodeMachines.fp_singleton encoding
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  · intro g hg query hquery
    have h : query = g := List.mem_singleton.mp hquery
    subst query
    exact hg
  · intro g hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid (fun _ : Fin 1 => M)
      (fun label : Fin 0 => label.elim0) w g hg.1,
      totalEvaluation_valid (fun _ : Fin 1 => N)
        (fun label : Fin 0 => label.elim0) v g hg.1]
    simpa only [evaluate_homogeneous] using (he g hg.1).symm

end PlanarHom.ActualTwins

namespace PlanarHom.ActualTwins

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact

variable {C D K : Type} [Fintype C] [Fintype D]
  [Field K] [Algebra ℚ K]
variable {dimension : ℕ}

/-- Fixed colour renumbering is an unchanged-graph exact query. -/
def reindexStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Matrix D D K) (w : D → K) (equiv : C ≃ D) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid 1 0))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation
          (fun _ : Fin 1 => fun i j => M (equiv i) (equiv j))
          (fun label : Fin 0 => label.elim0)
          (fun i => w (equiv i)) g.val)
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => M)
          (fun label : Fin 0 => label.elim0) w g.val) :=
  homogeneousIdentityStructuredFiniteQuery basis _ _ M w
    (fun g hg =>
      (g.toMultiGraph hg).partition_reindexColors M w equiv)

end PlanarHom.ActualTwins
