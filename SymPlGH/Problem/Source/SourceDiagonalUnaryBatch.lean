module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.UnaryLoopRealization
public import PlanarHom.FisherExpansionMachines

/-!
# Costed diagonal unary realization

An appended unary equal to the diagonal of an existing binary matrix is
realized by a loop at each of its occurrences. The transformation is
planar, including on isolated vertices and repeated unary occurrences.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {b u dimension : ℕ}

/-- A diagonal unary from an existing binary label uses one actual
planar query and a physical fixed-field answer reader. -/
def diagonalUnaryAppendStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (w : C → K) (selected : Fin b) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid b (u + 1)))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid b u))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid b (u + 1)} =>
        totalEvaluation M
          (appendOne U (fun i => M selected i i)) w g.val)
      (fun g : {g : MixedCode // g.PlanarValid b u} =>
        totalEvaluation M U w g.val) := by
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid b (u + 1)) (PlanarValid b u)
    (totalEvaluation M (appendOne U (fun i => M selected i i)) w)
    (totalEvaluation M U w)
    (fun g => [realizeUnaryLoops u selected.val g])
    (fun _ answers => answers.sum)
  · exact (fp_realizeUnaryLoops u selected.val).comp
      (PlanarHom.FisherCodeMachines.fp_singleton encoding)
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  · intro g hg query hquery
    have he : query = realizeUnaryLoops u selected.val g :=
      List.mem_singleton.mp hquery
    subst query
    exact realizeUnaryLoops_planar selected g hg
  · intro g hg
    have hvalid := realizeUnaryLoops_valid selected g hg.1
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid M U w _ hvalid,
      totalEvaluation_valid M
        (appendOne U (fun i => M selected i i)) w g hg.1]
    exact evaluate_realizeUnaryLoops selected g hg.1 M U w

end PlanarHom.Complexity.MixedCode
