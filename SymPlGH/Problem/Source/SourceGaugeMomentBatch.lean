module

public import SymPlGH.Problem.Source.SourceLabelAliasBatch
public import PlanarHom.VertexMomentUnarySource
public import PlanarHom.FisherExpansionMachines

/-!
# Costed endpoint gauge and vertex moment query

The source compiler replaces the appended binary label by an existing
binary label, attaches an existing unary at both ends of each replaced
edge, and attaches a fixed unary power at every vertex. Its actual mixed
code writer, planarity theorem and value equation yield a certified
one-query reduction over the fixed field.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.EndpointUnarySource

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {dimension b u : ℕ}

/-- A supplied endpoint gauge and fixed vertex moment use one planar
query. Loops receive both endpoint unaries and isolates receive the
vertex moment, as in the source mixed-code semantics. -/
def gaugeMomentStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (w : C → K) (old : Fin b) (gauge moment : Fin u)
    (power : ℕ) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid (b + 1) u))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid b u))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid (b + 1) u} =>
        totalEvaluation
          (appendOne M (unaryGauge (M old) (U gauge))) U
          (fun i => w i * (U moment i) ^ power) g.val)
      (fun g : {g : MixedCode // g.PlanarValid b u} =>
        totalEvaluation M U w g.val) := by
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid (b + 1) u) (PlanarValid b u)
    (totalEvaluation (appendOne M (unaryGauge (M old) (U gauge))) U
      (fun i => w i * (U moment i) ^ power))
    (totalEvaluation M U w)
    (fun g => [gaugeMomentTransform old gauge moment power g])
    (fun _ answers => answers.sum)
  · exact (fp_gaugeMomentTransform old gauge moment power).comp
      (PlanarHom.FisherCodeMachines.fp_singleton encoding)
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  · intro g hg query hquery
    have he : query = gaugeMomentTransform old gauge moment power g :=
      List.mem_singleton.mp hquery
    subst query
    exact gaugeMomentTransform_planar old gauge moment power g hg
  · intro g hg
    have hvalid := (gaugeMomentTransform_planar
      old gauge moment power g hg).1
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid M U w _ hvalid,
      totalEvaluation_valid
        (appendOne M (unaryGauge (M old) (U gauge))) U
        (fun i => w i * (U moment i) ^ power) g hg.1]
    exact evaluate_gaugeMomentTransform
      old gauge moment power g hg.1 M U w hvalid

end PlanarHom.EndpointUnarySource
