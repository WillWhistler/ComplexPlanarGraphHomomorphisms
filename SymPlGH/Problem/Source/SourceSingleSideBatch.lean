module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.SingleSideSourceReduction

/-!
# Costed access to an ordinary source from a typed one-side context

The source encodes domain tags as reserved unary occurrences. With the
right colour side empty, any right-side request has zero value; otherwise
erasing the tags gives one planar query to the original weighted language.
The preparation, recovery, and validity proofs use the source's actual
TM2 programs.
-/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.SingleSideSourceReduction
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.TypedBipartiteContext
open SymPlGH.Reduction.Exact
variable {q b dimension : ℕ}
variable {K : Type} [Field K] [Algebra ℚ K]

/-- The typed one-side domain language reduces to the ordinary planar
source through a certified one-query batch, including isolates and loops. -/
def structuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K)
    (U : Fin 0 → Fin q → K) (w : Fin q → K)
    (B : Fin b → Fin 2 → Fin 2 → Prop)
    (T : Fin 0 → Fin 2 → Prop) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid b 0))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U (domains q 0)) w g.val)
      (fun g : {g : MixedCode // PlanarValid b 0 g} =>
        totalEvaluation M U w g.val) := by
  apply sourceCertifiedPipelineFiniteQuery
    encoding encoding BitEncoding.bool
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (EncodedGraph B T) (PlanarValid b 0)
    (totalEvaluation M (extendedUnaries U (domains q 0)) w)
    (totalEvaluation M U w)
    prepare recover fp_prepare (fp_recover basis)
  · intro code hc query hq
    obtain ⟨g,hg,δ,ht,hp,he⟩ := hc
    rw [encoding.decode_encode] at he
    obtain rfl := Option.some.inj he
    have hquery : query = g := by
      have := List.mem_singleton.mp hq
      simpa only [prepare, erase_eq g hg] using this
    subst query
    exact ⟨hg,hp⟩
  · intro code hc
    have hvalid := hc.planarValid.1
    obtain ⟨g,hg,δ,ht,hp,he⟩ := hc
    rw [encoding.decode_encode] at he
    obtain rfl := Option.some.inj he
    simp only [prepare,recover,erase_eq g hg,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
    rw [totalEvaluation_valid M U w g hg]
    rw [totalEvaluation_valid M (extendedUnaries U (domains q 0)) w _ hvalid]
    rw [evaluate_withDomains g hg]
    exact (evaluateRestricted_eq g hg δ M U w).symm
end PlanarHom.SingleSideSourceReduction
