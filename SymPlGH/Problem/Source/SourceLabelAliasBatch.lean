module

public import SymPlGH.Problem.Source.SourceConnectedBatch
public import PlanarHom.MixedLabelAliasReductions
public import PlanarHom.FisherExpansionMachines

/-!
# Costed planar mixed-label alias reductions

Fixed binary and unary label aliases preserve every incidence and the
ordinary planar promise. Their source TM2 relabeling and exact field-sum
machines yield typed one-query finite reductions.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.FiniteLabelLookupMachines
open SymPlGH.Reduction.Exact

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {dimension a b u : ℕ}

/-- A fixed binary-label alias with a certified planar target query. -/
def binaryRelabelStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (ρ : Fin a → Fin b) (M : Fin b → Matrix C C K)
    (U : Fin u → C → K) (w : C → K) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid a u))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid b u))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid a u} =>
        totalEvaluation (M ∘ ρ) U w g.val)
      (fun g : {g : MixedCode // g.PlanarValid b u} =>
        totalEvaluation M U w g.val) := by
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid a u) (PlanarValid b u)
    (totalEvaluation (M ∘ ρ) U w) (totalEvaluation M U w)
    (fun g => [g.relabelBinary (finTable ρ)])
    (fun _ answers => answers.sum)
  · exact (fp_relabelBinary (finTable ρ)).comp
      (PlanarHom.FisherCodeMachines.fp_singleton encoding)
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  · intro g hg query hquery
    have he : query = g.relabelBinary (finTable ρ) :=
      List.mem_singleton.mp hquery
    subst query
    exact relabelBinary_planar _ hg (lookup_finTable_lt ρ)
  · intro g hg
    have hvalid : (g.relabelBinary (finTable ρ)).Valid b u :=
      relabelBinary_valid _ hg.1 (lookup_finTable_lt ρ)
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid M U w _ hvalid,
      totalEvaluation_valid (M ∘ ρ) U w g hg.1]
    exact evaluate_relabelBinary g hg.1 ρ M U w

variable {c : ℕ}

/-- A fixed unary-label alias with a certified planar target query. -/
def unaryRelabelStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (ρ : Fin a → Fin c) (M : Fin b → Matrix C C K)
    (U : Fin c → C → K) (w : C → K) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid b a))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid b c))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid b a} =>
        totalEvaluation M (U ∘ ρ) w g.val)
      (fun g : {g : MixedCode // g.PlanarValid b c} =>
        totalEvaluation M U w g.val) := by
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid b a) (PlanarValid b c)
    (totalEvaluation M (U ∘ ρ) w) (totalEvaluation M U w)
    (fun g => [g.relabelUnary (finTable ρ)])
    (fun _ answers => answers.sum)
  · exact (fp_relabelUnary (finTable ρ)).comp
      (PlanarHom.FisherCodeMachines.fp_singleton encoding)
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  · intro g hg query hquery
    have he : query = g.relabelUnary (finTable ρ) :=
      List.mem_singleton.mp hquery
    subst query
    exact relabelUnary_planar _ hg (lookup_finTable_lt ρ)
  · intro g hg
    have hvalid : (g.relabelUnary (finTable ρ)).Valid b c :=
      relabelUnary_valid _ hg.1 (lookup_finTable_lt ρ)
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid M U w _ hvalid,
      totalEvaluation_valid M (U ∘ ρ) w g hg.1]
    exact evaluate_relabelUnary g hg.1 ρ M U w

end PlanarHom.Complexity.MixedCode

namespace PlanarHom.GraphComponentCode

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {dimension a b u : ℕ}

end PlanarHom.GraphComponentCode
