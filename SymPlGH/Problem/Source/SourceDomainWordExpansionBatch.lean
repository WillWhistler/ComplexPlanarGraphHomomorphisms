module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.MixedLabelExpansionReductions
public import PlanarHom.PrescribedDomainWordExpansion

/-!
# Costed binary word expansion with prescribed domains

A binary table given as a fixed product of named binary tables uses
parallel edges at the same endpoints. Every factor must admit the
prescribed endpoint tags of the replaced occurrence.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLabelWordLookupMachines
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact

/-- The product of a fixed word of typed binary labels. -/
def domainBinaryWordExpansionStructuredFiniteQuery
    {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension a b u dt : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (ρ : Fin a → List (Fin b)) (M : Fin b → Matrix C C K)
    (U : Fin u → C → K) (w : C → K) (D : Fin dt → Set C)
    (BS : Fin a → Fin dt → Fin dt → Prop) (BT : Fin b → Fin dt → Fin dt → Prop)
    (T : Fin u → Fin dt → Prop)
    (hB : ∀ label x y, BS label x y → ∀ j ∈ ρ label, BT j x y) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph BS T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph BT T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph BS T g} =>
        totalEvaluation (wordMatrices ρ M) (extendedUnaries U D) w g.val)
      (fun g : {g : MixedCode // EncodedGraph BT T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := by
  let words := finTable ρ
  apply sourceCertifiedBatchFiniteQuery encoding encoding
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (EncodedGraph BS T) (EncodedGraph BT T)
    (totalEvaluation (wordMatrices ρ M) (extendedUnaries U D) w)
    (totalEvaluation M (extendedUnaries U D) w)
    (fun g => [g.expandBinaryWords words]) (fun _ answers => answers.sum)
  · exact ((fp_expandBinaryWords words).pair (fp_const encoding encoding.list [])).comp
      (ListMutationMachines.fp_cons encoding)
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (MaterializedFieldListMachines.fp_sum basis)
  · intro g hg query hq
    obtain rfl := List.mem_singleton.mp hq
    exact hg.expandBinaryWords ρ hB
  · intro g hg
    have hs := (hg.planarValid BS T).1
    have ht := expandBinaryWords_valid words hs (lookup_finTable_lt ρ)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid M (extendedUnaries U D) w _ ht,
      totalEvaluation_valid (wordMatrices ρ M) (extendedUnaries U D) w _ hs]
    exact evaluate_expandBinaryWords g hs ρ M (extendedUnaries U D) w

end PlanarHom.Complexity.MixedCode
