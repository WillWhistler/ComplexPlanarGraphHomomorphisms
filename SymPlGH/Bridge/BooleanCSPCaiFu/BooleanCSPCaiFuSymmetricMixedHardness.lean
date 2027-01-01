module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricUnaryMixedEmbedding
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceAdaptiveHardness
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues

/-!
# Conditional adaptive hardness at the Cai–Fu symmetric terminal

Theorem 3.11(A) invokes the published symmetric planar #CSP hardness
theorem after producing a non-product symmetric signature and a named
unary outside the fourth roots. This file composes that precise
encoded-source premise with the physical mixed reduction and the
original fixed-palette compiler. The symmetric source-hardness premise
is explicit; it is not inferred from the tractable-class exclusions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- Permuting physical ports preserves the number of Boolean one
entries, including at arbitrary arity. -/
theorem caiFuBinaryOneCount_comp_perm
    {n : ℕ} (assignment : Fin n → Fin 2)
    (permutation : Equiv.Perm (Fin n)) :
    SymPlGH.GHStatement.binaryOneCount (assignment ∘ permutation) =
      SymPlGH.GHStatement.binaryOneCount assignment := by
  classical
  unfold SymPlGH.GHStatement.binaryOneCount
  refine Finset.card_bij (fun port _ => permutation port) ?_ ?_ ?_
  · intro port hport
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply] using hport
  · intro first _ second _ heq
    exact permutation.injective heq
  · intro target htarget
    refine ⟨permutation.symm target, ?_, ?_⟩
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, permutation.apply_symm_apply] using htarget
    · exact permutation.apply_symm_apply target

/-- Hamming-weight symmetry supplies the physical permutation form
used by the encoded symmetric hard-seed interface. -/
theorem caiFuSymmetricTable_perm
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsymmetric : SymPlGH.GHStatement.IsBinarySymmetric
      ({ arity := 3, table := table } :
        SymPlGH.Statement.Signature P.K 2)) :
    ∀ (permutation : Equiv.Perm (Fin 3))
      (assignment : Fin 3 → Fin 2),
      table (assignment ∘ permutation) = table assignment := by
  intro permutation assignment
  exact hsymmetric (assignment ∘ permutation) assignment
    (caiFuBinaryOneCount_comp_perm assignment permutation)

end SymPlGH.Bridge
