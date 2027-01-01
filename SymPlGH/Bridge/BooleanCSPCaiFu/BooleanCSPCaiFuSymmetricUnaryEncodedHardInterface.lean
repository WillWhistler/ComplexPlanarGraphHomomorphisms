module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricUnaryClassSeed
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceAdaptiveHardness

/-!
# Exact source interface for Cai–Fu's symmetric unary hard case

Cai–Fu Theorem 3.11(A) obtains a symmetric non-product table `f'`
and a unary `[1,b]` with `b ≠ 0` and `b^4 ≠ 1`, then invokes the
earlier symmetric planar #CSP dichotomy (their Theorem 2.32).
This file checks the symmetry and direct Hadamard-parity exclusions
for that two-symbol language and states the precise encoded adaptive
hardness input needed to use the published theorem. The latter is an
explicit premise: the paper's complexity theorem and its compilation
to complete incidence/rotation words are not proved here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core.CaiFu
open scoped Classical BigOperators
/-- Ordered-port symmetry of every symbol in one fixed Boolean
language, including nullary and unary symbols. -/
def FixedLanguageCaiFuSymmetric
    {K : Type} (language : WeightedLanguage K 2) : Prop :=
  ∀ label (permutation : Equiv.Perm (Fin (language.arity label)))
    (assignment : Fin (language.arity label) → Fin 2),
    language.signature label (assignment ∘ permutation) =
      language.signature label assignment


/-- Theorem 3.11(A)'s three normalized unary probes have different
projective weights under the same fourth-power condition. -/
theorem caiFuThreePoweredUnaryWeights_distinct
    {K : Type} [Field K] (b : K)
    (hb : b ≠ 0) (hfour : b ^ 4 ≠ 1) :
    b ≠ b ^ 2 ∧ b ≠ b ^ 3 ∧ b ^ 2 ≠ b ^ 3 := by
  have hone : b ≠ 1 := by
    intro h
    exact hfour (by simp [h])
  have hsquare : b ^ 2 ≠ 1 := by
    intro h
    apply hfour
    calc
      b ^ 4 = (b ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h]; ring
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero _ hb
  constructor
  · intro h
    have hm : b * (1 - b) = 0 := by
      calc
        b * (1 - b) = b - b ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hm with hzero | hzero
    · exact hb hzero
    · exact hone (sub_eq_zero.mp hzero).symm
  constructor
  · intro h
    have hm : b * (1 - b ^ 2) = 0 := by
      calc
        b * (1 - b ^ 2) = b - b ^ 3 := by ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hm with hzero | hzero
    · exact hb hzero
    · exact hsquare (sub_eq_zero.mp hzero).symm
  · intro h
    have hm : b ^ 2 * (1 - b) = 0 := by
      calc
        b ^ 2 * (1 - b) = b ^ 2 - b ^ 3 := by ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hm with hzero | hzero
    · exact hb2 hzero
    · exact hone (sub_eq_zero.mp hzero).symm

/-- The exact arity-three symmetric seed used by the checked
Theorem 3.11(A) terminal. A proof of the general-arity symmetric
dichotomy is not needed to instantiate this interface. -/
def CaiFuSymmetricTernaryUnaryHardnessAtEncodedSource
    (P : Presentation 2) : Prop :=
  ∀ (table : (Fin 3 → Fin 2) → P.K) (b : P.K),
    (∀ (permutation : Equiv.Perm (Fin 3))
      (assignment : Fin 3 → Fin 2),
      table (assignment ∘ permutation) = table assignment) →
    ¬ FixedLanguageProductType P (caiFuOneTableLanguage table) →
    b ≠ 0 → b ^ 4 ≠ 1 →
    FixedLanguageRawPlanarIncidenceCSPTuringHard P
      (caiFuTableUnaryLanguage P table b)

end SymPlGH.Bridge
