module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuProductTypeComponentDecomposition

/-!
# Cai–Fu primitive-factor criteria for antipodal support

The component extraction produces factors supported on two antipodal
assignments, but one of the values may vanish. A singleton-support
factor splits into unary pins. When both antipodal values are
nonzero, the factor cannot split across a nonempty bipartition of its
ports: the corresponding two-by-two minor is nonzero. These are the
two cases in Cai–Fu's discussion before Definition 2.22.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A table supported at one assignment is a scalar product of
one-variable pinning factors. This includes zero tables and an empty
port set. -/
theorem caiFuSingletonSupport_eq_unaryProduct
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K)
    (alpha : Port → Fin 2)
    (hsupport : ∀ bits, table bits ≠ 0 → bits = alpha)
    (bits : Port → Fin 2) :
    table bits = table alpha *
      ∏ port : Port,
        if bits port = alpha port then (1 : K) else 0 := by
  classical
  by_cases hsame : bits = alpha
  · subst bits
    simp
  · have hzero : table bits = 0 := by
      by_contra hnonzero
      exact hsame (hsupport bits hnonzero)
    have hdiff : ∃ port : Port, bits port ≠ alpha port := by
      by_contra hnone
      push Not at hnone
      apply hsame
      funext port
      exact hnone port
    obtain ⟨port, hport⟩ := hdiff
    have hproduct :
        (∏ current : Port,
          if bits current = alpha current then (1 : K) else 0) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ port)
        (ite_eq_right hport)
    simp [hzero, hproduct]

end SymPlGH.Bridge
