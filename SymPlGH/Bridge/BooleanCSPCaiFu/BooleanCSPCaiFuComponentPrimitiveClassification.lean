module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitiveFactorCriterion

/-!
# Primitive classification of extracted parity-component factors

For every factor extracted from a parity-component frame, either one
of the two possible entries vanishes and the factor is a product of
unary pins, or both entries are nonzero and no nontrivial partition
of its ports can separate it as a tensor product. This is the local
primitive-factor dichotomy used before Cai–Fu Definition 2.22.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open scoped Classical BigOperators

/-- Reassemble an assignment from its two restrictions along a
port bipartition. -/
def caiFuSplitAssignment
    {Port A B : Type}
    (split : Port ≃ A ⊕ B)
    (first : A → Fin 2) (second : B → Fin 2) :
    Port → Fin 2 :=
  fun port => Sum.elim first second (split port)

/-- The split assignment agrees with the first assignment on the left part. -/
@[simp] theorem caiFuSplitAssignment_left
    {Port A B : Type}
    (split : Port ≃ A ⊕ B)
    (first : A → Fin 2) (second : B → Fin 2)
    (a : A) :
    caiFuSplitAssignment split first second
        (split.symm (Sum.inl a)) = first a := by
  simp [caiFuSplitAssignment]

/-- The split assignment agrees with the second assignment on the right part. -/
@[simp] theorem caiFuSplitAssignment_right
    {Port A B : Type}
    (split : Port ≃ A ⊕ B)
    (first : A → Fin 2) (second : B → Fin 2)
    (b : B) :
    caiFuSplitAssignment split first second
        (split.symm (Sum.inr b)) = second b := by
  simp [caiFuSplitAssignment]

/-- Every extracted factor either splits into unary pinning factors
or is nonzero at both antipodal patterns. -/
theorem CaiFuLocalParityFrame.factor_singletonOrTwoPoint
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (component : frame.Component) :
    (∃ pinned : frame.Ports component → Fin 2,
      ∀ bits : frame.Ports component → Fin 2,
        frame.factor unary component bits =
          frame.factor unary component pinned *
            ∏ port : frame.Ports component,
              if bits port = pinned port then (1 : K) else 0) ∨
    (frame.factor unary component
        (fun port => parityFlipColour
          (frame.potential port.val) 0) ≠ 0 ∧
      frame.factor unary component
        (fun port => parityFlipColour
          (frame.potential port.val) 1) ≠ 0) := by
  let alpha : frame.Ports component → Fin 2 :=
    fun port => parityFlipColour (frame.potential port.val) 0
  let beta : frame.Ports component → Fin 2 :=
    fun port => parityFlipColour (frame.potential port.val) 1
  by_cases halpha : frame.factor unary component alpha = 0
  · left
    refine ⟨beta, ?_⟩
    intro bits
    apply caiFuSingletonSupport_eq_unaryProduct
      (frame.factor unary component) beta
    intro current hcurrent
    rcases frame.factor_twoPointSupport
      unary component current hcurrent with hfirst | hsecond
    · rw [hfirst] at hcurrent
      exact False.elim (hcurrent halpha)
    · exact hsecond
  · by_cases hbeta : frame.factor unary component beta = 0
    · left
      refine ⟨alpha, ?_⟩
      intro bits
      apply caiFuSingletonSupport_eq_unaryProduct
        (frame.factor unary component) alpha
      intro current hcurrent
      rcases frame.factor_twoPointSupport
        unary component current hcurrent with hfirst | hsecond
      · exact hfirst
      · rw [hsecond] at hcurrent
        exact False.elim (hcurrent hbeta)
    · exact Or.inr ⟨halpha, hbeta⟩

end SymPlGH.Bridge
