module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityFrameExistence

/-!
# Component decomposition of every nonzero product-type signature

This is a semantic extraction of Cai–Fu's generalized-equality
factors from the repository's actual product-type predicate. The
component fibers partition the physical ports, every factor is
nonzero, and each factor's support is contained in two antipodal
assignments. A factor with singleton support may further split into
unary primitive factors; compatibility and common refinement of three
such decompositions are separate theorems.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.GHStatement
open scoped Classical BigOperators

/-- Every nonzero product-type Boolean signature has a finite
component factorization into nonempty port fibers and nonzero
two-point-supported factors. It is derived directly from
`IsBinaryProductType` and uses the semantic parity frame, so it has
no complexity claim. -/
theorem caiFuProductType_extractComponentFactors
    {K : Type} [Field K]
    (sig : Statement.Signature K 2)
    (hproduct : IsBinaryProductType sig)
    (hnonzero : ∃ bits : Fin sig.arity → Fin 2,
      sig.table bits ≠ 0) :
    ∃ (scalar : K)
      (unary : Fin sig.arity → Fin 2 → K)
      (relations : List (BooleanPortParity sig.arity))
      (frame : CaiFuLocalParityFrame sig.arity relations),
      Function.Surjective frame.componentOf ∧
      (∀ bits : Fin sig.arity → Fin 2,
        sig.table bits = scalar *
          ∏ component : frame.Component,
            frame.factor unary component
              (fun port => bits port.val)) ∧
      (∀ component : frame.Component,
        ∃ localBits : frame.Ports component → Fin 2,
          frame.factor unary component localBits ≠ 0) ∧
      (∀ (component : frame.Component)
        (localBits : frame.Ports component → Fin 2),
        frame.factor unary component localBits ≠ 0 →
          localBits = (fun port => parityFlipColour
            (frame.potential port.val) 0) ∨
          localBits = (fun port => parityFlipColour
            (frame.potential port.val) 1)) := by
  obtain ⟨scalar, unary, relations, htable⟩ := hproduct
  obtain ⟨reference, hreference⟩ := hnonzero
  have href : ∀ relation ∈ relations,
      relation.Holds reference := by
    by_contra hnot
    have hzero : sig.table reference = 0 := by
      rw [htable reference]
      simp [hnot]
    exact hreference hzero
  let frame := caiFuParityFrameOfWitness
    relations reference href
  refine ⟨scalar, unary, relations, frame, ?_, ?_, ?_, ?_⟩
  · exact caiFuParityFrameOfWitness_component_surjective
      relations reference href
  · intro bits
    exact caiFuProductType_factorThroughFrame
      sig scalar unary relations htable frame bits
  · intro component
    exact caiFuProductType_componentsNonzero
      sig scalar unary relations htable frame
      ⟨reference, hreference⟩ component
  · intro component localBits hvalue
    exact frame.factor_twoPointSupport
      unary component localBits hvalue

end SymPlGH.Bridge
