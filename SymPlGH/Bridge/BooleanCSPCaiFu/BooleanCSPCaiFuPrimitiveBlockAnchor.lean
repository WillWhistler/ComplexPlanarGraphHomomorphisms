module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCommonWholeBlockGeometry

/-!
# Two-point anchors from extracted primitive quotient factors

A non-singleton primitive block of a nonzero product-type signature
must be an active parity component. Its quotient factor is nonzero
at both antipodal patterns and supported nowhere else, so it is the
anchor required by Cai–Fu's three-factor common refinement.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open scoped Classical BigOperators

/-- Every non-singleton extracted primitive quotient factor is a
genuine two-point support anchor. -/
theorem CaiFuLocalParityFrame.primitiveBlockFactor_anchor_of_nontrivial
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf)
    (portFactor : Fin n → Fin 2 → K)
    (block : frame.PrimitiveBlock unary)
    (hports : ∃ (first second : caiFuPartitionPorts
        (frame.primitivePortSetoid unary) block),
      first ≠ second) :
    CaiFuAntipodalTwoPointAnchor
      (frame.primitiveBlockFactor unary hsurjective
        portFactor block) := by
  classical
  let equiv := frame.primitiveIndexEquiv unary hsurjective
  have hblock := equiv.apply_symm_apply block
  cases hindex : equiv.symm block with
  | inl component =>
      have hsame :
          frame.primitiveIndexEquiv unary hsurjective
              (.inl component) = block := by
        simpa only [equiv, hindex] using hblock
      cases hsame
      let alpha : caiFuPartitionPorts
          (frame.primitivePortSetoid unary)
          (frame.primitiveIndexEquiv unary hsurjective
            (.inl component)) → Fin 2 :=
        fun port => parityFlipColour
          (frame.potential port.val) 0
      let beta : caiFuPartitionPorts
          (frame.primitivePortSetoid unary)
          (frame.primitiveIndexEquiv unary hsurjective
            (.inl component)) → Fin 2 :=
        fun port => parityFlipColour
          (frame.potential port.val) 1
      have hdistinct : alpha ≠ beta := by
        obtain ⟨port, _, _⟩ := hports
        intro hsame
        have hvalue := congrFun hsame port
        have hpoint :
            parityFlipColour (frame.potential port.val) 0 ≠
              parityFlipColour (frame.potential port.val) 1 := by
          cases frame.potential port.val <;> decide
        exact hpoint hvalue
      have hnonzero := frame.primitiveBlockFactor_active_nonzero
        unary hsurjective portFactor component
      have hantipodal : ∀ port, alpha port ≠ beta port := by
        intro port
        change parityFlipColour
          (frame.potential port.val) 0 ≠
            parityFlipColour (frame.potential port.val) 1
        cases frame.potential port.val <;> decide
      exact ⟨alpha, beta, hantipodal, hdistinct,
        hnonzero.1, hnonzero.2,
        fun bits hvalue =>
          frame.primitiveBlockFactor_twoPointSupport
            unary hsurjective portFactor _ bits hvalue⟩
  | inr source =>
      have hsame :
          frame.primitiveIndexEquiv unary hsurjective
              (.inr source) = block := by
        simpa only [equiv, hindex] using hblock
      cases hsame
      obtain ⟨first, second, hdistinct⟩ := hports
      have hfirst := frame.port_eq_of_inactivePrimitiveBlockPort
        unary hsurjective source first
      have hsecond := frame.port_eq_of_inactivePrimitiveBlockPort
        unary hsurjective source second
      exact False.elim (hdistinct
        (Subtype.ext (hfirst.trans hsecond.symm)))

end SymPlGH.Bridge
