module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGeneralHighArityShrink

/-!
# Commuting normalized unary contractions

The arity-lowering step of Cai–Fu Theorem 3.5 contracts a second
physical port after forming the first two normalized unary
contractions. Linearity gives an exact square: both paths produce the
same table on the retained ports. This identifies the two shrunken
primitive signatures as contractions of one shrunken original.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- Unary contraction at a retained physical port commutes with the
normalized first-port contraction, including every scalar. -/
theorem caiFuDeletePortUnary_normalizedContraction
    {K Port : Type} [Field K]
    (original : Fin 2 → (Port → Fin 2) → K)
    (firstWeight secondWeight : K)
    (removed : Port)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    caiFuDeletePortUnary
        (fun bits => original 0 bits +
          firstWeight * original 1 bits)
        removed secondWeight remaining =
      caiFuDeletePortUnary (original 0)
          removed secondWeight remaining +
        firstWeight *
          caiFuDeletePortUnary (original 1)
            removed secondWeight remaining := by
  simp only [caiFuDeletePortUnary, Fin.sum_univ_two]
  ring

/-- Two normalized contractions of one antipodal primitive block
share its projected support pair, even when one of the weights is
zero. -/
theorem caiFuDeletePortUnary_pairEnvelope
    {K Port : Type} [Field K]
    (table : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (removed : Port)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (firstWeight secondWeight : K) :
    ∃ projectedAlpha projectedBeta :
        {port : Port // port ≠ removed} → Fin 2,
      (∀ port, projectedAlpha port ≠
        projectedBeta port) ∧
      (∀ bits,
        caiFuDeletePortUnary table removed firstWeight
          bits ≠ 0 →
        bits = projectedAlpha ∨ bits = projectedBeta) ∧
      (∀ bits,
        caiFuDeletePortUnary table removed secondWeight
          bits ≠ 0 →
        bits = projectedAlpha ∨ bits = projectedBeta) := by
  refine ⟨caiFuWithoutPort removed alpha,
    caiFuWithoutPort removed beta,
    caiFuWithoutPort_antipodal alpha beta removed
      hantipodal, ?_, ?_⟩
  · intro bits hvalue
    exact caiFuDeletePortUnary_support
      table alpha beta removed hsupport
      firstWeight bits hvalue
  · intro bits hvalue
    exact caiFuDeletePortUnary_support
      table alpha beta removed hsupport
      secondWeight bits hvalue

end SymPlGH.Bridge
