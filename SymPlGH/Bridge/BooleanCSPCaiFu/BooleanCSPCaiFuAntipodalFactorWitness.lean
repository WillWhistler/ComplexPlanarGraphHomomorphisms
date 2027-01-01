module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuWholeBlockSupport

/-!
# Exact generalized-equality factorization of an antipodal table

Any finite Boolean table supported on a pointwise antipodal pair is
one unary factor at an anchor times equality/disequality checks from
that anchor to every other port. This makes the local product-type
content of Cai–Fu Theorem 3.5's diagonal and antidiagonal cases
explicit, including zero values at either antipode.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- If every port agrees with the anchor about matching the first
antipodal pattern, the whole assignment is one of the two patterns. -/
theorem caiFuAnchorParity_characterizesAntipodes
    {Port : Type}
    (alpha beta bits : Port → Fin 2)
    (anchor : Port)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hparity : ∀ port,
      (bits port = alpha port) ↔
        (bits anchor = alpha anchor)) :
    bits = alpha ∨ bits = beta := by
  by_cases hanchor : bits anchor = alpha anchor
  · left
    funext port
    exact (hparity port).mpr hanchor
  · right
    funext port
    have hne : bits port ≠ alpha port := by
      intro hmatch
      exact hanchor ((hparity port).mp hmatch)
    exact caiFuFin2_eq_of_ne_ne
      (bits port) (alpha port) (beta port)
      hne (hantipodal port).symm

/-- One unary factor at the anchor, followed by one Boolean parity
check per port, reproduces any table supported on two pointwise
antipodal assignments. This is an exact factorization even when one
or both supported values vanish. -/
theorem caiFuAntipodalTable_eq_anchorParityProduct
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (anchor : Port)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (bits : Port → Fin 2) :
    table bits =
      (if bits anchor = alpha anchor then
        table alpha else table beta) *
      ∏ port : Port,
        if (bits port = alpha port) ↔
            (bits anchor = alpha anchor) then
          (1 : K) else 0 := by
  classical
  by_cases hfirst : bits = alpha
  · subst bits
    simp
  by_cases hsecond : bits = beta
  · subst bits
    have hproduct :
        (∏ port : Port,
          if (beta port = alpha port) ↔
              (beta anchor = alpha anchor) then
            (1 : K) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro port _
      simp [(hantipodal port).symm,
        (hantipodal anchor).symm]
    rw [ite_eq_right (hantipodal anchor).symm,
      hproduct, mul_one]
  have hzero : table bits = 0 := by
    by_contra hnonzero
    rcases hsupport bits hnonzero with hα | hβ
    · exact hfirst hα
    · exact hsecond hβ
  have hnotParity : ¬ ∀ port,
      (bits port = alpha port) ↔
        (bits anchor = alpha anchor) := by
    intro hparity
    rcases caiFuAnchorParity_characterizesAntipodes
      alpha beta bits anchor hantipodal hparity with
      hα | hβ
    · exact hfirst hα
    · exact hsecond hβ
  push Not at hnotParity
  obtain ⟨port, hbad⟩ := hnotParity
  have hproduct :
      (∏ current : Port,
        if (bits current = alpha current) ↔
            (bits anchor = alpha anchor) then
          (1 : K) else 0) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ port)
    have hnot : ¬ ((bits port = alpha port) ↔
        (bits anchor = alpha anchor)) := by
      rcases hbad with ⟨hmatch, hanchor⟩ |
        ⟨hmatch, hanchor⟩
      · intro hiff
        exact hanchor (hiff.mp hmatch)
      · intro hiff
        exact hmatch (hiff.mpr hanchor)
    simp [hnot]
  simp [hzero, hproduct]

/-- In either binary support case, the full recovered block has a
concrete generalized-equality representation with one anchor unary
and parity checks connecting all its ports. -/
theorem caiFuRecoveredWholeSignature_generalizedEqualityWitness
    {K Port : Type} [Field K] [Fintype Port]
    (a b : K)
    (first second : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (anchor : Port)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hfirstSupport : ∀ bits, first bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hsecondSupport : ∀ bits, second bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hbinary :
      (caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          0 1 = 0 ∧
       caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          1 0 = 0) ∨
      (caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          0 0 = 0 ∧
       caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          1 1 = 0)) :
    ∃ firstPattern secondPattern : Option Port → Fin 2,
      (∀ port, firstPattern port ≠ secondPattern port) ∧
      ∀ assignment : Option Port → Fin 2,
        caiFuRecoveredWholeSignature
          a b first second assignment =
        (if assignment none = firstPattern none then
          caiFuRecoveredWholeSignature
            a b first second firstPattern
         else caiFuRecoveredWholeSignature
            a b first second secondPattern) *
        ∏ port : Option Port,
          if (assignment port = firstPattern port) ↔
              (assignment none = firstPattern none) then
            (1 : K) else 0 := by
  classical
  obtain ⟨firstPattern, secondPattern,
    hantipodalFull, hsupportFull⟩ :=
    match hbinary with
    | Or.inl hdiagonal =>
        caiFuRecoveredWholeSignature_diagonalAntipodalSupport
          a b first second alpha beta anchor
          hantipodal hfirstSupport hsecondSupport
          hdiagonal
    | Or.inr hantidiagonal =>
        caiFuRecoveredWholeSignature_antidiagonalAntipodalSupport
          a b first second alpha beta anchor
          hantipodal hfirstSupport hsecondSupport
          hantidiagonal
  refine ⟨firstPattern, secondPattern,
    hantipodalFull, ?_⟩
  intro assignment
  exact caiFuAntipodalTable_eq_anchorParityProduct
    (caiFuRecoveredWholeSignature a b first second)
    firstPattern secondPattern none
    hantipodalFull hsupportFull assignment

end SymPlGH.Bridge
