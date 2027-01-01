module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedBooleanCosetPrinter

/-!
# Affine Boolean back substitution

The back-substitution map of a triangular parity basis is affine in
its free-column bits. Its three-point identity is the algebraic
ingredient for the printed offset/generator coset.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Algorithm.Pfaffian

/-- XOR three equal-width Boolean vectors, left-associated. -/
def boolVectorXor3 (first second third : List Bool) : List Bool :=
  boolRowXor (boolRowXor first second) third

private theorem boolDot_xor_values
    (coeff first second : List Bool)
    (hlength : first.length = second.length) :
    boolDot coeff (boolRowXor first second) =
      (boolDot coeff first ^^ boolDot coeff second) := by
  induction coeff generalizing first second with
  | nil => simp [boolDot]
  | cons bit rest ih =>
      cases first with
      | nil =>
          cases second with
          | nil => simp [boolDot, boolRowXor]
          | cons value tail => simp at hlength
      | cons firstBit firstTail =>
          cases second with
          | nil => simp at hlength
          | cons secondBit secondTail =>
              have htail : firstTail.length = secondTail.length := by
                simpa using hlength
              simp only [boolRowXor, List.zipWith_cons_cons,
                boolDot_cons]
              have hdot := ih firstTail secondTail htail
              simp only [boolRowXor] at hdot
              rw [hdot]
              cases bit <;> cases firstBit <;>
                cases secondBit <;>
                cases boolDot rest firstTail <;>
                cases boolDot rest secondTail <;> decide

private theorem boolVectorXor3_cons
    (a b c : Bool) (as bs cs : List Bool) :
    boolVectorXor3 (a :: as) (b :: bs) (c :: cs) =
      ((a ^^ b) ^^ c) :: boolVectorXor3 as bs cs := by
  rfl

private theorem boolDot_xor3_values
    (coeff first second third : List Bool)
    (hfirst : first.length = second.length)
    (hsecond : second.length = third.length) :
    boolDot coeff (boolVectorXor3 first second third) =
      ((boolDot coeff first ^^ boolDot coeff second) ^^
        boolDot coeff third) := by
  unfold boolVectorXor3
  rw [boolDot_xor_values]
  · rw [boolDot_xor_values coeff first second hfirst]
  · simp [boolRowXor_length, hfirst, hsecond]

/-- Three-point affine identity for triangular back substitution.
All three free rows have the number of entries specified by the
physical pivot table. -/
theorem boolBasisBackSubstituteFree_xor3
    (basis : BoolParityBasis)
    (first second third : List Bool)
    (hfirst : first.length = boolBasisFreeCount basis)
    (hsecond : second.length = boolBasisFreeCount basis)
    (hthird : third.length = boolBasisFreeCount basis) :
    boolBasisBackSubstituteFree basis
      (boolVectorXor3 first second third) =
        boolVectorXor3
          (boolBasisBackSubstituteFree basis first)
          (boolBasisBackSubstituteFree basis second)
          (boolBasisBackSubstituteFree basis third) := by
  induction basis generalizing first second third with
  | nil => rfl
  | cons entry rest ih =>
      cases entry with
      | none =>
          cases first with
          | nil => simp [boolBasisFreeCount] at hfirst
          | cons firstBit firstTail =>
              cases second with
              | nil => simp [boolBasisFreeCount] at hsecond
              | cons secondBit secondTail =>
                  cases third with
                  | nil => simp [boolBasisFreeCount] at hthird
                  | cons thirdBit thirdTail =>
                      have hf : firstTail.length =
                          boolBasisFreeCount rest := by
                        simpa [boolBasisFreeCount] using hfirst
                      have hs : secondTail.length =
                          boolBasisFreeCount rest := by
                        simpa [boolBasisFreeCount] using hsecond
                      have ht : thirdTail.length =
                          boolBasisFreeCount rest := by
                        simpa [boolBasisFreeCount] using hthird
                      simp only [boolVectorXor3_cons,
                        boolBasisBackSubstituteFree]
                      exact congrArg (List.cons
                        ((firstBit ^^ secondBit) ^^ thirdBit))
                          (ih firstTail secondTail thirdTail hf hs ht)
      | some row =>
          have hf : first.length = boolBasisFreeCount rest := by
            simpa [boolBasisFreeCount] using hfirst
          have hs : second.length = boolBasisFreeCount rest := by
            simpa [boolBasisFreeCount] using hsecond
          have ht : third.length = boolBasisFreeCount rest := by
            simpa [boolBasisFreeCount] using hthird
          have htail := ih first second third hf hs ht
          let a := boolBasisBackSubstituteFree rest first
          let b := boolBasisBackSubstituteFree rest second
          let c := boolBasisBackSubstituteFree rest third
          have hab : a.length = b.length := by
            simp [a, b, boolBasisBackSubstituteFree_length]
          have hbc : b.length = c.length := by
            simp [b, c, boolBasisBackSubstituteFree_length]
          have hdot := boolDot_xor3_values
            row.1 a b c hab hbc
          change (row.2 ^^ boolDot row.1
              (boolBasisBackSubstituteFree rest
                (boolVectorXor3 first second third))) ::
              boolBasisBackSubstituteFree rest
                (boolVectorXor3 first second third) =
            boolVectorXor3
              ((row.2 ^^ boolDot row.1 a) :: a)
              ((row.2 ^^ boolDot row.1 b) :: b)
              ((row.2 ^^ boolDot row.1 c) :: c)
          rw [htail, boolVectorXor3_cons, hdot]
          congr 1
          cases row.2 <;>
            cases boolDot row.1 a <;>
            cases boolDot row.1 b <;>
            cases boolDot row.1 c <;> decide

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
