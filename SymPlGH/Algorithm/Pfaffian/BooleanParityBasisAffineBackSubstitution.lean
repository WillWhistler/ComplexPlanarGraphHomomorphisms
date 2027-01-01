module

public import SymPlGH.Algorithm.Pfaffian.BooleanParityBasisFreeParameters

/-!
# Affine structure of Boolean triangular back substitution

Clearing the right-hand side of each pivot equation gives the
homogeneous solution map. The solution of an arbitrary triangular
system at the XOR of two free rows is the XOR of its solution at the
first row and the homogeneous solution at the second row. Exact
free-row lengths identify the intended coordinates.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

/-- Clear every pivot right-hand side without changing the triangular
shape or the free-column positions. -/
def boolBasisHomogeneous (basis : BoolParityBasis) :
    BoolParityBasis :=
  match basis with
  | [] => []
  | none :: rest => none :: boolBasisHomogeneous rest
  | some row :: rest =>
      some (row.1, false) :: boolBasisHomogeneous rest

/-- Taking the homogeneous part of a parity basis keeps its length. -/
@[simp] theorem boolBasisHomogeneous_length
    (basis : BoolParityBasis) :
    (boolBasisHomogeneous basis).length = basis.length := by
  induction basis with
  | nil => rfl
  | cons entry rest ih =>
      cases entry <;> simp [boolBasisHomogeneous, ih]

/-- Taking the homogeneous part of a parity basis keeps its number of free variables. -/
@[simp] theorem boolBasisHomogeneous_freeCount
    (basis : BoolParityBasis) :
    boolBasisFreeCount (boolBasisHomogeneous basis) =
      boolBasisFreeCount basis := by
  induction basis with
  | nil => rfl
  | cons entry rest ih =>
      cases entry <;>
        simp [boolBasisHomogeneous, boolBasisFreeCount, ih]

/-- The Boolean dot product distributes over componentwise XOR in
its value row when the two value rows have equal physical length. -/
theorem boolDot_xor_values
    (coeff left right : List Bool)
    (hlength : left.length = right.length) :
    boolDot coeff (boolRowXor left right) =
      (boolDot coeff left ^^ boolDot coeff right) := by
  induction coeff generalizing left right with
  | nil => simp [boolDot]
  | cons bit coeff ih =>
      cases left with
      | nil =>
          cases right with
          | nil => simp [boolDot, boolRowXor]
          | cons value rest => simp at hlength
      | cons leftBit leftRest =>
          cases right with
          | nil => simp at hlength
          | cons rightBit rightRest =>
              have htail : leftRest.length = rightRest.length := by
                simpa using hlength
              simp only [boolRowXor, List.zipWith_cons_cons,
                boolDot_cons]
              change
                ((bit && (leftBit ^^ rightBit)) ^^
                  boolDot coeff (boolRowXor leftRest rightRest)) =
                  (((bit && leftBit) ^^ boolDot coeff leftRest) ^^
                    ((bit && rightBit) ^^ boolDot coeff rightRest))
              rw [ih leftRest rightRest htail]
              cases bit <;> cases leftBit <;> cases rightBit <;>
                cases boolDot coeff leftRest <;>
                cases boolDot coeff rightRest <;> decide

/-- Back substitution is affine in the free-column row. The second
summand uses the same pivot coefficients with zero right-hand sides. -/
theorem boolBasisBackSubstituteFree_affine
    (basis : BoolParityBasis) (first second : List Bool)
    (hfirst : first.length = boolBasisFreeCount basis)
    (hsecond : second.length = boolBasisFreeCount basis) :
    boolBasisBackSubstituteFree basis
        (boolRowXor first second) =
      boolRowXor
        (boolBasisBackSubstituteFree basis first)
        (boolBasisBackSubstituteFree
          (boolBasisHomogeneous basis) second) := by
  induction basis generalizing first second with
  | nil => simp [boolBasisBackSubstituteFree,
      boolBasisHomogeneous, boolRowXor]
  | cons entry rest ih =>
      cases entry with
      | none =>
          cases first with
          | nil => simp [boolBasisFreeCount] at hfirst
          | cons firstBit firstRest =>
              cases second with
              | nil => simp [boolBasisFreeCount] at hsecond
              | cons secondBit secondRest =>
                  have hfirstRest :
                      firstRest.length = boolBasisFreeCount rest := by
                    simpa [boolBasisFreeCount] using hfirst
                  have hsecondRest :
                      secondRest.length = boolBasisFreeCount rest := by
                    simpa [boolBasisFreeCount] using hsecond
                  simpa [boolBasisBackSubstituteFree,
                    boolBasisHomogeneous, boolRowXor] using
                    congrArg (List.cons (firstBit ^^ secondBit))
                      (ih firstRest secondRest
                        hfirstRest hsecondRest)
      | some row =>
          have hfirstRest :
              first.length = boolBasisFreeCount rest := by
            simpa [boolBasisFreeCount] using hfirst
          have hsecondRest :
              second.length = boolBasisFreeCount rest := by
            simpa [boolBasisFreeCount] using hsecond
          let firstSuffix :=
            boolBasisBackSubstituteFree rest first
          let secondSuffix :=
            boolBasisBackSubstituteFree
              (boolBasisHomogeneous rest) second
          have htail := ih first second hfirstRest hsecondRest
          have hlength : firstSuffix.length =
              secondSuffix.length := by
            simp [firstSuffix, secondSuffix,
              boolBasisBackSubstituteFree_length]
          have hdot := boolDot_xor_values row.1
            firstSuffix secondSuffix hlength
          change (row.2 ^^ boolDot row.1
              (boolBasisBackSubstituteFree rest
                (boolRowXor first second))) ::
                boolBasisBackSubstituteFree rest
                  (boolRowXor first second) =
            boolRowXor
              ((row.2 ^^ boolDot row.1 firstSuffix) ::
                firstSuffix)
              (((false : Bool) ^^ boolDot row.1 secondSuffix) ::
                secondSuffix)
          rw [htail, hdot]
          simp only [boolRowXor, List.zipWith_cons_cons,
            Bool.false_xor]
          simp [firstSuffix, secondSuffix]

/-- Taking the homogeneous part of a parity basis is idempotent. -/
@[simp] theorem boolBasisHomogeneous_idempotent
    (basis : BoolParityBasis) :
    boolBasisHomogeneous (boolBasisHomogeneous basis) =
      boolBasisHomogeneous basis := by
  induction basis with
  | nil => rfl
  | cons entry rest ih =>
      cases entry <;> simp [boolBasisHomogeneous, ih]

end SymPlGH.Algorithm.Pfaffian
