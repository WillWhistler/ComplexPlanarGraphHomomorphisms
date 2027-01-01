module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParitySolve

/-!
# Free parameters of a Boolean triangular parity basis

The costed parity elimination returns a triangular basis. The
back substitution sets every free column to zero and produces one
solution. Here free columns instead receive arbitrary Boolean values.
The resulting words are exactly all solutions of the triangular
system. This is a semantic bridge for later affine-support quadratic
sums; a source-paid parameter-to-phase packet compiler is separate.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

/-- Number of unpivoted columns in a triangular Boolean basis. -/
def boolBasisFreeCount : BoolParityBasis → ℕ
  | [] => 0
  | none :: rest => boolBasisFreeCount rest + 1
  | some _ :: rest => boolBasisFreeCount rest

/-- Back substitute with arbitrary values at the unpivoted columns.
Missing parameters default to false, so the function is total; the
exact-length theorem below uses the intended parameter format. -/
def boolBasisBackSubstituteFree :
    BoolParityBasis → List Bool → List Bool
  | [], _ => []
  | none :: rest, free =>
      free.headD false :: boolBasisBackSubstituteFree rest free.tail
  | some row :: rest, free =>
      let suffix := boolBasisBackSubstituteFree rest free
      (row.2 ^^ boolDot row.1 suffix) :: suffix

/-- Read the free columns from a full assignment in basis order. -/
def boolBasisFreeParameters :
    BoolParityBasis → List Bool → List Bool
  | [], _ => []
  | none :: rest, values =>
      values.headD false :: boolBasisFreeParameters rest values.tail
  | some _ :: rest, values =>
      boolBasisFreeParameters rest values.tail

/-- Back substitution with prescribed free values returns a solution with one entry per basis row. -/
theorem boolBasisBackSubstituteFree_length
    (basis : BoolParityBasis) (free : List Bool) :
    (boolBasisBackSubstituteFree basis free).length = basis.length := by
  induction basis generalizing free with
  | nil => rfl
  | cons entry rest ih =>
      cases entry <;>
        simp [boolBasisBackSubstituteFree, ih]

/-- Every choice of free parameters satisfies the triangular basis. -/
theorem boolBasisBackSubstituteFree_satisfied
    (basis : BoolParityBasis) (free : List Bool) :
    boolBasisSatisfied basis
      (boolBasisBackSubstituteFree basis free) := by
  induction basis generalizing free with
  | nil => trivial
  | cons entry rest ih =>
      cases entry with
      | none =>
          exact ih free.tail
      | some row =>
          change
            ((row.2 ^^ boolDot row.1
                (boolBasisBackSubstituteFree rest free)) ^^
                  boolDot row.1
                    (boolBasisBackSubstituteFree rest free)) = row.2 ∧
              boolBasisSatisfied rest
                (boolBasisBackSubstituteFree rest free)
          constructor
          · cases row.2 <;>
              cases boolDot row.1
                (boolBasisBackSubstituteFree rest free) <;> decide
          · exact ih free

/-- Extraction returns exactly the declared number of free bits. -/
theorem boolBasisFreeParameters_length
    (basis : BoolParityBasis) (values : List Bool)
    (h : boolBasisSatisfied basis values) :
    (boolBasisFreeParameters basis values).length =
      boolBasisFreeCount basis := by
  induction basis generalizing values with
  | nil => rfl
  | cons entry rest ih =>
      cases values with
      | nil => cases entry <;> cases h
      | cons value tail =>
          cases entry with
          | none =>
              simpa [boolBasisFreeParameters,
                boolBasisFreeCount] using ih tail h
          | some row =>
              simpa [boolBasisFreeParameters,
                boolBasisFreeCount] using ih tail h.2

/-- Back substitution recovers every satisfying assignment from
its free-column values. -/
theorem boolBasisBackSubstituteFree_extract
    (basis : BoolParityBasis) (values : List Bool)
    (h : boolBasisSatisfied basis values) :
    boolBasisBackSubstituteFree basis
      (boolBasisFreeParameters basis values) = values := by
  induction basis generalizing values with
  | nil =>
      cases values with
      | nil => rfl
      | cons value tail => cases h
  | cons entry rest ih =>
      cases values with
      | nil => cases entry <;> cases h
      | cons value tail =>
          cases entry with
          | none =>
              simpa [boolBasisBackSubstituteFree,
                boolBasisFreeParameters] using
                congrArg (List.cons value) (ih tail h)
          | some row =>
              rcases row with ⟨coeff, rhs⟩
              have htail := ih tail h.2
              have hrow : (value ^^ boolDot coeff tail) = rhs := h.1
              have hhead : (rhs ^^ boolDot coeff tail) = value := by
                calc
                  (rhs ^^ boolDot coeff tail) =
                      ((value ^^ boolDot coeff tail) ^^
                        boolDot coeff tail) := by rw [hrow]
                  _ = value := by
                    cases value <;>
                      cases hdot : boolDot coeff tail <;> simp
              simp [boolBasisBackSubstituteFree,
                boolBasisFreeParameters, htail, hhead]

/-- Exact-length free rows are recovered from their back-substituted
solutions. Thus different free rows cannot double-count a solution. -/
theorem boolBasisFreeParameters_backSubstitute
    (basis : BoolParityBasis) (free : List Bool)
    (hlen : free.length = boolBasisFreeCount basis) :
    boolBasisFreeParameters basis
      (boolBasisBackSubstituteFree basis free) = free := by
  induction basis generalizing free with
  | nil =>
      have hnil : free = [] := List.length_eq_zero_iff.mp hlen
      subst free
      rfl
  | cons entry rest ih =>
      cases entry with
      | none =>
          cases free with
          | nil => simp [boolBasisFreeCount] at hlen
          | cons bit bits =>
              have htail : bits.length = boolBasisFreeCount rest := by
                simpa [boolBasisFreeCount] using hlen
              simpa [boolBasisFreeParameters,
                boolBasisBackSubstituteFree] using
                congrArg (List.cons bit) (ih bits htail)
      | some row =>
          have htail : free.length = boolBasisFreeCount rest := by
            simpa [boolBasisFreeCount] using hlen
          simpa [boolBasisFreeParameters,
            boolBasisBackSubstituteFree] using ih free htail

end SymPlGH.Algorithm.Pfaffian
