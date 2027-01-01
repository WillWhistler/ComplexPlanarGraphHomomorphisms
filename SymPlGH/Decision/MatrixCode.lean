module

public import SymPlGH.Decision.Rational
public import Mathlib.Computability.Partrec

/-!
# Entry points on matrix codes

`Code` is the type
`List (ℤ × ℕ) × List (List (List (ℤ × ℕ))) × List (List (List (ℤ × ℕ)))`,
definitionally the `SymPlGH.Decision.MatrixCode` of the public decidability
statement (`Statement/PlanarGHDecision`, copied into `Challenge.lean`): the
coordinates of the unit, of the products of basis vectors and of the matrix
entries. This module states it with the `Primcodable` instance Lean infers and
proves computability of the three accessors a classifier starts from: the
length of the first component, the lookup of a coordinate code with default
`(0, 1)`, and the conversion of a code to a rational number for the arithmetic
of `SymPlGH.Decision.Rational`.

Used for the input of the decision procedure, Lemma 45.3.
-/

@[expose] public section

namespace SymPlGH.Decision.MatrixCode

/-- The matrix code type of the public decidability statement. -/
abbrev Code := List (ℤ × ℕ) × List (List (List (ℤ × ℕ))) × List (List (List (ℤ × ℕ)))

/-- The `Primcodable` instance Lean infers on `Code`: the standard product and
list encodings over `ℤ` and `ℕ` (Lemma 45.3). -/
@[instance_reducible] def primcodable : Primcodable Code := inferInstance

/-- The length of the first component, the number of unit coordinates, which is
the degree of the presented field on a valid code (Lemma 45.3). -/
def degree (c : Code) : ℕ := c.1.length

/-- The `(i, j, k)` entry of a three-level table of rational codes, with default
`(0, 1)` outside the table. -/
def lookup (t : List (List (List (ℤ × ℕ)))) (i j k : ℕ) : ℤ × ℕ :=
  ((t.getD i []).getD j []).getD k (0, 1)

/-- Coordinate `k` of the product of basis vectors `i` and `j`, with default
`(0, 1)` (Lemma 45.3). -/
def productCode (c : Code) (i j k : ℕ) : ℤ × ℕ := lookup c.2.1 i j k

/-- Coordinate `k` of the matrix entry in row `i` and column `j`, with default
`(0, 1)` (Lemma 45.3). -/
def entryCode (c : Code) (i j k : ℕ) : ℤ × ℕ := lookup c.2.2 i j k

/-- The rational number of a code `(n, d)`, reduced; it is `n / d` whenever
`d ≠ 0` (Lemma 45.3). -/
def toRat (c : ℤ × ℕ) : ℚ := mkRat c.1 c.2

/-- For a nonzero denominator the code denotes `n / d` (Lemma 45.3). -/
theorem toRat_eq_div (c : ℤ × ℕ) (_ : c.2 ≠ 0) : toRat c = (c.1 : ℚ) / (c.2 : ℚ) :=
  Rat.mkRat_eq_div c.1 c.2

/-- The code of a rational number by reduced numerator and denominator denotes it. -/
theorem toRat_num_den (x : ℚ) : toRat (x.num, x.den) = x :=
  Rat.mkRat_self x

section Conversion

attribute [local instance] ratPrimcodable

/-- The conversion is primitive recursive with the reduced-pair encoding
`ratPrimcodable` used by `SymPlGH.Decision.Rational`. -/
theorem toRat_primrec : Primrec toRat :=
  mkRat_primrec.comp Primrec.fst Primrec.snd

end Conversion

end SymPlGH.Decision.MatrixCode
