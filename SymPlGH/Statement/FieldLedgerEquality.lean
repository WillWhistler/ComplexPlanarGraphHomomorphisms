module

public import SymPlGH.Core.SUnitExponentHeight
public import SymPlGH.Statement.FieldLogHeightBitSize
public import SymPlGH.Statement.SUnitLedgerMatchProgram
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Statement.FieldFirstNonzeroIndexProgram
public import SymPlGH.Core.SUnitLedgerBasis

/-!
# Exact equality of normalized ledger values

The two ordinary factors can be zero. Otherwise divide them and
subtract the binary exponent rows, then compare with the fixed
generators using a cap derived from the encoded quotient.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical NumberField

noncomputable section

variable {d : ℕ} (P : Presentation d)

/-- A closed value is given by a binary exponent row and one ordinary
factor, which absorbs the torsion factor. -/
abbrev FieldLedgerValue (k : ℕ) := (Fin k → ℤ) × P.K

/-- The bit encoding of ledger values: an integer exponent vector and a field element. -/
abbrev Presentation.fieldLedgerValueBits (k : ℕ) : BitEncoding (FieldLedgerValue P k) :=
  prodBitEncoding (integerVectorEncoding k) P.bitEncoding

/-- The field value of a ledger: its field element times the product of the generators to their
    exponents. -/
def FieldLedgerValue.denote {k : ℕ} (g : Fin k → P.Kˣ) (x : FieldLedgerValue P k) : P.K :=
  x.2 * ∏ i, (g i : P.K)^x.1 i

def presentedZeroProgram : Program P.K Bool P.bitEncoding boolBitEncoding := by
  classical
  exact equal.comp (P.fieldNonzeroFlagProgram.fanout (constant P.bitEncoding natBitEncoding 0))

@[simp] theorem presentedZeroProgram_run (x : P.K) :
    (presentedZeroProgram P).run x = decide (x = 0) := by
  classical
  by_cases same : x = 0 <;> simp [presentedZeroProgram, same]

end
end SymPlGH.Statement
