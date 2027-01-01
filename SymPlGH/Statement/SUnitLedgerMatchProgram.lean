module

public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Complexity.Structured.FixedIntegerVectorCircuit
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.IntegerArithmetic
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Exact matching of a multiplicative ledger with a field value

A physical marker cap bounds every materialized field power. If an
exponent exceeds the cap the comparison returns false. On successful
comparisons the exact field value is read in its original coordinates.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable section

variable {d : ℕ} (P : Presentation d)

abbrev B_sUnitLedgerMatchProgram := boolBitEncoding
abbrev SUnitLedgerMatchProgram.N := natBitEncoding
open SUnitLedgerMatchProgram
abbrev SUnitLedgerMatchProgram.Markers := listBitEncoding unitBitEncoding
abbrev Exp := prodBitEncoding Markers intBitEncoding

def cappedSignedPowerProgram (g : P.Kˣ) :
    Program (List Unit × ℤ) (Bool × P.K) Exp (prodBitEncoding B_sUnitLedgerMatchProgram P.bitEncoding) := by
  let cap := projectFirst Markers intBitEncoding
  let signed := integerSignedMagnitudeProgram.comp (projectSecond Markers intBitEncoding)
  let sign := (projectFirst B_sUnitLedgerMatchProgram N).comp signed
  let abs := (projectSecond B_sUnitLedgerMatchProgram N).comp signed
  let markers := (takeFramedList unitBitEncoding).comp (abs.fanout cap)
  let len := (unaryToBinary.comp (framedListLengthUnary unitBitEncoding)).comp markers
  let within := equal.comp (len.fanout abs)
  let base := (selectByBool P.bitEncoding).comp (sign.fanout
    ((constant Exp P.bitEncoding ((g⁻¹ : P.Kˣ) : P.K)).fanout (constant Exp P.bitEncoding (g : P.K))))
  exact within.fanout (P.fieldPowerMarkersProgram.comp (base.fanout markers))

private theorem cappedSignedPowerProgram_exact (g : P.Kˣ) (cap : List Unit) (exp : ℤ)
    (within : exp.natAbs ≤ cap.length) :
    ((cappedSignedPowerProgram P g).run (cap, exp)).2 = (g : P.K)^exp := by
  cases exp with
  | ofNat n =>
    change n ≤ cap.length at within
    have sign : (integerSignedMagnitude (n : ℤ)).1 = false := rfl
    simp [cappedSignedPowerProgram, min_eq_left within, sign]
  | negSucc n =>
    change n + 1 ≤ cap.length at within
    simp [cappedSignedPowerProgram, min_eq_left within, zpow_negSucc, inv_pow]

/-- One physical cap, binary exponents, a factor and a comparison value. -/
abbrev LedgerMatchInput (k : ℕ) := List Unit × ((Fin k → ℤ) × (P.K × P.K))

/-- The bit encoding of ledger-match inputs. -/
abbrev Presentation.ledgerMatchBits (k : ℕ) : BitEncoding (LedgerMatchInput P k) :=
  prodBitEncoding Markers (prodBitEncoding (integerVectorEncoding k) (prodBitEncoding P.bitEncoding P.bitEncoding))

def ledgerPowerRow {k : ℕ} (g : Fin k → P.Kˣ) :
    Program (LedgerMatchInput P k) (List (Bool × P.K)) (P.ledgerMatchBits k)
      (listBitEncoding (prodBitEncoding B_sUnitLedgerMatchProgram P.bitEncoding)) := by
  let numbers := integerVectorEncoding k
  let pair := prodBitEncoding P.bitEncoding P.bitEncoding
  let args := projectSecond Markers (prodBitEncoding numbers pair)
  let exponents := (projectFirst numbers pair).comp args
  let cap := projectFirst Markers (prodBitEncoding numbers pair)
  exact listFixedPrograms (P.ledgerMatchBits k) (prodBitEncoding B_sUnitLedgerMatchProgram P.bitEncoding) (List.ofFn fun i =>
    (cappedSignedPowerProgram P (g i)).comp
      (cap.fanout ((integerVectorGet k i).comp exponents)))

private theorem ledgerPowerRow_run {k : ℕ} (g : Fin k → P.Kˣ) (arg : LedgerMatchInput P k) :
    (ledgerPowerRow P g).run arg =
      List.ofFn fun i => (cappedSignedPowerProgram P (g i)).run (arg.1, arg.2.1 i) := by
  simp only [ledgerPowerRow, listFixedPrograms_run, List.map_ofFn]
  rfl

private theorem ledgerPowerRow_product {k : ℕ} (g : Fin k → P.Kˣ) (arg : LedgerMatchInput P k)
    (bounded : ∀ i, (arg.2.1 i).natAbs ≤ arg.1.length) :
    (((ledgerPowerRow P g).run arg).map Prod.snd).prod = ∏ i, (g i : P.K)^arg.2.1 i := by
  rw [ledgerPowerRow_run, List.map_ofFn, List.prod_ofFn]
  exact Finset.prod_congr rfl fun i _ => cappedSignedPowerProgram_exact P (g i) arg.1 (arg.2.1 i) (bounded i)

/-- A physical cap, binary exponents and an ordinary factor. -/
abbrev CappedLedgerValueInput (k : ℕ) := List Unit × ((Fin k → ℤ) × P.K)

/-- The bit encoding of capped ledger-value inputs. -/
abbrev Presentation.cappedLedgerValueBits (k : ℕ) : BitEncoding (CappedLedgerValueInput P k) :=
  prodBitEncoding Markers (prodBitEncoding (integerVectorEncoding k) P.bitEncoding)

/-- Read a scaled ledger in ordinary coordinates up to an input-paid cap.
When the cap bounds the exponents, the result is the exact field value. -/
def Presentation.cappedLedgerValueProgram {k : ℕ} (g : Fin k → P.Kˣ) :
    Program (CappedLedgerValueInput P k) P.K (P.cappedLedgerValueBits k) P.bitEncoding := by
  let numbers := integerVectorEncoding k
  let input := P.cappedLedgerValueBits k
  let data := projectSecond Markers (prodBitEncoding numbers P.bitEncoding)
  let exponent := (projectFirst numbers P.bitEncoding).comp data
  let factor := (projectSecond numbers P.bitEncoding).comp data
  let forRow := (projectFirst Markers (prodBitEncoding numbers P.bitEncoding)).fanout
    (exponent.fanout (factor.fanout (constant input P.bitEncoding 0)))
  let powers := P.fieldListProduct.comp ((mapFramedList (projectSecond B_sUnitLedgerMatchProgram P.bitEncoding)).comp
    ((ledgerPowerRow P g).comp forRow))
  exact P.multiplicationProgram.comp (factor.fanout powers)

/-- When all exponents are within the cap, the program computes the factor times the product of the
    unit powers. -/
theorem Presentation.cappedLedgerValueProgram_exact {k : ℕ} (g : Fin k → P.Kˣ)
    (cap : List Unit) (b : Fin k → ℤ) (factor : P.K)
    (bounded : ∀ i, (b i).natAbs ≤ cap.length) :
    (P.cappedLedgerValueProgram g).run (cap,b,factor) = factor * ∏ i, (g i : P.K)^b i := by
  change factor * (((ledgerPowerRow P g).run (cap,b,factor,0)).map Prod.snd).prod = _
  rw [ledgerPowerRow_product P g (cap,b,factor,0) bounded]

/-- The capped ledger value with factor zero is zero. -/
@[simp] theorem Presentation.cappedLedgerValueProgram_zero {k : ℕ} (g : Fin k → P.Kˣ)
    (cap : List Unit) (b : Fin k → ℤ) :
    (P.cappedLedgerValueProgram g).run (cap,b,0) = 0 := by
  change 0 * (((ledgerPowerRow P g).run (cap,b,0,0)).map Prod.snd).prod = 0
  exact zero_mul _

end
end SymPlGH.Statement
