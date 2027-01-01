module

public import SymPlGH.Problem.Reverse.ReverseFaceEmitter
public import SymPlGH.Problem.BlackFace.BlackFaceScaleArithmetic

/-!
# Decode the actual face charges in the presented field

The three exponent words count the original sleeves, paid fan columns,
and conjugated fan-arm occurrences. Each exponent has a paid unary
encoding in the writer's output.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record PlanarCounting.Statement
open SymPlGH.Bridge

/-- Number of sleeves, fan columns and conjugated fan arms. -/
abbrev ReverseFaceLedger := ℕ × (ℕ × ℕ)

abbrev U_reverseFaceFieldCorrection := unaryNatBitEncoding

/-- The bit encoding of the face charge ledgers. -/
abbrev reverseFaceLedgerBits := prodBitEncoding U_reverseFaceFieldCorrection (prodBitEncoding U_reverseFaceFieldCorrection U_reverseFaceFieldCorrection)

abbrev V_reverseFaceFieldCorrection {d : ℕ} (P : SymPlGH.Statement.Presentation d) := valueBitEncoding P

/-- Read the paid exponent row and multiply in the given exact field.
The sleeve factor is the reciprocal of the scalar on the source side of
the face identity. -/
def reverseFaceCorrectionProgram {d : ℕ} (P : SymPlGH.Statement.Presentation d)
    (sleeveInverse fanColumn conjugateArm : P.K) :
    Program (ReverseFaceLedger × P.K) P.K (prodBitEncoding reverseFaceLedgerBits (V_reverseFaceFieldCorrection P)) (V_reverseFaceFieldCorrection P) := by
  let counts := projectFirst reverseFaceLedgerBits (V_reverseFaceFieldCorrection P)
  let read := projectSecond reverseFaceLedgerBits (V_reverseFaceFieldCorrection P)
  let tail := (projectSecond U_reverseFaceFieldCorrection (prodBitEncoding U_reverseFaceFieldCorrection U_reverseFaceFieldCorrection)).comp counts
  let sleeves := (projectFirst U_reverseFaceFieldCorrection (prodBitEncoding U_reverseFaceFieldCorrection U_reverseFaceFieldCorrection)).comp counts
  let columns := (projectFirst U_reverseFaceFieldCorrection U_reverseFaceFieldCorrection).comp tail
  let conjugate := (projectSecond U_reverseFaceFieldCorrection U_reverseFaceFieldCorrection).comp tail
  let power (base : P.K) (count : Program (ReverseFaceLedger × P.K) ℕ
      (prodBitEncoding reverseFaceLedgerBits (V_reverseFaceFieldCorrection P)) U_reverseFaceFieldCorrection) :=
    (checkerboardScalePowerProgram P).comp
      ((constant (prodBitEncoding reverseFaceLedgerBits (V_reverseFaceFieldCorrection P)) (V_reverseFaceFieldCorrection P) base).fanout (unaryMarkers.comp count))
  let mul := bitizedFieldMultiplicationProgram P
  let fan := mul.comp ((power fanColumn columns).fanout (power conjugateArm conjugate))
  exact mul.comp ((mul.comp ((power sleeveInverse sleeves).fanout fan)).fanout read)

/-- Running `reverseFaceCorrectionProgram` on `(ledger,answer)` returns `(sleeveInverse^ledger.1 *
    (fanColumn^ledger.2.1 * conjugateArm^ledger.2.2)) * answer`. -/
@[simp] theorem reverseFaceCorrectionProgram_run {d : ℕ} (P : SymPlGH.Statement.Presentation d)
    (sleeveInverse fanColumn conjugateArm : P.K) (ledger : ReverseFaceLedger) (answer : P.K) :
    (reverseFaceCorrectionProgram P sleeveInverse fanColumn conjugateArm).run (ledger,answer) =
      (sleeveInverse^ledger.1 * (fanColumn^ledger.2.1 * conjugateArm^ledger.2.2)) * answer := by
  simp [reverseFaceCorrectionProgram,unaryMarkers]

/-- The paid cross product proves exact recovery using the recorded
field factor. This includes a zero value of the oracle answer. -/
theorem reverseFaceCorrection_of_cross {d : ℕ} (P : SymPlGH.Statement.Presentation d)
    (sleeve fanColumn conjugateArm : P.K) (live : sleeve ≠ 0)
    (ledger : ReverseFaceLedger) (source answer : P.K)
    (paid : sleeve^ledger.1 * source = (fanColumn^ledger.2.1 * conjugateArm^ledger.2.2) * answer) :
    (reverseFaceCorrectionProgram P sleeve⁻¹ fanColumn conjugateArm).run (ledger,answer) = source := by
  rw [reverseFaceCorrectionProgram_run,mul_assoc,← paid,← mul_assoc,← mul_pow,
    inv_mul_cancel₀ live,one_pow,one_mul]

end SymPlGH.ProjectingSpider
