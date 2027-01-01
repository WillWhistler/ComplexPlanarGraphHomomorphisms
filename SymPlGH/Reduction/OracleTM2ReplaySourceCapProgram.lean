module

public import SymPlGH.Reduction.OracleTM2InitialConfigurationProgram
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize
public import SymPlGH.Complexity.Structured.FixedNaturalPolynomialEval

/-!
# Physical source-paid cap for oracle replay

The source word contains unary scan fuel and the raw machine input.
Its physical length bounds both values, so a fixed polynomial in that
length dominates the charged-run replay cap and can be printed in unary.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured

/-- Source representation for a supplied scan budget and raw input word. -/
def replaySourceBitEncoding (_m : OracleTM2) :
    SymPlGH.BitEncoding (ℕ × List Bool) :=
  planarHomProductEncoding scanFuelBitEncoding bitstringEncoding

/-- The fixed polynomial printed as the replay state cap. -/
noncomputable def replaySourceCapPolynomial (m : OracleTM2) :
    Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X +
    m.cfgGrowthPolynomial + Polynomial.C 2

/-- Explicit evaluation of the replay source cap polynomial. -/
theorem replaySourceCapPolynomial_eval (m : OracleTM2)
    (size : ℕ) :
    m.replaySourceCapPolynomial.eval size =
      2 * size + m.cfgGrowthPolynomial.eval size + 2 := by
  simp [replaySourceCapPolynomial,
    Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X]

/-- The physical source word charges both the scan fuel and input bits. -/
theorem replaySourceBitEncoding_size (m : OracleTM2)
    (fuel : ℕ) (input : List Bool) :
    (m.replaySourceBitEncoding).size (fuel, input) =
      2 * fuel + input.length + 1 := by
  change (((PlanarHom.Complexity.BitEncoding.unaryNat).prod
    (planarHomEncoding bitstringEncoding)).encode
      (fuel, input)).length = _
  rw [PlanarHom.Complexity.BitEncoding.prod_length]
  simp [PlanarHom.Complexity.BitEncoding.unaryNat_length,
    planarHomEncoding, bitstringEncoding_encode]

/-- The polynomial evaluated on source-word length dominates the
charged-run state cap for the same fuel and input. -/
theorem replaySourceCap_le_polynomial (m : OracleTM2)
    (fuel : ℕ) (input : List Bool) :
    m.replaySourceCap input.length fuel ≤
      m.replaySourceCapPolynomial.eval
        ((m.replaySourceBitEncoding).size (fuel, input)) := by
  let size := (m.replaySourceBitEncoding).size (fuel, input)
  have hsize : size = 2 * fuel + input.length + 1 :=
    m.replaySourceBitEncoding_size fuel input
  have harg : input.length + fuel ≤ size := by omega
  have hpoly :
      m.cfgGrowthPolynomial.eval (input.length + fuel) ≤
        m.cfgGrowthPolynomial.eval size := by
    rw [m.cfgGrowthPolynomial_eval,
      m.cfgGrowthPolynomial_eval]
    gcongr
  rw [replaySourceCapPolynomial_eval]
  dsimp only [replaySourceCap]
  change 2 * fuel +
      m.cfgGrowthPolynomial.eval (input.length + fuel) + 2 ≤
    2 * size + m.cfgGrowthPolynomial.eval size + 2
  omega

/-- Standard-TM2 printing of the source-paid unary replay cap. -/
noncomputable def replaySourceCapProgram (m : OracleTM2) :
    Program (ℕ × List Bool) ℕ
      (replaySourceBitEncoding m) unaryNatBitEncoding :=
  (fixedNaturalPolynomialEval m.replaySourceCapPolynomial).comp
    (physicalEncodingSizeUnary m.replaySourceBitEncoding)

/-- The cap program evaluates the cap polynomial at the size of the encoded fuel and input. -/
@[simp] theorem replaySourceCapProgram_run (m : OracleTM2)
    (fuel : ℕ) (input : List Bool) :
    m.replaySourceCapProgram.run (fuel, input) =
      m.replaySourceCapPolynomial.eval
        ((m.replaySourceBitEncoding).size (fuel, input)) := by
  simp [replaySourceCapProgram]

end PlanarHom.Complexity.OracleTM2
