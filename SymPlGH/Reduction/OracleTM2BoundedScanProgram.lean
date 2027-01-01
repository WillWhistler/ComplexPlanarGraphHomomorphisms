module

public import SymPlGH.Reduction.OracleTM2ConfigurationSize
public import PlanarHom.BoundedIterationMachine

/-!
# Costed bounded scanning from one physical transition

The bounded-iteration TM2 compiler takes a polynomial-time program for
one ordinary transition. The configuration-size bound proved for every
intermediate scan state supplies its required size invariant.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open PlanarHom.Complexity

/-- Use the exact local configuration codewords in PlanarHom's typed
finite-machine compiler. -/
noncomputable def compilerCfgCode (m : OracleTM2) :
    PlanarHom.Complexity.BitEncoding m.Cfg where
  encode := (m.cfgBitEncoding).encode
  decode := (m.cfgBitEncoding).decode
  decode_encode := (m.cfgBitEncoding).decode_encode

/-- A fixed polynomial bounding every intermediate configuration in a
bounded ordinary scan. -/
noncomputable def scanSizePolynomial (m : OracleTM2) :
    Polynomial ℕ :=
  Polynomial.C m.controlBitBound +
    Polynomial.C 2 *
      (Polynomial.C m.stackCount *
        (Polynomial.C 2 *
          ((Polynomial.C m.stackCount * Polynomial.X +
              Polynomial.C m.stackCount * Polynomial.X *
                Polynomial.C m.ordinaryPushBudget) *
                Polynomial.C (m.symbolBitBound + 1) +
            Polynomial.C 1) + Polynomial.C 1) + Polynomial.C 1)

/-- Explicit evaluation of the scan size polynomial. -/
theorem scanSizePolynomial_eval (m : OracleTM2) (size : ℕ) :
    m.scanSizePolynomial.eval size =
      m.controlBitBound +
        2 * (m.stackCount *
          (2 * ((m.stackCount * size +
              m.stackCount * size * m.ordinaryPushBudget) *
              (m.symbolBitBound + 1) + 1) + 1) + 1) := by
  simp [scanSizePolynomial, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X]

/-- The size invariant needed by physical bounded iteration. The unary
fuel and the starting configuration are both charged to the input word. -/
theorem advance_size_le_scan_polynomial (m : OracleTM2)
    (fuel : ℕ) (cfg : m.Cfg) (steps : ℕ)
    (hsteps : steps ≤ fuel) :
    ((m.compilerCfgCode).encode (m.ordinaryAdvance steps cfg)).length ≤
      m.scanSizePolynomial.eval
        (((PlanarHom.Complexity.BitEncoding.unaryNat).prod
          m.compilerCfgCode).encode (fuel, cfg)).length := by
  let N :=
    (((PlanarHom.Complexity.BitEncoding.unaryNat).prod
      m.compilerCfgCode).encode (fuel, cfg)).length
  have hN :
      N = 2 * fuel + (m.cfgBitEncoding).size cfg + 1 := by
    simp [N, compilerCfgCode, SymPlGH.BitEncoding.size]
  have hcfgN :
      (m.cfgBitEncoding).size cfg ≤ N := by omega
  have hstepsN : steps ≤ N := by omega
  have htotalN :
      m.totalStackLength cfg ≤ m.stackCount * N := by
    exact (m.totalStackLength_le_cfg_size cfg).trans
      (Nat.mul_le_mul_left _ hcfgN)
  change (m.cfgBitEncoding).size (m.ordinaryAdvance steps cfg) ≤ _
  rw [m.scanSizePolynomial_eval]
  apply (m.cfg_encoding_size_ordinaryAdvance_le steps cfg).trans
  gcongr

/-- A genuine standard TM2 program for one ordinary transition yields a
genuine standard TM2 program for bounded scanning. The only remaining
implementation premise is the one-transition program. -/
noncomputable def ordinaryAdvancePolytimeOfTransition
    (m : OracleTM2)
    (body : Turing.TM2ComputableInPolyTime
      m.compilerCfgCode.toFinEncoding.encode
      m.compilerCfgCode.toFinEncoding.encode
      m.ordinaryTransition) :
    Turing.TM2ComputableInPolyTime
      ((PlanarHom.Complexity.BitEncoding.unaryNat).prod
        m.compilerCfgCode).toFinEncoding.encode
      m.compilerCfgCode.toFinEncoding.encode
      (fun input : ℕ × m.Cfg =>
        m.ordinaryAdvance input.1 input.2) := by
  simpa only [ordinaryAdvance] using
    PlanarHom.BoundedIterationMachine.computer
      m.compilerCfgCode m.ordinaryTransition body
      m.scanSizePolynomial
      (fun fuel cfg steps hsteps =>
        m.advance_size_le_scan_polynomial fuel cfg steps hsteps)

end PlanarHom.Complexity.OracleTM2
