module

public import SymPlGH.Reduction.OracleTM2ReplayPrefixRun

/-!
# A charged-run cap for physical answer replay

The complete configuration codec has a fixed polynomial size bound on
every charged run prefix. The replay state additionally carries unary scan
fuel, giving an explicit cap for all prefixes of a genuine transcript.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open PlanarHom.Complexity

/-- Exact size of one live replay state under the bounded scanner codec. -/
theorem replayStateBitEncoding_size_some (m : OracleTM2)
    (fuel : ℕ) (cfg : m.Cfg) :
    (m.replayStateBitEncoding).size (some (fuel, cfg)) =
      2 * fuel + (m.cfgBitEncoding).size cfg + 2 := by
  rw [replayStateBitEncoding, optionBitEncoding_size_some]
  change (((PlanarHom.Complexity.BitEncoding.unaryNat).prod
    m.compilerCfgCode).encode (fuel, cfg)).length + 1 = _
  rw [PlanarHom.Complexity.BitEncoding.prod_length]
  simp [PlanarHom.Complexity.BitEncoding.unaryNat_length,
    compilerCfgCode, SymPlGH.BitEncoding.size]

/-- Fixed polynomial expression for a live replay state's cap. -/
noncomputable def replaySourceCap (m : OracleTM2)
    (inputLength fuel : ℕ) : ℕ :=
  2 * fuel + m.cfgGrowthPolynomial.eval
    (inputLength + fuel) + 2

/-- An actual charged prefix fits the cap computed from its original
public input length and the complete run's fuel allowance. -/
theorem replayStateBitEncoding_size_le_sourceCap
    (m : OracleTM2) (oracle : Bits → Bits)
    (input : Bits) (middle : m.Cfg)
    (steps cost fuel : ℕ)
    (transcript : OracleTM2.Transcript)
    (h : m.Run oracle (m.initial input) middle
      steps cost transcript)
    (hcost : cost ≤ fuel) :
    (m.replayStateBitEncoding).size (some (fuel, middle)) ≤
      m.replaySourceCap input.length fuel := by
  rw [m.replayStateBitEncoding_size_some]
  have hcfg := h.cfg_encoding_size_le_input_polynomial
    m oracle input middle steps cost transcript
  have hpoly :
      m.cfgGrowthPolynomial.eval (input.length + cost) ≤
        m.cfgGrowthPolynomial.eval
          (input.length + fuel) := by
    rw [m.cfgGrowthPolynomial_eval,
      m.cfgGrowthPolynomial_eval]
    gcongr
  dsimp only [replaySourceCap]
  omega

end PlanarHom.Complexity.OracleTM2
