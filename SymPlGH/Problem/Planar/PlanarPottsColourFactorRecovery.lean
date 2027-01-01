module

public import SymPlGH.Complexity.Structured.GeometricPowerFromFrames
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.Constant

/-!
# Exact costed recovery from standard three-colouring factors

A fixed reference triangle has six colourings. Each independently
free pendant choice contributes two. The exponent here is paid by an
actual framed marker list, so the factor and natural quotient are
computed by standard polynomial-time TM2 programs. The recovery law
also covers a zero source count.
-/

@[expose] public section

namespace SymPlGH.Problem.PlanarPottsColourFactorRecovery

open SymPlGH.Complexity.Structured

abbrev PlanarPlanarPottsColourFactorRecovery.N := natBitEncoding
open PlanarPlanarPottsColourFactorRecovery
abbrev PlanarPlanarPottsColourFactorRecovery.M := listBitEncoding N
abbrev PlanarPlanarPottsColourFactorRecovery.I := prodBitEncoding M N

/-- The source-paid multiplicative colouring factor. -/
noncomputable def factor : Program (List ℕ) ℕ M N :=
  geometricDoubleFoldProgram.comp
    ((constant M N 6).fanout (Program.identity M))

/-- The factor program returns `6 * 2^k` for `k` markers. -/
@[simp] theorem factor_run (markers : List ℕ) :
    factor.run markers = 6 * 2 ^ markers.length := by
  simp [factor]

/-- Divide one oracle answer by its source-paid triangle/pendant
factor using the checked binary long-division machine. -/
noncomputable def recover :
    Program (List ℕ × ℕ) ℕ I N := by
  let markers := projectFirst M N
  let answer := projectSecond M N
  let divisor := factor.comp markers
  let quotient := naturalDivMod.comp
    (answer.fanout divisor)
  exact (projectFirst N N).comp quotient

/-- The recovery program divides the answer by `6 * 2^k`. -/
@[simp] theorem recover_run (markers : List ℕ) (answer : ℕ) :
    recover.run (markers, answer) =
      answer / (6 * 2 ^ markers.length) := by
  simp [recover]

end SymPlGH.Problem.PlanarPottsColourFactorRecovery
