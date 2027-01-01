module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithUnitScaling
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed fixed-cyclic row scaling

The modulus and scalar are compiled into a standard-TM2 program.
The source row's framed terms pay for the output terms. Exactness is
stated against the numeric Smith row operation.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithScaleProgram.N := natBitEncoding
open FiniteNetworkCyclicSmithScaleProgram
abbrev FiniteNetworkCyclicSmithScaleProgram.Term := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithScaleProgram.Terms := listBitEncoding Term
abbrev FiniteNetworkCyclicSmithScaleProgram.Row := prodBitEncoding Terms N

/-- Multiply one natural by a compiled scalar and take its remainder
modulo a compiled modulus. -/
noncomputable def cyclicScaleResidueProgram
    (modulus scalar : ℕ) :
    Program ℕ ℕ N N := by
  let scaled : Program ℕ ℕ N N :=
    multiplication.comp
      ((constant N N scalar).fanout (Program.identity N))
  let fixedModulus : Program ℕ ℕ N N :=
    constant N N modulus
  exact (projectSecond N N).comp
    (naturalDivMod.comp (scaled.fanout fixedModulus))

/-- The residue scaling program multiplies modulo the modulus. -/
@[simp] theorem cyclicScaleResidueProgram_run
    (modulus scalar value : ℕ) :
    (cyclicScaleResidueProgram modulus scalar).run value =
      scalar * value % modulus := by
  simp [cyclicScaleResidueProgram]

/-- Scale one sparse term, preserving its variable index. -/
noncomputable def cyclicScaleTermProgram
    (modulus scalar : ℕ) :
    Program (ℕ × ℕ) (ℕ × ℕ) Term Term := by
  let index : Program _ ℕ Term N := projectFirst N N
  let coefficient : Program _ ℕ Term N := projectSecond N N
  exact index.fanout
    ((cyclicScaleResidueProgram modulus scalar).comp coefficient)

/-- The term scaling program scales the coefficient of a term. -/
@[simp] theorem cyclicScaleTermProgram_run
    (modulus scalar : ℕ) (term : ℕ × ℕ) :
    (cyclicScaleTermProgram modulus scalar).run term =
      (term.1, scalar * term.2 % modulus) := by
  simp [cyclicScaleTermProgram]

/-- Scale a whole framed row, including its right-hand side. -/
noncomputable def cyclicScaleRowProgram
    (modulus scalar : ℕ) :
    Program NumericRow NumericRow Row Row := by
  let terms : Program _ (List (ℕ × ℕ)) Row Terms :=
    projectFirst Terms N
  let target : Program _ ℕ Row N :=
    projectSecond Terms N
  let scaledTerms : Program _ (List (ℕ × ℕ)) Row Terms :=
    (mapFramedList (cyclicScaleTermProgram modulus scalar)).comp
      terms
  let scaledTarget : Program _ ℕ Row N :=
    (cyclicScaleResidueProgram modulus scalar).comp target
  exact scaledTerms.fanout scaledTarget

/-- The row scaling program scales a row. -/
@[simp] theorem cyclicScaleRowProgram_run
    (modulus scalar : ℕ) (row : NumericRow) :
    (cyclicScaleRowProgram modulus scalar).run row =
      scaleRow modulus scalar row := by
  simp [cyclicScaleRowProgram, scaleRow]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
