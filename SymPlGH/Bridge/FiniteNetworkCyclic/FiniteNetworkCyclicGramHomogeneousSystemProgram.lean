module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramComponentRowsProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTAllModuli
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Paid homogeneous Smith system from a physical Gram square

Every physical row is reduced at the fixed modulus, enumerated into
indexed coefficients, and given zero right-hand side. The outer row
frames pay for the unary variable count expected by the exact
Smith/CRT solver. This program retains every physical entry, including
zeros, and does not infer a dimension from a binary header.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicGramHomogeneousSystemProgram := natBitEncoding
abbrev NL_finiteNetworkCyclicGramHomogeneousSystemProgram := listBitEncoding N_finiteNetworkCyclicGramHomogeneousSystemProgram
abbrev FiniteNetworkCyclicGramHomogeneousSystemProgram.NLL := listBitEncoding NL_finiteNetworkCyclicGramHomogeneousSystemProgram
open FiniteNetworkCyclicGramHomogeneousSystemProgram
abbrev Indexed_finiteNetworkCyclicGramHomogeneousSystemProgram := prodBitEncoding N_finiteNetworkCyclicGramHomogeneousSystemProgram N_finiteNetworkCyclicGramHomogeneousSystemProgram
abbrev FiniteNetworkCyclicGramHomogeneousSystemProgram.IndexedRow := listBitEncoding Indexed_finiteNetworkCyclicGramHomogeneousSystemProgram
abbrev FiniteNetworkCyclicGramHomogeneousSystemProgram.Equation := prodBitEncoding IndexedRow N_finiteNetworkCyclicGramHomogeneousSystemProgram

/-- The actual sparse homogeneous system printed from the numeric
Gram square, with entries reduced at the fixed modulus. -/
def gramHomogeneousSystem (modulus : ℕ)
    (rows : List (List ℕ)) : SystemWord :=
  (rows.length,
    (gramComponentRows modulus rows).map fun row =>
      (row.mapIdx fun index entry => (index, entry), 0))

/-- Enumerate every reduced physical coefficient in one row. -/
noncomputable def gramHomogeneousEquationProgram :
    Program (List ℕ) (List (ℕ × ℕ) × ℕ)
      NL_finiteNetworkCyclicGramHomogeneousSystemProgram Equation :=
  (enumerateFramedList N_finiteNetworkCyclicGramHomogeneousSystemProgram).fanout (constant NL_finiteNetworkCyclicGramHomogeneousSystemProgram N_finiteNetworkCyclicGramHomogeneousSystemProgram 0)

/-- The equation program turns a Gram row into a homogeneous equation. -/
@[simp] theorem gramHomogeneousEquationProgram_run
    (row : List ℕ) :
    gramHomogeneousEquationProgram.run row =
      (row.mapIdx fun index entry => (index, entry), 0) := by
  simp [gramHomogeneousEquationProgram]

/-- Source-paid conversion to the unary-dimension sparse Smith
input. The modulus is a fixed program parameter. -/
noncomputable def gramHomogeneousSystemProgram
    (modulus : ℕ) :
    Program (List (List ℕ)) SystemWord
      NLL sizedSystemEncoding := by
  let width : Program _ ℕ NLL unaryNatBitEncoding :=
    framedListLengthUnary NL_finiteNetworkCyclicGramHomogeneousSystemProgram
  let equations : Program _
      (List (List (ℕ × ℕ) × ℕ))
      NLL (listBitEncoding Equation) :=
    (mapFramedList gramHomogeneousEquationProgram).comp
      (gramComponentRowsProgram modulus)
  exact width.fanout equations

/-- The system program computes the homogeneous Gram system. -/
@[simp] theorem gramHomogeneousSystemProgram_run
    (modulus : ℕ) (rows : List (List ℕ)) :
    (gramHomogeneousSystemProgram modulus).run rows =
      gramHomogeneousSystem modulus rows := by
  simp [gramHomogeneousSystemProgram,
    gramHomogeneousSystem]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
