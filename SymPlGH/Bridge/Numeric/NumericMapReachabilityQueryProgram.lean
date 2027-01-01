module

public import SymPlGH.Bridge.Numeric.NumericMapReachabilityCorrect
public import SymPlGH.Source.Fixed.FixedPairingCurveParityCoverInvariant
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed Boolean reachability and physical parity-phase queries

The complete numeric successor tables, a starting index, and a target
index are the public input. A standard two-tape program computes the
bounded reachable row and compares the target's first occurrence with
the row length. On the parity double cover of a fixed-pairing gadget,
this Boolean answer is exactly the computed physical phase bit.

The theorem is costed relative to the **supplied complete numeric tables**.
Compiling those tables from an encoded `ShapeCode` and charging that
construction to the original instance remains a separate obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian

abbrev N_numericMapReachabilityQueryProgram := natBitEncoding
abbrev NumericMapReachabilityQueryProgram.Row := listBitEncoding N_numericMapReachabilityQueryProgram
open NumericMapReachabilityQueryProgram
abbrev NumericMapReachabilityQueryProgram.Tables := prodBitEncoding Row Row
abbrev NumericMapReachabilityQueryProgram.ReachInput := prodBitEncoding Tables N_numericMapReachabilityQueryProgram
abbrev NumericMapReachabilityQueryProgram.QueryInput := prodBitEncoding ReachInput N_numericMapReachabilityQueryProgram

/-- Standard polynomial-time membership test for a framed numeric row.
An absent value has first index equal to the row length. -/
noncomputable def numericRowMemberProgram :
    Program (ℕ × List ℕ) Bool
      (prodBitEncoding N_numericMapReachabilityQueryProgram Row) boolBitEncoding := by
  let row : Program _ _ (prodBitEncoding N_numericMapReachabilityQueryProgram Row) Row :=
    projectSecond N_numericMapReachabilityQueryProgram Row
  let first : Program _ _ (prodBitEncoding N_numericMapReachabilityQueryProgram Row) N_numericMapReachabilityQueryProgram :=
    firstIndexFramedList N_numericMapReachabilityQueryProgram
  let length : Program _ _ (prodBitEncoding N_numericMapReachabilityQueryProgram Row) N_numericMapReachabilityQueryProgram :=
    (unaryToBinary.comp (framedListLengthUnary N_numericMapReachabilityQueryProgram)).comp row
  exact lessThan.comp (first.fanout length)

/-- The membership program tests whether the target lies in the row. -/
@[simp] theorem numericRowMemberProgram_run
    (target : ℕ) (row : List ℕ) :
    numericRowMemberProgram.run (target, row) =
      decide (target ∈ row) := by
  simp only [numericRowMemberProgram, Program.comp_run,
    Program.fanout_run, firstIndexFramedList_run,
    projectSecond_run, framedListLengthUnary_run,
    unaryToBinary_run, lessThan_run]
  simp only [List.idxOf_lt_length_iff]

/-- A costed standard-TM2 Boolean reachability query. -/
noncomputable def numericMapReachabilityQueryProgram :
    Program (((List ℕ × List ℕ) × ℕ) × ℕ) Bool
      QueryInput boolBitEncoding := by
  let reachInput : Program _ _ QueryInput ReachInput :=
    projectFirst ReachInput N_numericMapReachabilityQueryProgram
  let target : Program _ _ QueryInput N_numericMapReachabilityQueryProgram :=
    projectSecond ReachInput N_numericMapReachabilityQueryProgram
  let reached : Program _ _ QueryInput Row :=
    numericMapReachabilityProgram.comp reachInput
  exact numericRowMemberProgram.comp
    (target.fanout reached)

/-- The reachability query program decides whether the target is reachable. -/
@[simp] theorem numericMapReachabilityQueryProgram_run
    (tables : List ℕ × List ℕ)
    (start target : ℕ) :
    numericMapReachabilityQueryProgram.run
        ((tables, start), target) =
      decide (target ∈
        numericMapReachabilityProgram.run (tables, start)) := by
  simp [numericMapReachabilityQueryProgram]

end SymPlGH.Bridge
