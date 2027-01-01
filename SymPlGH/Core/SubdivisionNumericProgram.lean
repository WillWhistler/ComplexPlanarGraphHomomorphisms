module

public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.TM2.NatShift
public import SymPlGH.Core.AppendDartPhase
public import SymPlGH.Source.BipartiteDegreeTwoCompression
public import SymPlGH.Bridge.Challenge.ChallengeSystem
public import SymPlGH.Statement.RawCodeSizeUpper
public import SymPlGH.Core.PortOrder

/-!
# Uniform numeric writer for hyperbolic subdivision

The source parser supplies an explicit edge-sort row and the proof-free
numeric source skeleton. This module writes the doubled left rows and
the ordered pairing row for every edge. Variance profiles are fixed by
the finite source palette; the machine is total on malformed rows.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} {Γ : Grading d} {K : Type} [CommRing K]

abbrev SubdivisionNumericProgram.N := natBitEncoding
open SubdivisionNumericProgram

abbrev SubdivisionNumericProgram.R := numericRowBitEncoding
/-- Source edge number and fixed sort label determine one ordered
right-shore hyperbolic pairing row. -/
def numericPairingRow (entry : ℕ × ℕ) : NumericRow :=
  (entry.2, [2 * entry.1, 2 * entry.1 + 1])

/-- The program writing the numeric pairing row of an index and a label. -/
noncomputable def numericPairingRowProgram :
    Program (ℕ × ℕ) NumericRow
      (prodBitEncoding N N) R := by
  let index := projectFirst N N
  let label := projectSecond N N
  let positive := TM2NatShift.doubleProgram.comp index
  let negative := TM2NatShift.doubleAddOneProgram.comp index
  let ports := (appendFramedList N).comp
    (((singletonFramedList N).comp positive).fanout
      ((singletonFramedList N).comp negative))
  exact label.fanout ports

/-- `numericPairingRowProgram` computes `numericPairingRow`. -/
@[simp] theorem numericPairingRowProgram_run (entry : ℕ × ℕ) :
    numericPairingRowProgram.run entry =
      numericPairingRow entry := by
  rcases entry with ⟨index, sort⟩
  simp [numericPairingRowProgram, numericPairingRow,
    TM2NatShift.doubleProgram,
    TM2NatShift.doubleAddOneProgram]

end SymPlGH.Statement
