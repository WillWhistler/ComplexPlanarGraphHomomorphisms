module

public import SymPlGH.Statement.PositiveMomentCountRecoveryProgram
public import SymPlGH.Statement.RationalScalarRetractionProgram
public import SymPlGH.Complexity.Structured.IntegerToRational
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Core.Finite.FinitePowerSums
public import SymPlGH.Core.Finite.FiniteLagrangePowerRecovery

/-!
# Variable-size rational positive-moment recovery

The costed Lagrange machinery for fixed presented fields is instantiated
at the rational field. The public nodes are signed integers; moments and
recovered fibers are canonical rationals. Every list operation is a
standard-TM2 structured Program, and the list length is unbounded.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators Matrix

/-- A one-coordinate rational presentation used only for scalar
arithmetic. Its empty palette has no role in the interpolation result. -/
noncomputable abbrev rationalVandermondePresentation : Presentation 0 where
  K := ℚ
  field := inferInstance
  algebra := inferInstance
  dimension := 1
  coordinates := (LinearEquiv.piUnique ℚ (fun _ : Fin 1 => ℚ)).symm
  intoQbar := algebraMap ℚ Qbar
  palette := { left := [], right := [] }

noncomputable abbrev GraphMatrixVariableRationalVandermonde.P := rationalVandermondePresentation
open GraphMatrixVariableRationalVandermonde
abbrev GraphMatrixVariableRationalVandermonde.I := intBitEncoding
abbrev GraphMatrixVariableRationalVandermonde.Q := ratBitEncoding
abbrev GraphMatrixVariableRationalVandermonde.IL := listBitEncoding I
abbrev GraphMatrixVariableRationalVandermonde.QL := listBitEncoding Q

/-- Canonical public input encoding for signed integer nodes and
rational positive-moment values. -/
abbrev rationalPositiveMomentInputEncoding :
    BitEncoding (List ℤ × List ℚ) :=
  prodBitEncoding
    (listBitEncoding intBitEncoding)
    (listBitEncoding ratBitEncoding)

/-- Rational input and output with variable-length candidate and moment
rows. This arithmetic core is independent of integer-node coercion. -/
noncomputable def rationalPositiveMomentCoreProgram :
    Program (List ℚ × List ℚ) (List ℚ)
      (prodBitEncoding QL QL) QL := by
  let toField : Program (List ℚ) (List P.K)
      QL (listBitEncoding P.bitEncoding) :=
    mapFramedList P.rationalScalarProgram
  let nodes := toField.comp (projectFirst QL QL)
  let moments := toField.comp (projectSecond QL QL)
  exact (mapFramedList P.rationalRetractionProgram).comp
    (P.positiveMomentCountRecoveryProgram.comp
      (nodes.fanout moments))

/-- The core program applies positive moment count recovery to the nodes and moments. -/
@[simp] theorem rationalPositiveMomentCoreProgram_run
    (nodes moments : List ℚ) :
    rationalPositiveMomentCoreProgram.run (nodes, moments) =
      P.positiveMomentCountRecoveryProgram.run (nodes, moments) := by
  change
    (P.positiveMomentCountRecoveryProgram.run
      (nodes.map P.rationalScalarProgram.run,
       moments.map P.rationalScalarProgram.run)).map
        P.rationalRetractionProgram.run = _
  have hscalar (xs : List ℚ) :
      xs.map P.rationalScalarProgram.run = xs := by
    induction xs with
    | nil => rfl
    | cons value values ih => simp [ih]
  have hret (xs : List ℚ) :
      xs.map P.rationalRetractionProgram.run = xs := by
    induction xs with
    | nil => rfl
    | cons value values ih => simp [ih]
  rw [hscalar nodes, hscalar moments]
  exact hret _

/-- Exact variable-length rational recovery from signed integer nodes
and a rational moment row. On malformed or short rows the total
underlying Lagrange program uses its documented zero convention. -/
noncomputable def rationalPositiveMomentRecoveryProgram :
    Program (List ℤ × List ℚ) (List ℚ)
      rationalPositiveMomentInputEncoding QL :=
  rationalPositiveMomentCoreProgram.comp
    ((mapFramedList integerToRational).mapFirst QL)

/-- The rational recovery program applies positive moment count recovery. -/
@[simp] theorem rationalPositiveMomentRecoveryProgram_run
    (nodes : List ℤ) (moments : List ℚ) :
    rationalPositiveMomentRecoveryProgram.run (nodes, moments) =
      P.positiveMomentCountRecoveryProgram.run
        (List.map (fun node : ℤ => (node : ℚ)) nodes, moments) := by
  simp only [rationalPositiveMomentRecoveryProgram,
    Program.comp_run, Program.mapFirst_run,
    mapFramedList_run,
    rationalPositiveMomentCoreProgram_run]
  have hcast : nodes.map integerToRational.run =
      List.map (fun node : ℤ => (node : ℚ)) nodes := by
    induction nodes with
    | nil => rfl
    | cons node nodes ih => simp [ih]
  rw [hcast]

/-- Integer oracle responses can be converted to canonical rationals
without changing their mathematical values. -/
noncomputable def integerPositiveMomentRecoveryProgram :
    Program (List ℤ × List ℤ) (List ℚ)
      (prodBitEncoding IL IL) QL :=
  rationalPositiveMomentRecoveryProgram.comp
    ((mapFramedList integerToRational).mapSecond IL)

/-- The integer recovery program applies the rational recovery program. -/
@[simp] theorem integerPositiveMomentRecoveryProgram_run
    (nodes moments : List ℤ) :
    integerPositiveMomentRecoveryProgram.run (nodes, moments) =
      rationalPositiveMomentRecoveryProgram.run
        (nodes, List.map (fun value : ℤ => (value : ℚ)) moments) := by
  simp only [integerPositiveMomentRecoveryProgram,
    Program.comp_run, Program.mapSecond_run, mapFramedList_run]
  have hcast : moments.map integerToRational.run =
      List.map (fun value : ℤ => (value : ℚ)) moments := by
    induction moments with
    | nil => rfl
    | cons value values ih => simp [ih]
  rw [hcast]

end SymPlGH.Problem
