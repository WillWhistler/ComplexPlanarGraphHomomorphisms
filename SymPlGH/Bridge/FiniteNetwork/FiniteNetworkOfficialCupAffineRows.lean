module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupAffineFrame
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Mass-one physical rows for the affine stage

The direct cup witness produces a complete row-flag frame. An
order-preserving framed-list filter retains its mass-one rows, with
the official input available to the subsequent affine assembler.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap

abbrev N_finiteNetworkOfficialCupAffineRows := natBitEncoding
abbrev FiniteNetworkOfficialCupAffineRows.LN := listBitEncoding N_finiteNetworkOfficialCupAffineRows
open FiniteNetworkOfficialCupAffineRows
abbrev Row_finiteNetworkOfficialCupAffineRows := prodBitEncoding N_finiteNetworkOfficialCupAffineRows LN
abbrev Rows_finiteNetworkOfficialCupAffineRows := listBitEncoding Row_finiteNetworkOfficialCupAffineRows
abbrev FiniteNetworkOfficialCupAffineRows.TaggedRow := prodBitEncoding Row_finiteNetworkOfficialCupAffineRows boolBitEncoding
abbrev FiniteNetworkOfficialCupAffineRows.Flags := listBitEncoding TaggedRow
abbrev QL_finiteNetworkOfficialCupAffineRows := listBitEncoding ratBitEncoding

/-- Keep exactly the rows with a true unit-mass flag. -/
noncomputable def finiteNetworkMassOneRowsProgram :
    Program (List ((ℕ × List ℕ) × Bool)) (List (ℕ × List ℕ))
      Flags Rows_finiteNetworkOfficialCupAffineRows :=
  (mapFramedList (projectFirst Row_finiteNetworkOfficialCupAffineRows boolBitEncoding)).comp
    (filterFramedList (projectSecond Row_finiteNetworkOfficialCupAffineRows boolBitEncoding))

/-- The mass-one rows program keeps the rows flagged with mass one. -/
@[simp] theorem finiteNetworkMassOneRowsProgram_run
    (flags : List ((ℕ × List ℕ) × Bool)) :
    finiteNetworkMassOneRowsProgram.run flags =
      (flags.filter fun entry => entry.2).map Prod.fst := by
  simp only [finiteNetworkMassOneRowsProgram, Program.comp_run,
    mapFramedList_run, filterFramedList_run]
  change (flags.filter fun entry => entry.2).map Prod.fst = _
  rfl

/-- Compile the official input and rational witness into an ordered
list of physical mass-one rows. The complete input word pays for the
raw tuple rows, rational comparisons, and returned row list. -/
noncomputable def finiteNetworkOfficialCupAffineRowsProgram
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) :
    Program (PlaneInput P × List ℚ)
      (PlaneInput P × List (ℕ × List ℕ))
      (prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkOfficialCupAffineRows)
      (prodBitEncoding (planeInputBitEncoding P) Rows_finiteNetworkOfficialCupAffineRows) :=
  (Program.identity (planeInputBitEncoding P)).parallel
    finiteNetworkMassOneRowsProgram |>.comp
      (finiteNetworkOfficialCupAffineFrameProgram P tables)

/-- The affine rows program computes the mass-one rows of the cup witness. -/
@[simp] theorem finiteNetworkOfficialCupAffineRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (input : PlaneInput P) (witness : List ℚ) :
    (finiteNetworkOfficialCupAffineRowsProgram P tables).run
      (input, witness) =
    (input, finiteNetworkMassOneRowsProgram.run
      ((finiteNetworkOfficialCupAffineFrameProgram P tables).run
        (input, witness)).2) := by
  simp [finiteNetworkOfficialCupAffineRowsProgram]

/-- Assemble a concrete system word from the retained official input
and its mass-one physical rows. The supplied assembler uses only
finite row data; the rational witness is processed by the checked
source-paid compiler above. -/
noncomputable def finiteNetworkOfficialCupAffineSystemWriterProgram
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    {SystemWord : Type} (systemEncoding : BitEncoding SystemWord)
    (assembler : Program
      (PlaneInput P × List (ℕ × List ℕ)) SystemWord
      (prodBitEncoding (planeInputBitEncoding P) Rows_finiteNetworkOfficialCupAffineRows)
      systemEncoding) :
    Program (PlaneInput P × List ℚ) SystemWord
      (prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkOfficialCupAffineRows)
      systemEncoding :=
  assembler.comp (finiteNetworkOfficialCupAffineRowsProgram P tables)

/-- The affine system writer assembles the affine system of the input. -/
@[simp] theorem finiteNetworkOfficialCupAffineSystemWriterProgram_run
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    {SystemWord : Type} (systemEncoding : BitEncoding SystemWord)
    (assembler : Program
      (PlaneInput P × List (ℕ × List ℕ)) SystemWord
      (prodBitEncoding (planeInputBitEncoding P) Rows_finiteNetworkOfficialCupAffineRows)
      systemEncoding)
    (input : PlaneInput P) (witness : List ℚ) :
    (finiteNetworkOfficialCupAffineSystemWriterProgram P tables
      systemEncoding assembler).run (input, witness) =
      assembler.run ((finiteNetworkOfficialCupAffineRowsProgram P tables).run
        (input, witness)) := rfl

end SymPlGH.Bridge
