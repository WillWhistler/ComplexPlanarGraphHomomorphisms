module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupAffineRows
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialTupleCandidateProgram
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Ordered port pins from selected physical tuple rows

The affine-system construction reads labels on the wires incident to
the selected non-affine tuples. This module prints every ordered-port
pin from a supplied row list. Its official specialization takes the
mass-one rows of a cup witness. A palette-specific non-affine filter
can feed the same row-to-pin compiler.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap

abbrev N_finiteNetworkAffinePortPinsProgram := natBitEncoding
abbrev Row_finiteNetworkAffinePortPinsProgram := prodBitEncoding N_finiteNetworkAffinePortPinsProgram (listBitEncoding N_finiteNetworkAffinePortPinsProgram)
abbrev Rows_finiteNetworkAffinePortPinsProgram := listBitEncoding Row_finiteNetworkAffinePortPinsProgram
abbrev FiniteNetworkAffinePortPinsProgram.Pin := prodBitEncoding N_finiteNetworkAffinePortPinsProgram (prodBitEncoding N_finiteNetworkAffinePortPinsProgram N_finiteNetworkAffinePortPinsProgram)
open FiniteNetworkAffinePortPinsProgram
abbrev FiniteNetworkAffinePortPinsProgram.Pins := listBitEncoding Pin
abbrev QL_finiteNetworkAffinePortPinsProgram := listBitEncoding ratBitEncoding

/-- Print every numbered port pin from a list of physical occurrence
tuples, preserving row and port order. -/
noncomputable def finiteNetworkAffinePortPinsProgram :
    Program (List (ℕ × List ℕ)) (List (ℕ × (ℕ × ℕ)))
      Rows_finiteNetworkAffinePortPinsProgram Pins :=
  (flattenFramedList Pin).comp
    (mapFramedList rawTupleCandidatePinsProgram)

/-- The port pins program lists, for each selected row, its vertex together with each port index
    and label. -/
@[simp] theorem finiteNetworkAffinePortPinsProgram_run
    (rows : List (ℕ × List ℕ)) :
    finiteNetworkAffinePortPinsProgram.run rows =
      rows.flatMap (fun row =>
        row.2.mapIdx fun port label =>
          (row.1, (port, label))) := by
  change (rows.map rawTupleCandidatePinsProgram.run).flatten =
    (rows.map (fun row => row.2.mapIdx fun port label =>
      (row.1, (port, label)))).flatten
  apply congrArg List.flatten
  apply List.map_congr_left
  intro row _
  rcases row with ⟨vertex, tuple⟩
  exact rawTupleCandidatePinsProgram_run vertex tuple

/-- Print pins from all mass-one physical rows of the official fixed
palette and supplied rational cup witness. The program is total on
malformed witnesses. -/
noncomputable def finiteNetworkOfficialCupMassOnePinsProgram
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) :
    Program (PlaneInput P × List ℚ) (List (ℕ × (ℕ × ℕ)))
      (prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkAffinePortPinsProgram) Pins :=
  finiteNetworkAffinePortPinsProgram.comp
    ((projectSecond (planeInputBitEncoding P) Rows_finiteNetworkAffinePortPinsProgram).comp
      (finiteNetworkOfficialCupAffineRowsProgram P tables))

/-- The cup mass-one pins program computes the port pins. -/
@[simp] theorem finiteNetworkOfficialCupMassOnePinsProgram_run
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (input : PlaneInput P) (witness : List ℚ) :
    (finiteNetworkOfficialCupMassOnePinsProgram P tables).run
        (input, witness) =
      finiteNetworkAffinePortPinsProgram.run
        ((finiteNetworkOfficialCupAffineRowsProgram P tables).run
          (input, witness)).2 := by
  simp [finiteNetworkOfficialCupMassOnePinsProgram]

end SymPlGH.Bridge
