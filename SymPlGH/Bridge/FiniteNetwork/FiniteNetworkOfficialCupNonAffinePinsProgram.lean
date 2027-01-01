module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkFixedNonAffineRowsProgram

/-!
# Source-paid non-affine port pins from one cup witness

The fixed shore masks first retain the mass-one rows at non-affine
occurrences. The row-to-pin compiler then prints their ordered-port
labels. The output uses explicit natural-number triple frames.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap

abbrev N_finiteNetworkOfficialCupNonAffinePinsProgram := natBitEncoding
abbrev FiniteNetworkOfficialCupNonAffinePinsProgram.Pin := prodBitEncoding N_finiteNetworkOfficialCupNonAffinePinsProgram (prodBitEncoding N_finiteNetworkOfficialCupNonAffinePinsProgram N_finiteNetworkOfficialCupNonAffinePinsProgram)
open FiniteNetworkOfficialCupNonAffinePinsProgram
abbrev FiniteNetworkOfficialCupNonAffinePinsProgram.Pins := listBitEncoding Pin
abbrev QL_finiteNetworkOfficialCupNonAffinePinsProgram := listBitEncoding ratBitEncoding

/-- The complete source-paid readout of ordered port pins at
fixed-mask non-affine occurrences with mass-one tuple rows. -/
noncomputable def finiteNetworkOfficialCupNonAffinePinsProgram
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P × List ℚ)
      (List (ℕ × (ℕ × ℕ)))
      (prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkOfficialCupNonAffinePinsProgram) Pins :=
  finiteNetworkAffinePortPinsProgram.comp
    (finiteNetworkOfficialCupNonAffineRowsProgram
      P tables leftMask rightMask)

/-- The non-affine pins program computes the port pins of the non-affine rows of the cup witness. -/
@[simp] theorem finiteNetworkOfficialCupNonAffinePinsProgram_run
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P) (witness : List ℚ) :
    (finiteNetworkOfficialCupNonAffinePinsProgram
      P tables leftMask rightMask).run (input, witness) =
      finiteNetworkAffinePortPinsProgram.run
        ((finiteNetworkOfficialCupNonAffineRowsProgram
          P tables leftMask rightMask).run (input, witness)) := by
  simp only [finiteNetworkOfficialCupNonAffinePinsProgram,
    Program.comp_run]

end SymPlGH.Bridge
