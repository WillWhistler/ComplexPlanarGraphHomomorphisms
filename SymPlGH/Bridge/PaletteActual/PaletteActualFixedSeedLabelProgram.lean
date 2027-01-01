module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedRouteLabelProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPSeedTable

/-!
# Fixed chosen labels for a CSP language seed

The finite language and its actual diagonal seeds are compiler resources.
Choose a standard palette certificate once for each seed, then print its
vertex labels by finite table lookup from the public numeric label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- Compile-time chosen certificate for one of the fixed language seeds. -/
noncomputable def FixedActualCSPSeedResources.chosenSeed
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPSeedResources palette L)
    (label : Fin L.signatureCount) :
    ChosenActualFixedWidthOperator palette (L.arity label) := by
  let cert := Classical.choose (R.seed label).property.2
  exact {
    actual := R.seed label
    certificate := cert
    standard := Classical.choose_spec (R.seed label).property.2 }

/-- Invalid public labels receive the empty default word. -/
noncomputable def FixedActualCSPSeedResources.seedLabelWordsAt
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPSeedResources palette L)
    (key : ℕ) : List (List Bool) :=
  if h : key < L.signatureCount then
    (R.chosenSeed ⟨key, h⟩).labelWords
  else []

/-- Standard TM2 fixed lookup for chosen seed labels. -/
noncomputable def FixedActualCSPSeedResources.seedLabelWordsProgram
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPSeedResources palette L) :
    Program ℕ (List (List Bool)) natBitEncoding
      (listBitEncoding bitstringEncoding) :=
  fixedFiniteValueTableProgram natBitEncoding
    (listBitEncoding bitstringEncoding)
    (List.range L.signatureCount) R.seedLabelWordsAt []

/-- The seed label program writes the label words of each seed. -/
theorem FixedActualCSPSeedResources.seedLabelWordsProgram_run_valid
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPSeedResources palette L)
    (key : ℕ) (hkey : key < L.signatureCount) :
    (R.seedLabelWordsProgram).run key =
      (R.chosenSeed ⟨key, hkey⟩).labelWords := by
  unfold FixedActualCSPSeedResources.seedLabelWordsProgram
  rw [fixedFiniteValueTableProgram_mem
    (hmem := List.mem_range.mpr hkey)]
  simp [FixedActualCSPSeedResources.seedLabelWordsAt, hkey]

end SymPlGH.Bridge
