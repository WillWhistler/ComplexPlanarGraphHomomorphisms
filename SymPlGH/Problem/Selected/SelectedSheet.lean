module

public import SymPlGH.Problem.SheetMaskedPublicReduction
public import SymPlGH.Problem.ColourSubsetMeasure

/-!
# The physical core on a selected sheet

The masked support block is exactly the restriction of the
unmodified interaction to the same original colours. A colour on
another sheet witnesses strict descent in the public measure.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open SymPlGH.GHStatement
open scoped Classical

variable {q : ℕ} {S : Type} (P : Presentation q) (sheet : Fin q → S) (root : Fin q)

/-- The colours of the selected sheet: the support block of the component of the root in the masked
    support. -/
def sheetColours : Finset (Fin q) :=
  supportBlockFinset (maskedPresentation P sheet) ((maskSupport P sheet).connectedComponentMk root)

/-- For a zero-free interaction, a colour lies in the sheet of the root exactly when it has the
    root's sheet label. -/
theorem mem_sheetColours (live : ∀ i j, P.interaction.table i j ≠ 0) (i : Fin q) :
    i ∈ sheetColours P sheet root ↔ sheet i = sheet root :=
  (mem_supportBlockFinset (maskedPresentation P sheet)
    ((maskSupport P sheet).connectedComponentMk root) i).trans (maskedComponent_eq_sheet P sheet live root i)

/-- The presentation restricted to the colours of the selected sheet. -/
def selectedSheet : Presentation (Fintype.card (SubsetColour q (sheetColours P sheet root))) :=
  P.restrictToFinset (sheetColours P sheet root)

/-- Restricting the masked presentation to the sheet colours gives the selected sheet. -/
theorem maskedSheet_eq_selectedSheet (live : ∀ i j, P.interaction.table i j ≠ 0) :
    (maskedPresentation P sheet).restrictToFinset (sheetColours P sheet root) =
      selectedSheet P sheet root := by
  let D := sheetColours P sheet root
  let Q := maskedPresentation P sheet
  have agree : (Q.restrictToFinset D).interaction = (P.restrictToFinset D).interaction := by
    apply SymmetricInteraction.ext_table
    intro x y
    have xs := (mem_sheetColours P sheet root live (subsetColourEmbedding D x)).mp
      (subsetIndexEquiv D x).property
    have ys := (mem_sheetColours P sheet root live (subsetColourEmbedding D y)).mp
      (subsetIndexEquiv D y).property
    simp only [Presentation.restrictToFinset_table, Q, maskedPresentation, maskedInteraction,
      ite_eq_left (xs.trans ys.symm)]
    rfl
  change (⟨P.field, (Q.restrictToFinset D).interaction⟩ : Presentation _) =
    ⟨P.field, (P.restrictToFinset D).interaction⟩
  rw [agree]

/-- A finite query from the selected sheet to the original presentation, when all table entries are
    nonzero. -/
def selectedSheetToOriginalFiniteQuery
    (live : ∀ i j, P.interaction.table i j ≠ 0)
    (query : PublicFiniteQuery (maskedPresentation P sheet) P) :
    PublicFiniteQuery (selectedSheet P sheet root) P := by
  rw [← maskedSheet_eq_selectedSheet P sheet root live]
  exact maskedSheetToOriginalFiniteQuery P sheet query root

end SymPlGH.SheetSelector
