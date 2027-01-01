module

public import SymPlGH.Hardness.Sorted.CyclesAccess
public import SymPlGH.Bridge.Palette.PaletteLabelTableProgram
public import SymPlGH.Statement.RawCodeLabelRenamingValue

/-!
# Access of a sub-palette

Lemma 27.12 (base access is used for every finite palette of
base tensors). A plane Holant palette each of whose signatures occurs, on
its own shore, in a palette with access to the host has access as well:
the plane input is rewritten row by row through a finite label table
(the drawing and the ports are unchanged), and its value is unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Reduction.Exact
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- The label table of a sub-palette: each source signature is sent to one
of its occurrences in the target. -/
def subPaletteTable {K : Type} (source target : Palette K d)
    (hl : ∀ σ ∈ source.left, σ ∈ target.left) (hr : ∀ σ ∈ source.right, σ ∈ target.right) :
    PaletteLabelTable source target where
  leftImages := List.ofFn fun i : Fin source.left.length =>
    (Classical.choose (List.mem_iff_get.mp (hl _ (List.get_mem source.left i)))).val
  rightImages := List.ofFn fun i : Fin source.right.length =>
    (Classical.choose (List.mem_iff_get.mp (hr _ (List.get_mem source.right i)))).val
  leftCorrect i := by
    have hs := Classical.choose_spec (List.mem_iff_get.mp (hl _ (List.get_mem source.left i)))
    have read : numericImage (List.ofFn fun i : Fin source.left.length =>
        (Classical.choose (List.mem_iff_get.mp (hl _ (List.get_mem source.left i)))).val) i.val =
        (Classical.choose (List.mem_iff_get.mp (hl _ (List.get_mem source.left i)))).val := by
      simp [numericImage]
    refine ⟨read ▸ (Classical.choose (List.mem_iff_get.mp (hl _ (List.get_mem source.left i)))).isLt,
      ?_⟩
    simp only [read]
    exact hs
  rightCorrect i := by
    have hs := Classical.choose_spec (List.mem_iff_get.mp (hr _ (List.get_mem source.right i)))
    have read : numericImage (List.ofFn fun i : Fin source.right.length =>
        (Classical.choose (List.mem_iff_get.mp (hr _ (List.get_mem source.right i)))).val) i.val =
        (Classical.choose (List.mem_iff_get.mp (hr _ (List.get_mem source.right i)))).val := by
      simp [numericImage]
    refine ⟨read ▸ (Classical.choose (List.mem_iff_get.mp (hr _ (List.get_mem source.right i)))).isLt,
      ?_⟩
    simp only [read]
    exact hs

/-- **Access of a sub-palette.** If every left signature of `sub` is a left
signature of `pal` and every right signature of `sub` a right signature of
`pal`, access of `pal` gives access of `sub`. -/
theorem atomPaletteAccess_of_subPalette {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (F : PlanarCounting.Statement.ExactFieldPresentation) (pal sub : Palette F.K d)
    (hl : ∀ σ ∈ sub.left, σ ∈ pal.left) (hr : ∀ σ ∈ sub.right, σ ∈ pal.right)
    (access : AtomPaletteAccess host (exactPresentation F pal)) :
    AtomPaletteAccess host (exactPresentation F sub) := by
  obtain ⟨query⟩ := access
  let S := exactPresentation F sub
  let pal' : Palette S.K d := pal
  let table : PaletteLabelTable S.palette pal' := subPaletteTable sub pal hl hr
  let step : ProgramRecovery (planeInputBitEncoding S) (planeInputBitEncoding (S.withPalette pal'))
      (valueBitEncoding S) (valueBitEncoding S) (planarHolantTarget S)
      (planarHolantTarget (S.withPalette pal')) :=
    { transformProgram := paletteLabelOfficialProgram S pal' table
      recoverProgram := projectSecond (planeInputBitEncoding S) (valueBitEncoding S)
      correct := fun input => by
        rw [projectSecond_run]
        exact table.mapPlaneInput_value S pal' input }
  exact ⟨query.comp (step.toStructuredFiniteQuery 0)⟩

end SymPlGH.Hardness.Sorted.Cycles
