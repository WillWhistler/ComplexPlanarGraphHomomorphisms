module

public import SymPlGH.Bridge.Palette.PaletteLabelTableSemantics

/-!
# A literal label table for included palettes

Each fixed source row chooses one exact target index. The numeric
label list is a fixed constant in the relabelling program, even
when more than one target label denotes the same signature.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge

open SymPlGH.Statement

def includedIndex {F : Type} {d : ℕ} (source target : List (SymPlGH.Statement.Signature F d))
    (inside : ∀ row ∈ source, row ∈ target) (i : Fin source.length) : Fin target.length :=
  Classical.choose (List.mem_iff_get.mp (inside _ (List.get_mem source i)))

def includedImages {F : Type} {d : ℕ} (source target : List (SymPlGH.Statement.Signature F d))
    (inside : ∀ row ∈ source, row ∈ target) : List ℕ :=
  List.ofFn fun i => (includedIndex source target inside i).val

theorem includedImages_correct {F : Type} {d : ℕ} (source target : List (SymPlGH.Statement.Signature F d))
    (inside : ∀ row ∈ source, row ∈ target) (i : Fin source.length) :
    ∃ h : numericImage (includedImages source target inside) i.val < target.length,
      target.get ⟨numericImage (includedImages source target inside) i.val,h⟩ = source.get i := by
  have image : numericImage (includedImages source target inside) i.val =
      (includedIndex source target inside i).val := by
    unfold numericImage includedImages
    rw [List.getElem?_eq_getElem (by simp)]
    simp
  refine ⟨image.symm ▸ (includedIndex source target inside i).isLt,?_⟩
  have same : (⟨numericImage (includedImages source target inside) i.val,
      image.symm ▸ (includedIndex source target inside i).isLt⟩ : Fin target.length) =
      includedIndex source target inside i := Fin.ext image
  rw [same]
  exact Classical.choose_spec (List.mem_iff_get.mp (inside _ (List.get_mem source i)))

/-- Build a certified fixed label table from exact signature inclusion
on both shores. -/
def PaletteLabelTable.ofInclusion {F : Type} {d : ℕ} (source target : Palette F d)
    (left : ∀ row ∈ source.left, row ∈ target.left)
    (right : ∀ row ∈ source.right, row ∈ target.right) : PaletteLabelTable source target where
  leftImages := includedImages source.left target.left left
  rightImages := includedImages source.right target.right right
  leftCorrect := includedImages_correct source.left target.left left
  rightCorrect := includedImages_correct source.right target.right right

end SymPlGH.Bridge
