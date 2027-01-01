module

public import SymPlGH.Evaluation.Symmetric.LabelRegularFibre
public import SymPlGH.Decision.Spaces.Concrete

/-!
# The literal reading of an alphabet

See Lemma 17.16 and Section 17. The generated
maps of a typed alphabet are read in its own category of words (`Obj`): a word is its own object, the
tensor and unit comparisons are identities, and a generated map is itself (`GeneratedReading.literal`).
Every reading of the palette in the pointed cut category is this reading followed by dagger tensor
functors (`GeneratedReading.comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open scoped Matrix Kronecker

namespace GeneratedReading

variable {L : Type} (F : Alphabet L)

/-- **The literal reading** of the generated maps of an alphabet in its category of words. -/
def literal : GeneratedReading (Obj.monoidalDagger F) F where
  w X := ⟨X⟩
  e _ _ := Iso.refl _
  e₀ := Iso.refl _
  e_unitary _ _ := (Obj.monoidalDagger F).adjoint_id _
  e₀_unitary := (Obj.monoidalDagger F).adjoint_id _
  G f := f
  G_add _ _ := rfl
  G_smul _ _ := rfl
  G_one _ := rfl
  G_comp _ _ := rfl
  G_adjoint _ := rfl
  G_tensor f g := by
    erw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
    rfl
  G_assoc X Y Z := by
    erw [Iso.refl_hom, Iso.refl_hom, Iso.refl_inv, Iso.refl_inv, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
    rfl
  G_unitL X := by
    erw [Iso.refl_hom, Iso.refl_hom, MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp]
    rfl
  G_unitR X := by
    erw [Iso.refl_hom, Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl
  G_closed z := by
    erw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
    apply Obj.read_injective
    ext u v
    cases u; cases v
    show z.1 () () = (z.1 () () • (1 : Matrix Unit Unit ℂ)) () ()
    simp
  G_faithful f h := h

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
