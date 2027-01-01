module

public import SymPlGH.Decision.Bounded.Interval
public import SymPlGH.Decision.Spaces.Words.Encode

/-!
# Decompositions on right-nested words

See Section 44. The coherence isomorphisms `normI` of a word onto the right-nested word of its letters are unitary
(`normI_adjoint`). Composing every block of a decomposition with them gives a decomposition on right-nested
words (`Decompositions.normal`), again isometric (`Decompositions.normal_isometric`), with the same
targets, letters and number of blocks.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces.Fibres

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} (d : MonoidalDagger C)

/-- The adjoint of a tensor product of maps is the tensor product of the adjoints. -/
theorem adjoint_tensorHom_of {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') : d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft]
  exact (MonoidalCategory.tensorHom_def' _ _).symm

/-- The identification `appC` of appended letter lists is unitary. -/
theorem appC_adjoint : ∀ l₁ l₂ : List Λ, d.adjoint (appC D l₁ l₂).hom = (appC D l₁ l₂).inv
  | [], _ => d.adjoint_leftUnitor _
  | [_], [] => d.adjoint_rightUnitor _
  | [_], _ :: _ => d.adjoint_id _
  | a :: b :: l₁, l₂ => by
    show d.adjoint ((α_ _ _ _).hom ≫ D a ◁ (appC D (b :: l₁) l₂).hom) =
      D a ◁ (appC D (b :: l₁) l₂).inv ≫ (α_ _ _ _).inv
    rw [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_associator, appC_adjoint (b :: l₁) l₂]

/-- **The coherence isomorphism onto the right-nested word is unitary.** -/
theorem normI_adjoint : ∀ W : Word Λ, d.adjoint (normI D W).hom = (normI D W).inv
  | .empty => d.adjoint_id _
  | .letter _ => d.adjoint_id _
  | .tensor U V => by
    show d.adjoint (((normI D U).hom ⊗ₘ (normI D V).hom) ≫ (appC D (wlistL U) (wlistL V)).hom) =
      (appC D (wlistL U) (wlistL V)).inv ≫ ((normI D U).inv ⊗ₘ (normI D V).inv)
    rw [d.adjoint_comp, adjoint_tensorHom_of, normI_adjoint U, normI_adjoint V, appC_adjoint]

/-- The blocks of a decomposition moved onto right-nested words. -/
def _root_.SymPlGH.Decision.Spaces.Words.Decompositions.normal (E : Decompositions κ Λ R D) : Decompositions κ Λ R D :=
  ⟨fun i l => (E.blocks i l).map fun x =>
    ⟨x.1, canonL (wlistL x.2.1), x.2.2 ≫ rem R x.1 ◁ (normI D x.2.1).hom⟩⟩

variable {d}

/-- **Decompositions on right-nested words are isometric.** -/
theorem _root_.SymPlGH.Decision.Spaces.Words.Decompositions.normal_isometric {E : Decompositions κ Λ R D} (hE : E.Isometric d) :
    E.normal.Isometric d := by
  intro i l
  unfold IsIsometryList Decompositions.normal
  rw [List.map_map]
  refine Eq.trans ?_ (hE i l)
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, d.adjoint_comp, d.adjoint_whiskerLeft, normI_adjoint, Category.assoc]
  rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- Putting the blocks of a decomposition on right-nested words keeps the number of blocks at each
    pair. -/
theorem _root_.SymPlGH.Decision.Spaces.Words.Decompositions.length_normal (E : Decompositions κ Λ R D) (i : Option κ) (l : κ) :
    (E.normal.blocks i l).length = (E.blocks i l).length := List.length_map _

/-- Every block of the normalized decomposition comes from a block of the original one. -/
theorem _root_.SymPlGH.Decision.Spaces.Words.Decompositions.mem_normal {E : Decompositions κ Λ R D} {i : Option κ} {l : κ}
    {x : Block R D (rem R i ⊗ gl R D (.inr l))} (hx : x ∈ E.normal.blocks i l) :
    ∃ y ∈ E.blocks i l, x.1 = y.1 ∧ x.2.1 = canonL (wlistL y.2.1) := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact ⟨y, hy, rfl, rfl⟩

/-- Every block of the normalized decomposition comes from a block of the original one whose word
    has the same letters and the same length. -/
theorem _root_.SymPlGH.Decision.Spaces.Words.Decompositions.wlen_normal {E : Decompositions κ Λ R D} {i : Option κ} {l : κ}
    {x : Block R D (rem R i ⊗ gl R D (.inr l))} (hx : x ∈ E.normal.blocks i l) :
    ∃ y ∈ E.blocks i l, x.2.1 = canonL (wlistL y.2.1) ∧ wlen x.2.1 = wlen y.2.1 := by
  obtain ⟨y, hy, -, e⟩ := E.mem_normal hx
  exact ⟨y, hy, e, by rw [e, wlen_canonL, length_wlistL]⟩

end SymPlGH.Decision.Bounded
