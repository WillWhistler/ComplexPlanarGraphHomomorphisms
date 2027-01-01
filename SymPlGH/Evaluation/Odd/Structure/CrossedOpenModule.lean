module

public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# The crossed law with the leg open, for a host and legs acting through one module (Lemma 15.17)

Lemma 15.17 (the range of the loop projection is the crossed commutant of the vacuum).

Let an algebra object `B` with product `μ` act on `P` (`act`, a left module: `hm`), and let a host `H` and legs `L`
act on `P` through maps `ιH : H ⟶ B`, `ιL : L ⟶ B`. If the product of the host with the legs cut by `Λ` equals the
passage `M : H ⊗ L ⟶ L ⊗ H` followed by the product of the legs with the host (`hc`, the crossed law of `Λ`), then the
host acting after the legs cut by `Λ` equals the passage followed by the legs acting after the host
(`crossedOpen_of_module`): the crossed law with the leg open, on `P`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B H L P : C}

/-- **The crossed law with the leg open on a module** (Lemma 15.17). -/
theorem crossedOpen_of_module (μ : B ⊗ B ⟶ B) (act : B ⊗ P ⟶ P)
    (hm : (μ ▷ P) ≫ act = (α_ B B P).hom ≫ (B ◁ act) ≫ act) (ιH : H ⟶ B) (ιL : L ⟶ B) (Λ : L ⟶ L)
    (M : H ⊗ L ⟶ L ⊗ H) (hc : (ιH ⊗ₘ (Λ ≫ ιL)) ≫ μ = M ≫ (ιL ⊗ₘ ιH) ≫ μ) :
    (H ◁ ((Λ ▷ P) ≫ (ιL ▷ P) ≫ act)) ≫ (ιH ▷ P) ≫ act =
      (α_ H L P).inv ≫ (M ▷ P) ≫ (α_ L H P).hom ≫ (L ◁ ((ιH ▷ P) ≫ act)) ≫ (ιL ▷ P) ≫ act := by
  have hm' : (B ◁ act) ≫ act = (α_ B B P).inv ≫ (μ ▷ P) ≫ act := by
    rw [hm, Iso.inv_hom_id_assoc]
  have hcP : (((ιH ⊗ₘ (Λ ≫ ιL)) ≫ μ) ▷ P) = ((M ≫ (ιL ⊗ₘ ιH) ≫ μ) ▷ P) := by rw [hc]
  calc (H ◁ ((Λ ▷ P) ≫ (ιL ▷ P) ≫ act)) ≫ (ιH ▷ P) ≫ act
      = (ιH ▷ (L ⊗ P)) ≫ (B ◁ ((Λ ≫ ιL) ▷ P)) ≫ ((B ◁ act) ≫ act) := by
        rw [whisker_exchange_assoc]
        simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (α_ H L P).inv ≫ (((ιH ⊗ₘ (Λ ≫ ιL)) ≫ μ) ▷ P) ≫ act := by
        rw [hm']
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight, Category.assoc]
        monoidal
    _ = (α_ H L P).inv ≫ ((M ≫ (ιL ⊗ₘ ιH) ≫ μ) ▷ P) ≫ act := by rw [hcP]
    _ = (α_ H L P).inv ≫ (M ▷ P) ≫ (α_ L H P).hom ≫ (L ◁ ((ιH ▷ P) ≫ act)) ≫ (ιL ▷ P) ≫ act := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, hm, MonoidalCategory.whiskerLeft_comp]
        rw [whisker_exchange_assoc]
        simp only [MonoidalCategory.tensorHom_def', MonoidalCategory.comp_whiskerRight, Category.assoc]
        monoidal

end SymPlGH.Evaluation.Odd.Structure
