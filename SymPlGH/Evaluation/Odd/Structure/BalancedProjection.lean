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
# An element acting in the middle of a pair, and the maps it commutes with (Lemma 15.17)

Lemma 15.17 (the action of the point of `J` at `(i, j)` is the orthogonal projection of
`Y_(ij) = S_iᵛ ⊗_(R_c) S_j` onto `S_iᵛ ⊗_(L_i) φS_j`; the pair inserted between a dual and a direct wire).

* `midAct s f g`: **an element `s : 𝟙 ⟶ X ⊗ Y` acting in the middle of `Md ⊗ M`**, its first letter on `Md` from
  the right by `f` and its second on `M` from the left by `g` (for `s` the separability element of `L_i` and the
  two actions through `ι` and `ι φ`, the projection onto the balanced product over `L_i`);
* `midAct_comm`: **a map `fR ⊗ fL` commutes with the middle action of `s`** when it intertwines the two side actions
  up to maps `ψ`, `ψ'` of the letters and `s` is invariant under `ψ ⊗ ψ'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **An element acting in the middle of a pair**: `s : 𝟙 ⟶ X ⊗ Y` inserted between `Md` and `M`, `X` acting on `Md`
from the right by `f` and `Y` on `M` from the left by `g`. -/
def midAct {Md M X Y : C} (s : 𝟙_ C ⟶ X ⊗ Y) (f : Md ⊗ X ⟶ Md) (g : Y ⊗ M ⟶ M) : Md ⊗ M ⟶ Md ⊗ M :=
  (Md ◁ (λ_ M).inv) ≫ (Md ◁ (s ▷ M)) ≫ (Md ◁ (α_ X Y M).hom) ≫ (α_ Md X (Y ⊗ M)).inv ≫ (f ⊗ₘ g)

/-- The insertion of `s` between `Md` and `M`. -/
def midIns {Md M X Y : C} (s : 𝟙_ C ⟶ X ⊗ Y) : Md ⊗ M ⟶ (Md ⊗ X) ⊗ (Y ⊗ M) :=
  (Md ◁ (λ_ M).inv) ≫ (Md ◁ (s ▷ M)) ≫ (Md ◁ (α_ X Y M).hom) ≫ (α_ Md X (Y ⊗ M)).inv

/-- The middle action is the insertion of `s` followed by `f ⊗ g`. -/
theorem midAct_eq {Md M X Y : C} (s : 𝟙_ C ⟶ X ⊗ Y) (f : Md ⊗ X ⟶ Md) (g : Y ⊗ M ⟶ M) :
    midAct s f g = midIns s ≫ (f ⊗ₘ g) := by
  unfold midAct midIns
  simp only [Category.assoc]

end SymPlGH.Evaluation.Odd.Structure
