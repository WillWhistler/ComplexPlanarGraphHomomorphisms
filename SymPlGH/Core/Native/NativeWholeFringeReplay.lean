module

public import SymPlGH.Core.FixedReferenceRead
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Batteries.Linter.Simp
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.TypeStar

/-!
# Replay through a whole old word

The whole coevaluation supplies the old input of the second fringe.
Its other leg caps the output old word of the first passage.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

open CategoryTheory MonoidalCategory ExactPairing FixedReference

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Close the output old word of the passage using the
left-hand leg of the supplied whole coevaluation. -/
def replayFringe {U W Wd L : C} [ExactPairing W Wd]
    (F : U ⟶ L) (p : L ⊗ W ⟶ W ⊗ L) : Wd ⊗ (U ⊗ W) ⟶ L :=
  (tensorLeftHomEquiv (U ⊗ W) W Wd L).symm ((F ▷ W) ≫ p)

/-- Replay uses each original fringe once and the exact opposite
passage equation of the second fringe. -/
theorem replayFringe_eq {U W Wd L R : C} [ExactPairing W Wd]
    (F : U ⟶ L) (G : W ⟶ R) (p : L ⊗ W ⟶ W ⊗ L) (s : L ⊗ R ⟶ R ⊗ L)
    (opposite : (L ◁ G) ≫ s = p ≫ (G ▷ L)) :
    (F ⊗ₘ G) ≫ s =
      feed (η_ W Wd) (U ⊗ W) ≫ (α_ W Wd (U ⊗ W)).hom ≫ (G ⊗ₘ replayFringe F p) := by
  rw [tensorHom_def, Category.assoc, opposite]
  symm
  calc
    _ = (tensorLeftHomEquiv (U ⊗ W) W Wd L (replayFringe F p)) ≫ (G ▷ L) := by
      dsimp [tensorLeftHomEquiv, feed]
      rw [tensorHom_def']
      monoidal
    _ = _ := by rw [replayFringe, Equiv.apply_symm_apply, Category.assoc]

end SymPlGH.NativeOwner
