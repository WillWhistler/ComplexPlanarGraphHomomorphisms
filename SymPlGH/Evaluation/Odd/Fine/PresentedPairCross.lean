module

public import SymPlGH.Evaluation.Odd.Fine.PresentedPassages

/-!
# The crossing of a pair through a pair read by padded presentations (Lemma 15.17)

See Lemma 15.17.

* `readsL₂_pairCross`: the cable of two passages of a pair through one letter, `(C C) (C C) → (C C) (C C)`, is read
  as the cable of the readings of the passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

/-- **The crossing of a pair through a pair is read** as the cable of two readings of the passage of the pair through
one letter. -/
theorem readsL₂_pairCross {Cc : C} {PC : PaddingPresentations κ M H Cc}
    {pair3 : (Cc ⊗ Cc) ⊗ Cc ⟶ Cc ⊗ (Cc ⊗ Cc)} {Ψ : (PC.Xo ⊗ PC.Xo) ⊗ PC.Xo ⟶ PC.Xo ⊗ (PC.Xo ⊗ PC.Xo)}
    (h₃ : ReadsL₂ (tensor (tensor PC PC) PC) (tensor PC (tensor PC PC)) pair3 Ψ) :
    ReadsL₂ (tensor (tensor PC PC) (tensor PC PC)) (tensor (tensor PC PC) (tensor PC PC))
      ((α_ (Cc ⊗ Cc) Cc Cc).inv ≫ (pair3 ▷ Cc) ≫ (α_ Cc (Cc ⊗ Cc) Cc).hom ≫ (Cc ◁ pair3) ≫
        (α_ Cc Cc (Cc ⊗ Cc)).inv)
      ((α_ (PC.Xo ⊗ PC.Xo) PC.Xo PC.Xo).inv ≫ (Ψ ▷ PC.Xo) ≫ (α_ PC.Xo (PC.Xo ⊗ PC.Xo) PC.Xo).hom ≫
        (PC.Xo ◁ Ψ) ≫ (α_ PC.Xo PC.Xo (PC.Xo ⊗ PC.Xo)).inv) := by
  have a1 := readsL₂_comp (readsL₂_whiskerLeft PC h₃) (readsL₂_assoc_inv PC PC (tensor PC PC))
  have a2 := readsL₂_comp (readsL₂_assoc PC (tensor PC PC) PC) a1
  have a3 := readsL₂_comp (readsL₂_whiskerRight PC h₃) a2
  have a4 := readsL₂_comp (readsL₂_assoc_inv (tensor PC PC) PC PC) a3
  exact readsL₂_coord_congr a4 rfl

end SymPlGH.Evaluation.Odd.Fine
