module

public import SymPlGH.Decision.Spaces.Pair.LetterActionTwoBlocks
public import SymPlGH.Decision.Spaces.Pair.LetterActionStar

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mates of the one-letter actions on a pair word, and the mirror laws on the pair word (Section 15)

See Lemma 15.17 (the pair word of a letter and its genuine dual), Lemma 15.17, Section 15 (the genuine dual piece
of a slot is the mate of its piece).

For an exact pairing `P = (X, Y)` in a dagger monoidal category and the transposed pairing `Q = (Y, X)` (its
coevaluation the adjoint of the evaluation of `P` and its evaluation the adjoint of the coevaluation), the pair words
`X ⊗ Y` and `Y ⊗ X` are their own right duals by the nested pairings (`ExactPairing.tensor`):

* `pairMidProd_unit_left`: the coevaluation is a left unit of the product of the middle pair;
* `leftAdjointMate_elementActR`: **the left mate of the right action of an element on `Y` is its left action on `X`**;
* `adjoint_rightAdjointMate_transpose`: for the transposed pairing, the adjoint of a mate is the left mate of the
  adjoint;
* `rightAdjointMate_whiskerRight_tensor`, `rightAdjointMate_whiskerLeft_tensor`: **the mates of a map on one letter of a
  pair word for the nested pairing** are the mates on the other letter;
* `exactPairing_ext`: an exact pairing is fixed by its coevaluation and evaluation;
* `pairWord_mirrors_false`, `pairWord_mirrors_true`: **the mirror laws of the actions of a self-adjoint element on a
  pair word**: when the left action on the pair word acts on `Y` by `z` times the right action of `u` and the right
  action acts on `X` by `z` times its left action, `z` real and the right action of `u` self-adjoint, each action is
  the adjoint of the mate of the other for a pairing of the pair word with itself having the nested coevaluation and
  evaluation.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The coevaluation is a left unit of the product of the middle pair**: `η · u = u`. -/
theorem pairMidProd_unit_left (X Y : C) [ExactPairing X Y] (u : 𝟙_ C ⟶ X ⊗ Y) :
    η_ X Y ≫ (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ u) ≫ pairMidProd X Y = u := by
  have hs := ExactPairing.evaluation_coevaluation X Y
  have e1 : (λ_ (X ⊗ Y)).inv ≫ (η_ X Y ▷ (X ⊗ Y)) ≫ pairMidProd X Y =
      ((λ_ X).inv ≫ (η_ X Y ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y) ≫ (ρ_ X).hom) ▷ Y := by
    unfold pairMidProd
    monoidal
  have e2 : (λ_ (X ⊗ Y)).inv ≫ (η_ X Y ▷ (X ⊗ Y)) ≫ pairMidProd X Y = 𝟙 _ := by
    rw [e1, reassoc_of% hs]
    simp
  have h := unit_elements_exchange u (η_ X Y)
  calc η_ X Y ≫ (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ u) ≫ pairMidProd X Y
      = (η_ X Y ≫ (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ u)) ≫ pairMidProd X Y := by simp only [Category.assoc]
    _ = u ≫ ((λ_ (X ⊗ Y)).inv ≫ (η_ X Y ▷ (X ⊗ Y)) ≫ pairMidProd X Y) := by rw [← h]; simp only [Category.assoc]
    _ = u := by rw [e2, Category.comp_id]

/-- **The left mate of the right action of an element on `Y` is its left action on `X`.** -/
theorem leftAdjointMate_elementActR (X Y : C) [ExactPairing X Y] (u : 𝟙_ C ⟶ X ⊗ Y) :
    letI : HasLeftDual Y := ⟨X⟩
    (ᘁ(elementActR X Y u)) = elementActL X Y u := by
  let _ : HasLeftDual Y := ⟨X⟩
  have e : (ᘁ(elementActR X Y u)) = (λ_ X).inv ≫
      ((η_ X Y ≫ (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ u) ≫ pairMidProd X Y) ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y) ≫
        (ρ_ X).hom := by
    simp only [leftAdjointMate, elementActR, pairMidProd, MonoidalCategory.comp_whiskerRight]
    monoidal
  rw [e, pairMidProd_unit_left, elementActL]

/-- **An endomorphism of the dual is the mate when it carries the coevaluation as the mate does.** -/
theorem eq_rightAdjointMate_of_coevaluation {X : C} [HasRightDual X] {f : X ⟶ X} {g : Xᘁ ⟶ Xᘁ}
    (h : η_ X Xᘁ ≫ (X ◁ g) = η_ X Xᘁ ≫ (f ▷ Xᘁ)) : g = fᘁ := by
  have h2 := coevaluation_comp_rightAdjointMate f
  have h3 := congrArg (tensorLeftHomEquiv (𝟙_ C) X Xᘁ Xᘁ).symm (h.trans h2.symm)
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at h3
  exact (cancel_epi _).1 h3

/-- **An endomorphism of `Y` is the mate for the pairing `(X, Y)` when it carries the coevaluation as the mate
does.** -/
theorem eq_rightAdjointMate_of_coevaluation' {X Y : C} [ExactPairing X Y] {f : X ⟶ X} {g : Y ⟶ Y}
    (h : η_ X Y ≫ (X ◁ g) = η_ X Y ≫ (f ▷ Y)) :
    letI : HasRightDual X := ⟨Y⟩
    g = fᘁ :=
  letI : HasRightDual X := ⟨Y⟩
  eq_rightAdjointMate_of_coevaluation h

/-- The mate for the pairing `(X, Y)` carries the coevaluation as the map does. -/
theorem coevaluation_comp_rightAdjointMate' {X Y : C} [ExactPairing X Y] (f : X ⟶ X) :
    letI : HasRightDual X := ⟨Y⟩
    η_ X Y ≫ (X ◁ fᘁ) = η_ X Y ≫ (f ▷ Y) :=
  letI : HasRightDual X := ⟨Y⟩
  coevaluation_comp_rightAdjointMate f

/-- **An exact pairing is fixed by its coevaluation and its evaluation.** -/
theorem exactPairing_ext {X Y : C} {P P' : ExactPairing X Y} (h1 : P.coevaluation' = P'.coevaluation')
    (h2 : P.evaluation' = P'.evaluation') : P = P' := by
  cases P
  cases P'
  cases h1
  cases h2
  rfl

variable {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]

/-- The nested coevaluation carries a map on the first letter as it carries a map on the last letter of the dual. -/
theorem coevaluation_tensor_whiskerRight (f : X₁ ⟶ X₁) (m : Y₁ ⟶ Y₁)
    (hm : η_ X₁ Y₁ ≫ (X₁ ◁ m) = η_ X₁ Y₁ ≫ (f ▷ Y₁)) :
    η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) ≫ ((X₁ ⊗ X₂) ◁ (Y₂ ◁ m)) = η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) ≫ ((f ▷ X₂) ▷ (Y₂ ⊗ Y₁)) := by
  let M : Y₁ ⟶ (X₂ ⊗ Y₂) ⊗ Y₁ := (λ_ Y₁).inv ≫ (η_ X₂ Y₂ ▷ Y₁)
  have e1 : η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) ≫ ((X₁ ⊗ X₂) ◁ (Y₂ ◁ m)) =
      η_ X₁ Y₁ ≫ (X₁ ◁ (M ≫ ((X₂ ⊗ Y₂) ◁ m))) ≫ (X₁ ◁ (α_ X₂ Y₂ Y₁).hom) ≫ (α_ X₁ X₂ (Y₂ ⊗ Y₁)).inv := by
    simp only [M, ExactPairing.tensor_coevaluation]
    monoidal
  have e2 : M ≫ ((X₂ ⊗ Y₂) ◁ m) = m ≫ M := by
    simp only [M, Category.assoc]
    rw [← whisker_exchange, ← leftUnitor_inv_naturality_assoc]
  have e3 : η_ X₁ Y₁ ≫ (f ▷ Y₁) ≫ (X₁ ◁ M) ≫ (X₁ ◁ (α_ X₂ Y₂ Y₁).hom) ≫ (α_ X₁ X₂ (Y₂ ⊗ Y₁)).inv =
      η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) ≫ ((f ▷ X₂) ▷ (Y₂ ⊗ Y₁)) := by
    rw [← whisker_exchange_assoc]
    simp only [M, ExactPairing.tensor_coevaluation]
    monoidal
  rw [e1, e2, MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hm, e3]

/-- The nested coevaluation carries a map on the last letter as it carries a map on the first letter of the dual. -/
theorem coevaluation_tensor_whiskerLeft (g : X₂ ⟶ X₂) (m : Y₂ ⟶ Y₂)
    (hm : η_ X₂ Y₂ ≫ (X₂ ◁ m) = η_ X₂ Y₂ ≫ (g ▷ Y₂)) :
    η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) ≫ ((X₁ ⊗ X₂) ◁ (m ▷ Y₁)) = η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) ≫ ((X₁ ◁ g) ▷ (Y₂ ⊗ Y₁)) := by
  have e1 : η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) ≫ ((X₁ ⊗ X₂) ◁ (m ▷ Y₁)) =
      η_ X₁ Y₁ ≫ (X₁ ◁ ((λ_ Y₁).inv ≫ ((η_ X₂ Y₂ ≫ (X₂ ◁ m)) ▷ Y₁))) ≫ (X₁ ◁ (α_ X₂ Y₂ Y₁).hom) ≫
        (α_ X₁ X₂ (Y₂ ⊗ Y₁)).inv := by
    simp only [ExactPairing.tensor_coevaluation, MonoidalCategory.comp_whiskerRight]
    monoidal
  rw [e1, hm]
  simp only [ExactPairing.tensor_coevaluation, MonoidalCategory.comp_whiskerRight]
  monoidal

/-- **The mate of a map on the first letter of a pair word for the nested pairing** is the mate on the last letter of
the dual. -/
theorem rightAdjointMate_whiskerRight_tensor (f : X₁ ⟶ X₁) :
    letI : HasRightDual X₁ := ⟨Y₁⟩
    letI : HasRightDual (X₁ ⊗ X₂) := ⟨Y₂ ⊗ Y₁⟩
    (f ▷ X₂)ᘁ = Y₂ ◁ fᘁ :=
  (eq_rightAdjointMate_of_coevaluation'
    (coevaluation_tensor_whiskerRight f _ (coevaluation_comp_rightAdjointMate' f))).symm

/-- **The mate of a map on the last letter of a pair word for the nested pairing** is the mate on the first letter of
the dual. -/
theorem rightAdjointMate_whiskerLeft_tensor (g : X₂ ⟶ X₂) :
    letI : HasRightDual X₂ := ⟨Y₂⟩
    letI : HasRightDual (X₁ ⊗ X₂) := ⟨Y₂ ⊗ Y₁⟩
    (X₁ ◁ g)ᘁ = gᘁ ▷ Y₁ :=
  (eq_rightAdjointMate_of_coevaluation'
    (coevaluation_tensor_whiskerLeft g _ (coevaluation_comp_rightAdjointMate' g))).symm

end Monoidal

section Dagger

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The mate of a scalar multiple is the scalar multiple of the mate**, for the pairing `(X, Y)`. -/
theorem rightAdjointMate_smul {X Y : C} [ExactPairing X Y] (z : ℂ) (f : X ⟶ X) :
    letI : HasRightDual X := ⟨Y⟩
    (z • f)ᘁ = z • fᘁ := by
  simp only [rightAdjointMate, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]

/-- **The left mate of a scalar multiple is the scalar multiple of the left mate**, for the pairing `(X, Y)`. -/
theorem leftAdjointMate_smul {X Y : C} [ExactPairing X Y] (z : ℂ) (f : Y ⟶ Y) :
    letI : HasLeftDual Y := ⟨X⟩
    (ᘁ(z • f)) = z • (ᘁf) := by
  simp only [leftAdjointMate, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]

variable (d : MonoidalDagger C)

/-- **For the transposed pairing the adjoint of a mate is the left mate of the adjoint**: for an exact pairing
`P = (X, Y)` and a pairing `Q = (Y, X)` with `η_Q = ε_P†` and `ε_Q = η_P†`, `(gᘁ_Q)† = ᘁ_P (g†)`. -/
theorem adjoint_rightAdjointMate_transpose {X Y : C} (P : ExactPairing X Y) (Q : ExactPairing Y X)
    (hη : Q.coevaluation' = d.adjoint P.evaluation') (hε : Q.evaluation' = d.adjoint P.coevaluation') (g : Y ⟶ Y) :
    letI : HasRightDual Y := ⟨X⟩
    letI : HasLeftDual Y := ⟨X⟩
    d.adjoint (gᘁ) = (ᘁ(d.adjoint g)) := by
  let _ : HasRightDual Y := ⟨X⟩
  let _ : HasLeftDual Y := ⟨X⟩
  have hη' : d.adjoint (Q.coevaluation') = P.evaluation' := by rw [hη, d.adjoint_adjoint]
  have hε' : d.adjoint (Q.evaluation') = P.coevaluation' := by rw [hε, d.adjoint_adjoint]
  have hl : d.adjoint (λ_ X).hom = (λ_ X).inv := d.adjoint_leftUnitor X
  have hr : d.adjoint (ρ_ X).inv = (ρ_ X).hom := by rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  have ha : d.adjoint (α_ X Y X).inv = (α_ X Y X).hom := by rw [← d.adjoint_associator, d.adjoint_adjoint]
  change d.adjoint ((ρ_ X).inv ≫ (X ◁ Q.coevaluation') ≫ (X ◁ (g ▷ X)) ≫ (α_ X Y X).inv ≫
      (Q.evaluation' ▷ X) ≫ (λ_ X).hom) =
    (λ_ X).inv ≫ (P.coevaluation' ▷ X) ≫ ((X ◁ d.adjoint g) ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ P.evaluation') ≫
      (ρ_ X).hom
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hl, hr, ha, hη', hε', Category.assoc]
  rw [← MonoidalCategory.associator_naturality_middle_assoc]

/-- **The mirror laws of the actions of a self-adjoint element on the pair word `X ⊗ Y`** (Section 15): the
left action `TL` acts on `Y` by `z` times the right action of `u`, the right action `TR` on `X` by `z` times its left
action; for `z` real, the right action of `u` self-adjoint and a pairing of `X ⊗ Y` with itself having the nested
coevaluation and evaluation of `P` and its transpose, `TL` is the adjoint of the mate of `TR` and `TR` that of `TL`. -/
theorem pairWord_mirrors_false {X Y : C} (P : ExactPairing X Y) (Q : ExactPairing Y X)
    (hQη : Q.coevaluation' = d.adjoint P.evaluation') (hQε : Q.evaluation' = d.adjoint P.coevaluation')
    (Pr : ExactPairing (X ⊗ Y) (X ⊗ Y))
    (hη : Pr.coevaluation' = (ExactPairing.tensor (X₁ := X) (Y₁ := Y) (X₂ := Y) (Y₂ := X)).coevaluation')
    (hε : Pr.evaluation' = (ExactPairing.tensor (X₁ := X) (Y₁ := Y) (X₂ := Y) (Y₂ := X)).evaluation')
    (u : 𝟙_ C ⟶ X ⊗ Y) (hstar : elementActRStar d X Y u = elementActR X Y u) (z : ℂ) (hz : star z = z)
    {TL TR : X ⊗ Y ⟶ X ⊗ Y} (hL : TL = X ◁ (z • elementActR X Y u)) (hR : TR = (z • elementActL X Y u) ▷ Y) :
    letI : HasRightDual (X ⊗ Y) := ⟨X ⊗ Y⟩
    TL = d.adjoint (TRᘁ) ∧ TR = d.adjoint (TLᘁ) := by
  have hPr : Pr = ExactPairing.tensor (X₁ := X) (Y₁ := Y) (X₂ := Y) (Y₂ := X) := exactPairing_ext hη hε
  subst hPr
  have hsa : d.adjoint (elementActR X Y u) = elementActR X Y u := elementActR_adjoint_eq_of_star d X Y u hstar
  have hzs : (starRingEnd ℂ) z = z := hz
  have hmR := rightAdjointMate_whiskerRight_tensor (X₁ := X) (Y₁ := Y) (X₂ := Y) (Y₂ := X)
    (z • elementActL X Y u)
  have hmL := rightAdjointMate_whiskerLeft_tensor (X₁ := X) (Y₁ := Y) (X₂ := Y) (Y₂ := X)
    (z • elementActR X Y u)
  have hPm := rightAdjointMate_elementActL X Y u
  have hQm := adjoint_rightAdjointMate_transpose d P Q hQη hQε (z • elementActR X Y u)
  have hlm := leftAdjointMate_elementActR X Y u
  constructor
  · rw [hR, hL, hmR, rightAdjointMate_smul (X := X) (Y := Y) z (elementActL X Y u), hPm,
      d.adjoint_whiskerLeft, LinearMap.map_smulₛₗ, hzs, hsa]
  · rw [hL, hR, hmL, d.adjoint_whiskerRight, hQm, LinearMap.map_smulₛₗ, hzs, hsa,
      leftAdjointMate_smul (X := X) (Y := Y) z (elementActR X Y u), hlm]

/-- **The mirror laws of the actions of a self-adjoint element on the pair word `Y ⊗ X`** (Section 15): the
left action `TL` acts on `Y` by `z` times the right action of `u`, the right action `TR` on `X` by `z` times its left
action; for `z` real, the right action of `u` self-adjoint and a pairing of `Y ⊗ X` with itself having the nested
coevaluation and evaluation of the transpose of `P` and `P`, `TL` is the adjoint of the mate of `TR` and `TR` that of
`TL`. -/
theorem pairWord_mirrors_true {X Y : C} (P : ExactPairing X Y) (Q : ExactPairing Y X)
    (hQη : Q.coevaluation' = d.adjoint P.evaluation') (hQε : Q.evaluation' = d.adjoint P.coevaluation')
    (Pr : ExactPairing (Y ⊗ X) (Y ⊗ X))
    (hη : Pr.coevaluation' = (ExactPairing.tensor (X₁ := Y) (Y₁ := X) (X₂ := X) (Y₂ := Y)).coevaluation')
    (hε : Pr.evaluation' = (ExactPairing.tensor (X₁ := Y) (Y₁ := X) (X₂ := X) (Y₂ := Y)).evaluation')
    (u : 𝟙_ C ⟶ X ⊗ Y) (hstar : elementActRStar d X Y u = elementActR X Y u) (z : ℂ) (hz : star z = z)
    {TL TR : Y ⊗ X ⟶ Y ⊗ X} (hL : TL = (z • elementActR X Y u) ▷ X) (hR : TR = Y ◁ (z • elementActL X Y u)) :
    letI : HasRightDual (Y ⊗ X) := ⟨Y ⊗ X⟩
    TL = d.adjoint (TRᘁ) ∧ TR = d.adjoint (TLᘁ) := by
  have hPr : Pr = ExactPairing.tensor (X₁ := Y) (Y₁ := X) (X₂ := X) (Y₂ := Y) := exactPairing_ext hη hε
  subst hPr
  have hsa : d.adjoint (elementActR X Y u) = elementActR X Y u := elementActR_adjoint_eq_of_star d X Y u hstar
  have hzs : (starRingEnd ℂ) z = z := hz
  have hmL := rightAdjointMate_whiskerLeft_tensor (X₁ := Y) (Y₁ := X) (X₂ := X) (Y₂ := Y)
    (z • elementActL X Y u)
  have hmR := rightAdjointMate_whiskerRight_tensor (X₁ := Y) (Y₁ := X) (X₂ := X) (Y₂ := Y)
    (z • elementActR X Y u)
  have hPm := rightAdjointMate_elementActL X Y u
  have hQm := adjoint_rightAdjointMate_transpose d P Q hQη hQε (z • elementActR X Y u)
  have hlm := leftAdjointMate_elementActR X Y u
  constructor
  · rw [hR, hL, hmL, rightAdjointMate_smul (X := X) (Y := Y) z (elementActL X Y u), hPm,
      d.adjoint_whiskerRight, LinearMap.map_smulₛₗ, hzs, hsa]
  · rw [hL, hR, hmR, d.adjoint_whiskerLeft, hQm, LinearMap.map_smulₛₗ, hzs, hsa,
      leftAdjointMate_smul (X := X) (Y := Y) z (elementActR X Y u), hlm]

end Dagger

end SymPlGH.Decision.Spaces.Pair
