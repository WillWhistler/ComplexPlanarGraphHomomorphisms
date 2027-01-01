module

public import SymPlGH.Evaluation.Odd.Fine.WordOpening

/-!
# A map of words read as a map of the openings of the word carriers

For carriers `P a` passed by a component of the reference, the balanced product of the letters of a word is
the opening of its word carrier (`wordOpenIso`). So every map `f` of words is read as a map of bimodules
between the openings of the two word carriers, `openHom f = e⁻¹ f e` (`openHom`). The reading keeps
composites, identities, sums, scalars and adjoints; a whisker reads as the whisker of the opening, through
the comparisons `F(P) ⊗ F(Q) ≅ F(P ⊗ Q)` (`openHom_whiskerLeft`, `openHom_whiskerRight`); and a map opening
a natural map of the carriers reads as the opening of that map (`openHom_of_opens`): so do the associators and
unitors (`openHom_associator`, …).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ a, CPass R V (P a)}

/-- The opening of the carrier of a word. -/
abbrev wOpen (R : F.SlotResolution sort k) (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
    (P : ∀ a, F.Carrier (Y a)) (pass : ∀ a, CPass R V (P a)) (w : Word L) : BimCat (cornerRefFrobenius hV) :=
  (carrierOpening R hV hp).obj (wordPassed R hV hp P pass w)

/-- The comparison of the tensor of the openings of two word carriers with the opening of their tensor. -/
abbrev wMu (R : F.SlotResolution sort k) (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
    (P : ∀ a, F.Carrier (Y a)) (pass : ∀ a, CPass R V (P a)) (u v : Word L) :
    wOpen R hV hp P pass u ⊗ wOpen R hV hp P pass v ≅ wOpen R hV hp P pass (.tensor u v) :=
  carrierTensorIso R (wordPassed R hV hp P pass u).car (wordPassed R hV hp P pass v).car hV hp
    (wordPassed R hV hp P pass u).pass (wordPassed R hV hp P pass v).pass
    (passesCarrier_tensor R hV hp _ _ (wordPassed R hV hp P pass u).pass (wordPassed R hV hp P pass v).pass)

/-- **A map of words read as a map of the openings of the word carriers.** -/
def openHom {X Z : BalObj (carrierLetters R hV hp P pass)} (f : X ⟶ Z) :
    wOpen R hV hp P pass X.word ⟶ wOpen R hV hp P pass Z.word :=
  (wordOpenIso R hV hp P pass X.word).inv ≫ BalObj.hom f ≫ (wordOpenIso R hV hp P pass Z.word).hom

variable {X Z W X' : BalObj (carrierLetters R hV hp P pass)}

theorem openHom_comp (f : X ⟶ Z) (g : Z ⟶ W) : openHom (f ≫ g) = openHom f ≫ openHom g := by
  unfold openHom
  change _ ≫ (BalObj.hom f ≫ BalObj.hom g) ≫ _ = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem openHom_id (X : BalObj (carrierLetters R hV hp P pass)) : openHom (𝟙 X) = 𝟙 _ := by
  unfold openHom
  change _ ≫ 𝟙 X.bo ≫ _ = _
  rw [Category.id_comp]
  exact Iso.inv_hom_id _

theorem openHom_add (f g : X ⟶ Z) : openHom (f + g) = openHom f + openHom g := by
  unfold openHom
  change _ ≫ (BalObj.hom f + BalObj.hom g) ≫ _ = _
  rw [Preadditive.add_comp, Preadditive.comp_add]

theorem openHom_smul (c : ℂ) (f : X ⟶ Z) : openHom (c • f) = c • openHom f := by
  unfold openHom
  change _ ≫ (c • BalObj.hom f) ≫ _ = _
  rw [Linear.smul_comp, Linear.comp_smul]

theorem openHom_zero : openHom (0 : X ⟶ Z) = 0 := by
  unfold openHom
  change _ ≫ (0 : X.bo ⟶ Z.bo) ≫ _ = _
  rw [Limits.zero_comp, Limits.comp_zero]

/-- **The reading of the adjoint is the adjoint of the reading**, the isomorphisms with the openings being
unitary. -/
theorem openHom_adjoint (f : X ⟶ Z) :
    openHom ((BalObj.monoidalDagger (carrierLetters R hV hp P pass)).adjoint f) =
      (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (openHom f) := by
  have hX : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (wordOpenIso R hV hp P pass X.word).inv =
      (wordOpenIso R hV hp P pass X.word).hom := by
    rw [← adj_wordOpenIso R hV hp P pass X.word]
    exact (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_adjoint _
  have hZ : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (wordOpenIso R hV hp P pass Z.word).hom =
      (wordOpenIso R hV hp P pass Z.word).inv := adj_wordOpenIso R hV hp P pass Z.word
  unfold openHom
  rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp,
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp, hX, hZ, Category.assoc]
  rfl

/-- **A map opening a natural map of the carriers reads as the opening of that map.** -/
theorem openHom_of_opens {f : X ⟶ Z} {g : wordPassed R hV hp P pass X.word ⟶ wordPassed R hV hp P pass Z.word}
    (h : Opens f g) : openHom f = (carrierOpening R hV hp).map g := by
  unfold openHom
  unfold Opens at h
  rw [h, Iso.inv_hom_id_assoc]

/-- **A left whisker reads as the left whisker of the openings**, through the comparisons. -/
theorem openHom_whiskerLeft (X : BalObj (carrierLetters R hV hp P pass)) (f : Z ⟶ W) :
    openHom (X ◁ f) = (wMu R hV hp P pass X.word Z.word).inv ≫ (wOpen R hV hp P pass X.word ◁ openHom f) ≫
      (wMu R hV hp P pass X.word W.word).hom := by
  unfold openHom
  change ((MonoidalCategory.tensorIso (wordOpenIso R hV hp P pass X.word) (wordOpenIso R hV hp P pass Z.word)) ≪≫
      wMu R hV hp P pass X.word Z.word).inv ≫ (X.bo ◁ BalObj.hom f) ≫
    ((MonoidalCategory.tensorIso (wordOpenIso R hV hp P pass X.word) (wordOpenIso R hV hp P pass W.word)) ≪≫
      wMu R hV hp P pass X.word W.word).hom = _
  simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom, Category.assoc]
  congr 1
  rw [← id_tensorHom, ← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom, ← Category.assoc,
    tensorHom_comp_tensorHom]
  simp only [Category.id_comp, Iso.inv_hom_id, id_tensorHom, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **A right whisker reads as the right whisker of the openings**, through the comparisons. -/
theorem openHom_whiskerRight (f : Z ⟶ W) (X : BalObj (carrierLetters R hV hp P pass)) :
    openHom (f ▷ X) = (wMu R hV hp P pass Z.word X.word).inv ≫ (openHom f ▷ wOpen R hV hp P pass X.word) ≫
      (wMu R hV hp P pass W.word X.word).hom := by
  unfold openHom
  change ((MonoidalCategory.tensorIso (wordOpenIso R hV hp P pass Z.word) (wordOpenIso R hV hp P pass X.word)) ≪≫
      wMu R hV hp P pass Z.word X.word).inv ≫ (BalObj.hom f ▷ X.bo) ≫
    ((MonoidalCategory.tensorIso (wordOpenIso R hV hp P pass W.word) (wordOpenIso R hV hp P pass X.word)) ≪≫
      wMu R hV hp P pass W.word X.word).hom = _
  simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom, Category.assoc]
  congr 1
  rw [← tensorHom_id, ← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom, ← Category.assoc,
    tensorHom_comp_tensorHom]
  simp only [Category.id_comp, Iso.inv_hom_id, tensorHom_id, MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- **The associator reads as the opening of the associator of the carriers.** -/
theorem openHom_associator (X Z W : BalObj (carrierLetters R hV hp P pass)) :
    openHom (α_ X Z W).hom = (carrierOpening R hV hp).map (α_ (wordPassed R hV hp P pass X.word)
      (wordPassed R hV hp P pass Z.word) (wordPassed R hV hp P pass W.word)).hom :=
  openHom_of_opens (Opens.associator X Z W)

theorem openHom_associator_inv (X Z W : BalObj (carrierLetters R hV hp P pass)) :
    openHom (α_ X Z W).inv = (carrierOpening R hV hp).map (α_ (wordPassed R hV hp P pass X.word)
      (wordPassed R hV hp P pass Z.word) (wordPassed R hV hp P pass W.word)).inv :=
  openHom_of_opens (Opens.associator_inv X Z W)

theorem openHom_leftUnitor (X : BalObj (carrierLetters R hV hp P pass)) :
    openHom (λ_ X).hom = (carrierOpening R hV hp).map (λ_ (wordPassed R hV hp P pass X.word)).hom :=
  openHom_of_opens (Opens.leftUnitor X)

theorem openHom_leftUnitor_inv (X : BalObj (carrierLetters R hV hp P pass)) :
    openHom (λ_ X).inv = (carrierOpening R hV hp).map (λ_ (wordPassed R hV hp P pass X.word)).inv :=
  openHom_of_opens (Opens.leftUnitor_inv X)

theorem openHom_rightUnitor (X : BalObj (carrierLetters R hV hp P pass)) :
    openHom (ρ_ X).hom = (carrierOpening R hV hp).map (ρ_ (wordPassed R hV hp P pass X.word)).hom :=
  openHom_of_opens (Opens.rightUnitor X)

theorem openHom_rightUnitor_inv (X : BalObj (carrierLetters R hV hp P pass)) :
    openHom (ρ_ X).inv = (carrierOpening R hV hp).map (ρ_ (wordPassed R hV hp P pass X.word)).inv :=
  openHom_of_opens (Opens.rightUnitor_inv X)

end SymPlGH.Paper.Section15
