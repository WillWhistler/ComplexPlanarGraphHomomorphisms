module

public import SymPlGH.Evaluation.Odd.Fine.PresentedTwist

/-!
# The projection onto the crossed commutant read by padded presentations (Lemmas 15.16 and 15.17)

Lemma 15.17 (the projection made of the separability tensor, the two actions and the
passage, and the projection `Λ` that it induces on `C`), Lemma 15.16.

* `passCableCoord`, `passTensorLeftCoord`: the cable of two passages and the passage of a tensor product, written
  with given passage maps; `readsL₂_tensorCable`: the passage of a tensor of two letters through a tensor of two
  letters, cabled from four passages, is read as the same composite of the four readings;
* `readsL₂_passConj`: a passage conjugated by an inclusion and its adjoint is read as the conjugate of the reading;
* `lambdaShape`: the shape `c (e ⊗ 1) m (1 ⊗ (v (1 ⊗ e) m)) ((η e δ (e ⊗ e)) ⊗ 1) λ⁻¹` of the projection `Λ`;
  `readsL₂_lambdaShape`: **it is read as the same shape of the readings**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

universe u v

section Shapes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The cable of two passage maps of one letter through two letters. -/
def passCableCoord {A Z₁ Z₂ : C} (T₁ : A ⊗ Z₁ ⟶ Z₁ ⊗ A) (T₂ : A ⊗ Z₂ ⟶ Z₂ ⊗ A) :
    A ⊗ (Z₁ ⊗ Z₂) ⟶ (Z₁ ⊗ Z₂) ⊗ A :=
  (α_ A Z₁ Z₂).inv ≫ (T₁ ▷ Z₂) ≫ (α_ Z₁ A Z₂).hom ≫ (Z₁ ◁ T₂) ≫ (α_ Z₁ Z₂ A).inv

/-- The passage map of a tensor of two letters, the second passing first. -/
def passTensorLeftCoord {A B Z : C} (T₁ : A ⊗ Z ⟶ Z ⊗ A) (T₂ : B ⊗ Z ⟶ Z ⊗ B) : (A ⊗ B) ⊗ Z ⟶ Z ⊗ (A ⊗ B) :=
  (α_ A B Z).hom ≫ (A ◁ T₂) ≫ (α_ A Z B).inv ≫ (T₁ ▷ B) ≫ (α_ Z A B).hom

variable [Preadditive C] [Linear ℂ C]

/-- **The shape of the projection onto the crossed commutant** (Lemma 15.17): the separability tensor `η e δ (e ⊗ e)`,
its second leg passing by `v`, then the right and the left action of `e` by the product `μ`, scaled by `c`. -/
def lambdaShape {X : C} (c : ℂ) (η : 𝟙_ C ⟶ X) (e : X ⟶ X) (μ : X ⊗ X ⟶ X) (δ : X ⟶ X ⊗ X)
    (v : X ⊗ X ⟶ X ⊗ X) : X ⟶ X :=
  c • ((λ_ X).inv ≫ ((η ≫ e ≫ δ ≫ (e ⊗ₘ e)) ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ (v ≫ (X ◁ e) ≫ μ)) ≫ (e ▷ X) ≫ μ)

end Shapes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

/-- **The passage of a tensor of two letters through a tensor of two letters, cabled from four passages, is read as
the same composite of the four readings.** -/
theorem readsL₂_tensorCable {A B Z₁ Z₂ : C} {Pa : PaddingPresentations κ M H A} {Pb : PaddingPresentations κ M H B}
    {Q₁ : PaddingPresentations κ M H Z₁} {Q₂ : PaddingPresentations κ M H Z₂} (p₁ : Passage d A Z₁)
    (p₂ : Passage d A Z₂) (q₁ : Passage d B Z₁) (q₂ : Passage d B Z₂)
    {T₁₁ : Pa.Xo ⊗ Q₁.Xo ⟶ Q₁.Xo ⊗ Pa.Xo} {T₁₂ : Pa.Xo ⊗ Q₂.Xo ⟶ Q₂.Xo ⊗ Pa.Xo}
    {T₂₁ : Pb.Xo ⊗ Q₁.Xo ⟶ Q₁.Xo ⊗ Pb.Xo} {T₂₂ : Pb.Xo ⊗ Q₂.Xo ⟶ Q₂.Xo ⊗ Pb.Xo}
    (h₁₁ : ReadsL₂ (tensor Pa Q₁) (tensor Q₁ Pa) p₁.map T₁₁) (h₁₂ : ReadsL₂ (tensor Pa Q₂) (tensor Q₂ Pa) p₂.map T₁₂)
    (h₂₁ : ReadsL₂ (tensor Pb Q₁) (tensor Q₁ Pb) q₁.map T₂₁) (h₂₂ : ReadsL₂ (tensor Pb Q₂) (tensor Q₂ Pb) q₂.map T₂₂) :
    ReadsL₂ (tensor (tensor Pa Pb) (tensor Q₁ Q₂)) (tensor (tensor Q₁ Q₂) (tensor Pa Pb))
      ((p₁.cable p₂).tensorLeft (q₁.cable q₂)).map
      (passTensorLeftCoord (passCableCoord T₁₁ T₁₂) (passCableCoord T₂₁ T₂₂)) :=
  readsL₂_tensorLeft _ _ (readsL₂_cable _ _ h₁₁ h₁₂) (readsL₂_cable _ _ h₂₁ h₂₂)

/-- **A passage conjugated by an inclusion and its adjoint is read as the conjugate of its reading** by the reading
of the inclusion. -/
theorem readsL₂_passConj {R X : C} {PR : PaddingPresentations κ M H R} {P : PaddingPresentations κ M H X}
    {i : R ⟶ X} {u : PR.Xo ⟶ P.Xo} {p : R ⊗ X ⟶ X ⊗ R} {Φ : PR.Xo ⊗ P.Xo ⟶ P.Xo ⊗ PR.Xo}
    (hi : ReadsL₂ PR P i u) (hp : ReadsL₂ (tensor PR P) (tensor P PR) p Φ) :
    ReadsL₂ (tensor P P) (tensor P P) ((d.adjoint i ▷ X) ≫ p ≫ (X ◁ i))
      ((Coord.dagger.adjoint u ▷ P.Xo) ≫ Φ ≫ (P.Xo ◁ u)) := by
  intro W
  have e₁ := readsL₂_whiskerRight P (readsL₂_adjoint hi) W
  have e₂ := hp W
  have e₃ := readsL₂_whiskerLeft P hi W
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [e₁, e₂, e₃]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  exact congrArg (fun f => ((tensor P P).presL W).hom ≫ f ▷ κ.obj ((M ⊗ W) ⊗ H) ≫
    ((tensor P P).presL W).inv) (Category.assoc _ _ _)

/-- **The right action through a passage is read**: `v (1 ⊗ e) μ` as the same composite of the readings. -/
theorem readsL₂_passAct {X : C} {P : PaddingPresentations κ M H X} {e : X ⟶ X} {μ : X ⊗ X ⟶ X}
    {v : X ⊗ X ⟶ X ⊗ X} {Φe : P.Xo ⟶ P.Xo} {Φμ : P.Xo ⊗ P.Xo ⟶ P.Xo} {Φv : P.Xo ⊗ P.Xo ⟶ P.Xo ⊗ P.Xo}
    (he : ReadsL₂ P P e Φe) (hμ : ReadsL₂ (tensor P P) P μ Φμ) (hv : ReadsL₂ (tensor P P) (tensor P P) v Φv) :
    ReadsL₂ (tensor P P) P (v ≫ (X ◁ e) ≫ μ) (Φv ≫ (P.Xo ◁ Φe) ≫ Φμ) := by
  intro W
  have e₁ := hv W
  have e₂ := readsL₂_whiskerLeft P he W
  have e₃ := hμ W
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [e₁, e₂, e₃]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  exact congrArg (fun f => ((tensor P P).presL W).hom ≫ f ▷ κ.obj ((M ⊗ W) ⊗ H) ≫
    (P.presL W).inv) (Category.assoc _ _ _)

/-- **The two-sided action on a separability tensor is read** as the same composite of the readings. -/
theorem readsL₂_lambdaCore {X : C} (P : PaddingPresentations κ M H X) {s₁ : 𝟙_ C ⟶ X ⊗ X} {s₂ : X ⊗ X ⟶ X}
    {e : X ⟶ X} {μ : X ⊗ X ⟶ X} {S₁ : 𝟙_ Coord ⟶ P.Xo ⊗ P.Xo} {S₂ : P.Xo ⊗ P.Xo ⟶ P.Xo} {Φe : P.Xo ⟶ P.Xo}
    {Φμ : P.Xo ⊗ P.Xo ⟶ P.Xo}
    (h₁ : ReadsL₂ (unit (κ := κ) P.left_cancel P.right_cancel) (tensor P P) s₁ S₁)
    (h₂ : ReadsL₂ (tensor P P) P s₂ S₂) (he : ReadsL₂ P P e Φe) (hμ : ReadsL₂ (tensor P P) P μ Φμ) :
    ReadsL₂ P P ((λ_ X).inv ≫ (s₁ ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ s₂) ≫ (e ▷ X) ≫ μ)
      ((λ_ P.Xo).inv ≫ (S₁ ▷ P.Xo) ≫ (α_ P.Xo P.Xo P.Xo).hom ≫ (P.Xo ◁ S₂) ≫ (Φe ▷ P.Xo) ≫ Φμ) := by
  intro W
  have e₁ := readsL₂_leftUnitor_inv P P.left_cancel P.right_cancel W
  have e₂ := readsL₂_whiskerRight P h₁ W
  have e₃ := readsL₂_assoc P P P W
  have e₄ := readsL₂_whiskerLeft P h₂ W
  have e₅ := readsL₂_whiskerRight P he W
  have e₆ := hμ W
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [e₁, e₂, e₃, e₄, e₅, e₆]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc]

/-- **The shape of the projection onto the crossed commutant is read as the same shape of the readings.** -/
theorem readsL₂_lambdaShape {X : C} (P : PaddingPresentations κ M H X) (c : ℂ)
    {η : 𝟙_ C ⟶ X} {e : X ⟶ X} {μ : X ⊗ X ⟶ X} {δ : X ⟶ X ⊗ X} {v : X ⊗ X ⟶ X ⊗ X}
    {Φη : 𝟙_ Coord ⟶ P.Xo} {Φe : P.Xo ⟶ P.Xo} {Φμ : P.Xo ⊗ P.Xo ⟶ P.Xo} {Φδ : P.Xo ⟶ P.Xo ⊗ P.Xo}
    {Φv : P.Xo ⊗ P.Xo ⟶ P.Xo ⊗ P.Xo}
    (hη : ReadsL₂ (unit (κ := κ) P.left_cancel P.right_cancel) P η Φη) (he : ReadsL₂ P P e Φe)
    (hμ : ReadsL₂ (tensor P P) P μ Φμ) (hδ : ReadsL₂ P (tensor P P) δ Φδ)
    (hv : ReadsL₂ (tensor P P) (tensor P P) v Φv) :
    ReadsL₂ P P (lambdaShape c η e μ δ v) (lambdaShape c Φη Φe Φμ Φδ Φv) := by
  have hA : ReadsL₂ P (tensor P P) (δ ≫ (e ⊗ₘ e)) (Φδ ≫ (Φe ⊗ₘ Φe)) :=
    readsL₂_comp (Pr := P) (Pr' := tensor P P) (Pr'' := tensor P P) hδ (readsL₂_tensor he he)
  have hB : ReadsL₂ P (tensor P P) (e ≫ δ ≫ (e ⊗ₘ e)) (Φe ≫ Φδ ≫ (Φe ⊗ₘ Φe)) :=
    readsL₂_comp (Pr := P) (Pr' := P) (Pr'' := tensor P P) he hA
  have h₁ : ReadsL₂ (unit (κ := κ) P.left_cancel P.right_cancel) (tensor P P) (η ≫ e ≫ δ ≫ (e ⊗ₘ e))
      (Φη ≫ Φe ≫ Φδ ≫ (Φe ⊗ₘ Φe)) :=
    readsL₂_comp (Pr := unit (κ := κ) P.left_cancel P.right_cancel) (Pr' := P) (Pr'' := tensor P P) hη hB
  have h₂ := readsL₂_passAct he hμ hv
  exact readsL₂_smul c (readsL₂_lambdaCore P h₁ h₂ he hμ)

end SymPlGH.Evaluation.Odd.Fine
