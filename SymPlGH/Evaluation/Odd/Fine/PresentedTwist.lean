module

public import SymPlGH.Evaluation.Odd.Fine.PresentedPassages
public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius

/-!
# Twisted products read by padded presentations (Lemma 15.16)

Lemma 15.16 (the host `C = P_t ⊗_τ P_f` with the product through the twist `τ`).

For padded presentations over a coordinate reading:

* `readsL₂_twist`: the twist `(A X)(Y B) → (A Y')(X' B)` through `φ : X Y → Y' X'` is read as the twist of the
  coordinates through the reading of `φ`;
* `readsL₂_twistedMul`: the twisted product of two algebras is read as the twisted product of the readings of their
  products, through the reading of the twist.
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

/-- The inner step of the twist, `X (Y B) → (X Y) B → (Y' X') B → Y' (X' B)`, is read through the reading of `φ`. -/
theorem readsL₂_twistInner {X Y Y' X' B : C} {PX : PaddingPresentations κ M H X} {PY : PaddingPresentations κ M H Y}
    {PY' : PaddingPresentations κ M H Y'} {PX' : PaddingPresentations κ M H X'} (PB : PaddingPresentations κ M H B)
    {φ : X ⊗ Y ⟶ Y' ⊗ X'} {Φ : PX.Xo ⊗ PY.Xo ⟶ PY'.Xo ⊗ PX'.Xo}
    (hφ : ReadsL₂ (tensor PX PY) (tensor PY' PX') φ Φ) :
    ReadsL₂ (tensor PX (tensor PY PB)) (tensor PY' (tensor PX' PB))
      ((α_ X Y B).inv ≫ (φ ⊗ₘ 𝟙 B) ≫ (α_ Y' X' B).hom)
      ((α_ PX.Xo PY.Xo PB.Xo).inv ≫ (Φ ⊗ₘ 𝟙 PB.Xo) ≫ (α_ PY'.Xo PX'.Xo PB.Xo).hom) := by
  intro W
  have e₁ := readsL₂_assoc_inv PX PY PB W
  have e₂ := readsL₂_tensor hφ (readsL₂_id PB) W
  have e₃ := readsL₂_assoc PY' PX' PB W
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [e₁, e₂, e₃]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  exact congrArg (fun f => ((tensor PX (tensor PY PB)).presL W).hom ≫ f ▷ κ.obj ((M ⊗ W) ⊗ H) ≫
    ((tensor PY' (tensor PX' PB)).presL W).inv) (Category.assoc _ _ _)

/-- **The twist through `φ` is read as the twist of the coordinates through the reading of `φ`.** -/
theorem readsL₂_twist {A X Y Y' X' B : C} (PA : PaddingPresentations κ M H A) {PX : PaddingPresentations κ M H X}
    {PY : PaddingPresentations κ M H Y} {PY' : PaddingPresentations κ M H Y'} {PX' : PaddingPresentations κ M H X'}
    (PB : PaddingPresentations κ M H B) {φ : X ⊗ Y ⟶ Y' ⊗ X'} {Φ : PX.Xo ⊗ PY.Xo ⟶ PY'.Xo ⊗ PX'.Xo}
    (hφ : ReadsL₂ (tensor PX PY) (tensor PY' PX') φ Φ) :
    ReadsL₂ (tensor (tensor PA PX) (tensor PY PB)) (tensor (tensor PA PY') (tensor PX' PB)) (twist A B φ)
      (twist PA.Xo PB.Xo Φ) := by
  intro W
  have e₁ := readsL₂_assoc PA PX (tensor PY PB) W
  have e₂ := readsL₂_tensor (readsL₂_id PA) (readsL₂_twistInner PB hφ) W
  have e₃ := readsL₂_assoc_inv PA PY' (tensor PX' PB) W
  simp only [twist, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [e₁, e₂, e₃]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  exact congrArg (fun f => ((tensor (tensor PA PX) (tensor PY PB)).presL W).hom ≫ f ▷ κ.obj ((M ⊗ W) ⊗ H) ≫
    ((tensor (tensor PA PY') (tensor PX' PB)).presL W).inv) (Category.assoc _ _ _)

/-- **The twisted product is read as the twisted product of the readings**: the twist through the reading of `τ`,
then the readings of the two products. -/
theorem readsL₂_twistedMul {R L : C} {PR : PaddingPresentations κ M H R} {PL : PaddingPresentations κ M H L}
    {τ : L ⊗ R ⟶ R ⊗ L} {Φτ : PL.Xo ⊗ PR.Xo ⟶ PR.Xo ⊗ PL.Xo} {mR : R ⊗ R ⟶ R} {mL : L ⊗ L ⟶ L}
    {ΦR : PR.Xo ⊗ PR.Xo ⟶ PR.Xo} {ΦL : PL.Xo ⊗ PL.Xo ⟶ PL.Xo}
    (hτ : ReadsL₂ (tensor PL PR) (tensor PR PL) τ Φτ) (hR : ReadsL₂ (tensor PR PR) PR mR ΦR)
    (hL : ReadsL₂ (tensor PL PL) PL mL ΦL) :
    ReadsL₂ (tensor (tensor PR PL) (tensor PR PL)) (tensor PR PL) (twist R L τ ≫ (mR ⊗ₘ mL))
      (twist PR.Xo PL.Xo Φτ ≫ (ΦR ⊗ₘ ΦL)) := by
  intro W
  have e₁ := readsL₂_twist PR PL hτ W
  have e₂ := readsL₂_tensor hR hL W
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [e₁, e₂]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc]
  rfl

/-- **An inclusion into the square of a presented letter is read through the right unitor of the second letter.** -/
theorem readsL₂_comp_rightUnitor {R X : C} {PR : PaddingPresentations κ M H R} (P : PaddingPresentations κ M H X)
    {ι : R ⟶ X ⊗ (X ⊗ 𝟙_ C)} {u : PR.Xo ⟶ P.Xo ⊗ (P.Xo ⊗ 𝟙_ Coord)}
    (h : ReadsL₂ PR (tensor P (tensor P (unit (κ := κ) P.left_cancel P.right_cancel))) ι u) :
    ReadsL₂ PR (tensor P P) (ι ≫ (X ◁ (ρ_ X).hom)) (u ≫ (P.Xo ◁ (ρ_ P.Xo).hom)) := by
  intro W
  have e₂ := readsL₂_whiskerLeft P (readsL₂_rightUnitor P P.left_cancel P.right_cancel) W
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [h W, e₂]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc]
  rfl

/-- **A pair of inclusions gathered by the adjoint of a crossing is read** as the tensor of their readings followed by
the adjoint of the reading of the crossing. -/
theorem readsL₂_pairIncl {R₁ R₂ X₁ X₂ : C} {PR₁ : PaddingPresentations κ M H R₁} {PR₂ : PaddingPresentations κ M H R₂}
    {P₁ : PaddingPresentations κ M H X₁} {P₂ : PaddingPresentations κ M H X₂} {a₁ : R₁ ⟶ X₁ ⊗ X₁}
    {a₂ : R₂ ⟶ X₂ ⊗ X₂} {u₁ : PR₁.Xo ⟶ P₁.Xo ⊗ P₁.Xo} {u₂ : PR₂.Xo ⟶ P₂.Xo ⊗ P₂.Xo}
    {m : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ (X₁ ⊗ X₁) ⊗ (X₂ ⊗ X₂)}
    {Φm : (P₁.Xo ⊗ P₂.Xo) ⊗ (P₁.Xo ⊗ P₂.Xo) ⟶ (P₁.Xo ⊗ P₁.Xo) ⊗ (P₂.Xo ⊗ P₂.Xo)}
    (h₁ : ReadsL₂ PR₁ (tensor P₁ P₁) a₁ u₁) (h₂ : ReadsL₂ PR₂ (tensor P₂ P₂) a₂ u₂)
    (hm : ReadsL₂ (tensor (tensor P₁ P₂) (tensor P₁ P₂)) (tensor (tensor P₁ P₁) (tensor P₂ P₂)) m Φm) :
    ReadsL₂ (tensor PR₁ PR₂) (tensor (tensor P₁ P₂) (tensor P₁ P₂)) ((a₁ ⊗ₘ a₂) ≫ d.adjoint m)
      ((u₁ ⊗ₘ u₂) ≫ Coord.dagger.adjoint Φm) := by
  intro W
  have e₁ := readsL₂_tensor h₁ h₂ W
  have e₂ := readsL₂_adjoint hm W
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [e₁, e₂]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc]
  rfl

/-- **The range projection of a read isometry is read as the range projection of its reading.** -/
theorem readsL₂_rangeProj {R X : C} {PR : PaddingPresentations κ M H R} {P : PaddingPresentations κ M H X}
    {i : R ⟶ X} {u : PR.Xo ⟶ P.Xo} (h : ReadsL₂ PR P i u) :
    ReadsL₂ P P (d.adjoint i ≫ i) (Coord.dagger.adjoint u ≫ u) :=
  readsL₂_comp (readsL₂_adjoint h) h

/-- **The inverse left unitor is read as the inverse left unitor of the coordinates.** -/
theorem readsL₂_leftUnitor_inv {X : C} (P : PaddingPresentations κ M H X)
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) :
    ReadsL₂ P (tensor (unit (κ := κ) lc rc) P) (λ_ X).inv (λ_ P.Xo).inv := by
  have h := readsL₂_adjoint (readsL₂_leftUnitor P lc rc)
  rw [d.adjoint_leftUnitor] at h
  exact readsL₂_coord_congr h (Coord.dagger.adjoint_leftUnitor _)

/-- **The unit of a twisted product is read as the unit of the coordinates**: the inverse left unitor, then the
readings of the two units. -/
theorem readsL₂_twistedUnit {R L : C} (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) {PR : PaddingPresentations κ M H R}
    {PL : PaddingPresentations κ M H L} {uR : 𝟙_ C ⟶ R} {uL : 𝟙_ C ⟶ L}
    {ΦR : (unit (κ := κ) lc rc).Xo ⟶ PR.Xo} {ΦL : (unit (κ := κ) lc rc).Xo ⟶ PL.Xo}
    (hR : ReadsL₂ (unit (κ := κ) lc rc) PR uR ΦR) (hL : ReadsL₂ (unit (κ := κ) lc rc) PL uL ΦL) :
    ReadsL₂ (unit (κ := κ) lc rc) (tensor PR PL) ((λ_ (𝟙_ C)).inv ≫ (uR ⊗ₘ uL))
      ((λ_ (unit (κ := κ) lc rc).Xo).inv ≫ (ΦR ⊗ₘ ΦL)) := by
  intro W
  have e₁ := readsL₂_leftUnitor_inv (unit (κ := κ) lc rc) lc rc W
  have e₂ := readsL₂_tensor hR hL W
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [e₁, e₂]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc]
  rfl

/-- **An inclusion into the first power of a presented letter is read through the right unitor.** -/
theorem readsL₂_comp_rightUnitor_one {R X : C} {PR : PaddingPresentations κ M H R} (P : PaddingPresentations κ M H X)
    {ι : R ⟶ X ⊗ 𝟙_ C} {u : PR.Xo ⟶ P.Xo ⊗ 𝟙_ Coord}
    (h : ReadsL₂ PR (tensor P (unit (κ := κ) P.left_cancel P.right_cancel)) ι u) :
    ReadsL₂ PR P (ι ≫ (ρ_ X).hom) (u ≫ (ρ_ P.Xo).hom) := by
  intro W
  have e₂ := readsL₂_rightUnitor P P.left_cancel P.right_cancel W
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [h W, e₂]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc]

/-- **The product before scaling is read** (Lemma 15.17): the reading of the passage of the first pair through the
first letter of the second, rebracketed, then the reading of the host product on both pairs. -/
theorem readsL₂_pairMulRaw {Cc : C} {PC : PaddingPresentations κ M H Cc}
    {pair3 : (Cc ⊗ Cc) ⊗ Cc ⟶ Cc ⊗ (Cc ⊗ Cc)} {mu : Cc ⊗ Cc ⟶ Cc}
    {Ψ : (PC.Xo ⊗ PC.Xo) ⊗ PC.Xo ⟶ PC.Xo ⊗ (PC.Xo ⊗ PC.Xo)} {Φμ : PC.Xo ⊗ PC.Xo ⟶ PC.Xo}
    (h₃ : ReadsL₂ (tensor (tensor PC PC) PC) (tensor PC (tensor PC PC)) pair3 Ψ)
    (hμ : ReadsL₂ (tensor PC PC) PC mu Φμ) :
    ReadsL₂ (tensor (tensor PC PC) (tensor PC PC)) (tensor PC PC)
      ((α_ (Cc ⊗ Cc) Cc Cc).inv ≫ (pair3 ▷ Cc) ≫ (α_ Cc (Cc ⊗ Cc) Cc).hom ≫ (Cc ◁ (α_ Cc Cc Cc).hom) ≫
        (α_ Cc Cc (Cc ⊗ Cc)).inv ≫ (mu ⊗ₘ mu))
      ((α_ (PC.Xo ⊗ PC.Xo) PC.Xo PC.Xo).inv ≫ (Ψ ▷ PC.Xo) ≫ (α_ PC.Xo (PC.Xo ⊗ PC.Xo) PC.Xo).hom ≫
        (PC.Xo ◁ (α_ PC.Xo PC.Xo PC.Xo).hom) ≫ (α_ PC.Xo PC.Xo (PC.Xo ⊗ PC.Xo)).inv ≫ (Φμ ⊗ₘ Φμ)) := by
  intro W
  have e₁ := readsL₂_assoc_inv (tensor PC PC) PC PC W
  have e₂ := readsL₂_whiskerRight PC h₃ W
  have e₃ := readsL₂_assoc PC (tensor PC PC) PC W
  have e₄ := readsL₂_whiskerLeft PC (readsL₂_assoc PC PC PC) W
  have e₅ := readsL₂_assoc_inv PC PC (tensor PC PC) W
  have e₆ := readsL₂_tensor hμ hμ W
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [e₁, e₂, e₃, e₄, e₅, e₆]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc]
  exact congrArg (fun f => ((tensor (tensor PC PC) (tensor PC PC)).presL W).hom ≫ f ▷ κ.obj ((M ⊗ W) ⊗ H) ≫
    ((tensor PC PC).presL W).inv)
    ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (Category.assoc _ _ _))))

/-- **A map conjugated into the range of a read isometry and back is read conjugated.** -/
theorem readsL₂_rangeConj {R X : C} {PR : PaddingPresentations κ M H R} {P : PaddingPresentations κ M H X}
    {i : R ⟶ X} {u : PR.Xo ⟶ P.Xo} (h : ReadsL₂ PR P i u) {L : X ⟶ X} {ΦL : P.Xo ⟶ P.Xo}
    (hL : ReadsL₂ P P L ΦL) :
    ReadsL₂ P P (d.adjoint i ≫ (i ≫ L ≫ d.adjoint i) ≫ i)
      (Coord.dagger.adjoint u ≫ (u ≫ ΦL ≫ Coord.dagger.adjoint u) ≫ u) := by
  have ha := readsL₂_adjoint h
  intro W
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, κ.map_comp]
  rw [ha W, h W, hL W]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end SymPlGH.Evaluation.Odd.Fine
