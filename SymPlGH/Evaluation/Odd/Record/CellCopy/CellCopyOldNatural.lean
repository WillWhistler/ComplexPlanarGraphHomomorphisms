module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinIdent
public import SymPlGH.Evaluation.Odd.Fine.LtensorAbsorb
public import SymPlGH.Evaluation.Odd.Fine.BankTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The old cable is natural for the maps the strand passes naturally (Section 15)

Lemma 15.16 (the passage of a lift through a word, natural for the actual maps of the words),
Section 15 (every full chain passes the unit literally), Lemma 15.16 (the pins of the points of
positive rank in a word of `V` and `Vᵛ`; in these coordinates the passage is the `K′`-passage), Lemma 13.19.

At an abstract reading (a transport `T` taking composites to products and tensor products to the two tensor rules
through unitary passages `c W` of the reference):

* `passInMat_adj_eq`: the lift passing the frame beside a word is the adjoint of the passage of the reference past the
  lift beside the word;
* `pairsRead_mul_rtensor_one`, `ltensor_id_mul_pairsRead`: a transported passage absorbs the transport of the identity
  of the moved word on both sides;
* `pairsOld_natural`: **the old cable `Ĉ_W Π_X` is natural for every map `f : A ⟶ B` of words that the strand passes
  naturally**, `Old_B (1 ⊗ T f) = (T f ⊗ 1) Old_A`.

For a state `s : 𝟙 ⟶ U` passed literally by the strand and `f = λ⁻¹ ≫ (s ▷ X)` this is the transparency of the old
cable for the transport of `s` beside `X`: the cable through `U ⊗ X` after the transported state is the transported
state after the cable through `X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Plain

variable {X Z Y Y' W : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y'] [Fintype W] [DecidableEq W]

/-- **The lift passing the frame beside a word is the adjoint of the passage of the reference past the lift**, beside
the word. -/
theorem passInMat_adj_eq (c : Matrix (Z × X) (X × Z) ℂ) :
    (cᴴ ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X Z Y).symm (Equiv.prodAssoc Z X Y).symm =
      (passInMat c Y)ᴴ := by
  ext ⟨x, z, y⟩ ⟨z', x', y'⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, passInMat,
    Matrix.of_apply, Equiv.prodAssoc_symm_apply, star_mul', Matrix.one_apply]
  by_cases h : y' = y
  · subst h; simp
  · simp [h, Ne.symm h]

/-- A matrix read on reassociated rows, then multiplied. -/
theorem rows_submatrix_mul {A A' N N' : Type} [Fintype N] (e : A' → A) (M : Matrix A N ℂ) (P : Matrix N N' ℂ) :
    M.submatrix e id * P = (M * P).submatrix e id := by
  ext a n
  simp [Matrix.mul_apply]

/-- **The right tensor rule read on reassociated rows** is the Kronecker product with the identity. -/
theorem rtensorMat_mul_submatrix_assoc {N : Type} (g : Matrix (X × Y') (X × Y) ℂ) (M : Matrix (X × (Y × W)) N ℂ) :
    (rtensorMat g W * M).submatrix (Equiv.prodAssoc X Y' W) id =
      (g ⊗ₖ (1 : Matrix W W ℂ)) * M.submatrix (Equiv.prodAssoc X Y W) id := by
  ext ⟨⟨x, y'⟩, w⟩ n
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, rtensorMat, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Equiv.prodAssoc_apply, id, Fintype.sum_prod_type]

end Plain

section Generic

variable {Ca : Type*} [Category Ca] [MonoidalCategory Ca] [Preadditive Ca] [Linear ℂ Ca]
  [MonoidalPreadditive Ca] [MonoidalLinear ℂ Ca] {La : Type} {fa : La → Ca} {k : ℕ} {Wd : Type}
  (Yt : Wd → Type) [∀ w, Fintype (Yt w)] [∀ w, DecidableEq (Yt w)]
  (bw : Detectors.Alpha.AWords fa → Wd)
  (T : ∀ {U W : Detectors.Alpha.AWords fa}, (U ⟶ W) →
    Matrix (Fin k × Yt (bw W)) (Fin k × Yt (bw U)) ℂ)
  (ae : ∀ A B : Detectors.Alpha.AWords fa, Yt (bw (A ⊗ B)) ≃ Yt (bw A) × Yt (bw B))
  (c : ∀ W : Detectors.Alpha.AWords fa, Matrix (Yt (bw W) × Fin k) (Fin k × Yt (bw W)) ℂ)
  (hcomp : ∀ {U U' W : Detectors.Alpha.AWords fa} (g : U ⟶ U') (h : U' ⟶ W),
    T (g ≫ h) = T h * T g)
  (hten : ∀ {A B A' B' : Detectors.Alpha.AWords fa} (g : A ⟶ A') (h : B ⟶ B'),
    (T (g ⊗ₘ h)).submatrix ((Equiv.refl (Fin k)).prodCongr (ae A' B').symm)
      ((Equiv.refl (Fin k)).prodCongr (ae A B).symm) = ltensorMat (c A') (T h) * rtensorMat (T g) (Yt (bw B)))
  (hten' : ∀ {A B A' B' : Detectors.Alpha.AWords fa} (g : A ⟶ A') (h : B ⟶ B'),
    (T (g ⊗ₘ h)).submatrix ((Equiv.refl (Fin k)).prodCongr (ae A' B').symm)
      ((Equiv.refl (Fin k)).prodCongr (ae A B).symm) = rtensorMat (T g) (Yt (bw B')) * ltensorMat (c A) (T h))

include hcomp in
/-- The transport of a composite, read on pairs. -/
theorem pairsRead_comp {A B A' B' A'' B'' : Detectors.Alpha.AWords fa} (g : A ⊗ B ⟶ A' ⊗ B')
    (h : A' ⊗ B' ⟶ A'' ⊗ B'') :
    pairsRead Yt bw T ae (g ≫ h) = pairsRead Yt bw T ae h * pairsRead Yt bw T ae g := by
  unfold pairsRead
  beta_reduce
  rw [hcomp]
  exact (Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (Fin k)).prodCongr (ae A' B').symm) _).symm

include hcomp hten hten' in
/-- **A transported passage absorbs the transport of the identity of the moved word on its source.** -/
theorem pairsRead_mul_rtensor_one (Z U : Detectors.Alpha.AWords fa) {A B : Detectors.Alpha.AWords fa}
    (g : Z ⊗ U ⟶ A ⊗ B) :
    pairsRead Yt bw T ae g * rtensorMat (T (𝟙 Z)) (Yt (bw U)) = pairsRead Yt bw T ae g := by
  have h1 : pairsRead Yt bw T ae g = pairsRead Yt bw T ae g * pairsRead Yt bw T ae (𝟙 Z ⊗ₘ 𝟙 U) := by
    rw [← pairsRead_comp Yt bw T ae hcomp, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  have hl : pairsRead Yt bw T ae (𝟙 Z ⊗ₘ 𝟙 U) = ltensorMat (c Z) (T (𝟙 U)) * rtensorMat (T (𝟙 Z)) (Yt (bw U)) :=
    hten (𝟙 Z) (𝟙 U)
  have idm : T (𝟙 Z) * T (𝟙 Z) = T (𝟙 Z) := by rw [← hcomp, Category.comp_id]
  calc pairsRead Yt bw T ae g * rtensorMat (T (𝟙 Z)) (Yt (bw U))
      = pairsRead Yt bw T ae g * ltensorMat (c Z) (T (𝟙 U)) *
          (rtensorMat (T (𝟙 Z)) (Yt (bw U)) * rtensorMat (T (𝟙 Z)) (Yt (bw U))) := by
        conv_lhs => rw [h1, hl]
        simp only [Matrix.mul_assoc]
    _ = pairsRead Yt bw T ae g := by
        rw [← rtensorMat_mul, idm, Matrix.mul_assoc, ← hl, ← h1]

include hcomp hten in
/-- **A transported passage absorbs the transport of the identity of the moved word on its target.** -/
theorem ltensor_id_mul_pairsRead (A Z : Detectors.Alpha.AWords fa) (hcA : c A * (c A)ᴴ = 1)
    {U V : Detectors.Alpha.AWords fa} (g : U ⊗ V ⟶ A ⊗ Z) :
    ltensorMat (c A) (T (𝟙 Z)) * pairsRead Yt bw T ae g = pairsRead Yt bw T ae g := by
  have h1 : pairsRead Yt bw T ae g = pairsRead Yt bw T ae (𝟙 A ⊗ₘ 𝟙 Z) * pairsRead Yt bw T ae g := by
    rw [← pairsRead_comp Yt bw T ae hcomp, MonoidalCategory.id_tensorHom_id, Category.comp_id]
  have hl : pairsRead Yt bw T ae (𝟙 A ⊗ₘ 𝟙 Z) = ltensorMat (c A) (T (𝟙 Z)) * rtensorMat (T (𝟙 A)) (Yt (bw Z)) :=
    hten (𝟙 A) (𝟙 Z)
  have idm : T (𝟙 Z) * T (𝟙 Z) = T (𝟙 Z) := by rw [← hcomp, Category.comp_id]
  calc ltensorMat (c A) (T (𝟙 Z)) * pairsRead Yt bw T ae g
      = (ltensorMat (c A) (T (𝟙 Z)) * ltensorMat (c A) (T (𝟙 Z))) * rtensorMat (T (𝟙 A)) (Yt (bw Z)) *
          pairsRead Yt bw T ae g := by
        conv_lhs => rw [h1, hl]
        simp only [Matrix.mul_assoc]
    _ = pairsRead Yt bw T ae g := by
        rw [ltensorMat_mul_of_unitary (c A) hcA, idm, ← hl, ← h1]

include hcomp hten hten' in
/-- **The old cable is natural for every map of words that the strand passes naturally** (Section 15): for
`f : A ⟶ B` with `(Z ◁ f) ≫ p B = p A ≫ (f ▷ Z)`, the old cable `Ĉ_W (Π_X ⊗ 1)` with `Π_X = (c Z)ᴴ` satisfies
`Old_B (1 ⊗ T f) = (T f ⊗ 1) Old_A`. -/
theorem pairsOld_natural (Z A B : Detectors.Alpha.AWords fa) (p : ∀ W, Z ⊗ W ⟶ W ⊗ Z) (f : A ⟶ B)
    (hcZ : c Z * (c Z)ᴴ = 1) (hcA : c A * (c A)ᴴ = 1)
    (hnat : (Z ◁ f) ≫ p B = p A ≫ (f ▷ Z)) :
    pairsLetterPass Yt bw T ae Z p B * ((c Z)ᴴ ⊗ₖ (1 : Matrix (Yt (bw B)) (Yt (bw B)) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ) ⊗ₖ T f) =
      (T f ⊗ₖ (1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ)) *
        (pairsLetterPass Yt bw T ae Z p A * ((c Z)ᴴ ⊗ₖ (1 : Matrix (Yt (bw A)) (Yt (bw A)) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) := by
  have eL : ∀ W, pairsLetterPass Yt bw T ae Z p W =
      (pairsRead Yt bw T ae (p W)).submatrix (Equiv.prodAssoc _ _ _) id := fun W => by
    unfold pairsLetterPass pairsRead
    rw [Matrix.submatrix_submatrix]
    rfl
  -- the frame passage beside a word moves the transported map past the lift
  have hF : (passInMat (c Z) (Yt (bw B)))ᴴ * ((1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ) ⊗ₖ T f) =
      ltensorMat (c Z) (T f) * (passInMat (c Z) (Yt (bw A)))ᴴ := by
    unfold ltensorMat
    rw [Matrix.mul_assoc _ (passInMat (c Z) (Yt (bw A))), passInMat_mul_adj (c Z) hcZ, Matrix.mul_one]
  -- the passage after the whiskered map is the whiskered map after the passage
  have hW : pairsRead Yt bw T ae (p B) * ltensorMat (c Z) (T f) =
      rtensorMat (T f) (Yt (bw Z)) * pairsRead Yt bw T ae (p A) := by
    have a1 : pairsRead Yt bw T ae (𝟙 Z ⊗ₘ f) = rtensorMat (T (𝟙 Z)) (Yt (bw B)) * ltensorMat (c Z) (T f) :=
      hten' (𝟙 Z) f
    have a2 : pairsRead Yt bw T ae (f ⊗ₘ 𝟙 Z) = rtensorMat (T f) (Yt (bw Z)) * ltensorMat (c A) (T (𝟙 Z)) :=
      hten' f (𝟙 Z)
    have a3 : pairsRead Yt bw T ae ((𝟙 Z ⊗ₘ f) ≫ p B) = pairsRead Yt bw T ae (p A ≫ (f ⊗ₘ 𝟙 Z)) := by
      rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, hnat]
    rw [pairsRead_comp Yt bw T ae hcomp, pairsRead_comp Yt bw T ae hcomp, a1, a2] at a3
    calc pairsRead Yt bw T ae (p B) * ltensorMat (c Z) (T f)
        = pairsRead Yt bw T ae (p B) * rtensorMat (T (𝟙 Z)) (Yt (bw B)) * ltensorMat (c Z) (T f) := by
          rw [pairsRead_mul_rtensor_one Yt bw T ae c hcomp hten hten' Z B (p B)]
      _ = rtensorMat (T f) (Yt (bw Z)) * (ltensorMat (c A) (T (𝟙 Z)) * pairsRead Yt bw T ae (p A)) := by
          rw [Matrix.mul_assoc, a3, Matrix.mul_assoc]
      _ = _ := by rw [ltensor_id_mul_pairsRead Yt bw T ae c hcomp hten A Z hcA (p A)]
  rw [passInMat_adj_eq, passInMat_adj_eq, eL, eL, Matrix.mul_assoc, hF, ← Matrix.mul_assoc,
    rows_submatrix_mul, hW, rtensorMat_mul_submatrix_assoc, Matrix.mul_assoc]

end Generic

section State

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **A passage through tensor products passing a state literally is natural for the state beside any word**
(Section 15): if `p (U ⊗ X)` is the cable of `p U` and `p X`, and `ρ⁻¹ ≫ (Z ◁ s) ≫ p U = λ⁻¹ ≫ (s ▷ Z)`, then
`p` is natural for `λ⁻¹ ≫ (s ▷ X) : X ⟶ U ⊗ X`. -/
theorem passNatural_state_whisker {Z U X : C} (p : ∀ W, Z ⊗ W ⟶ W ⊗ Z) (s : 𝟙_ C ⟶ U)
    (hten : p (U ⊗ X) = (α_ Z U X).inv ≫ (p U ▷ X) ≫ (α_ U Z X).hom ≫ (U ◁ p X) ≫ (α_ U X Z).inv)
    (hs : (ρ_ Z).inv ≫ (Z ◁ s) ≫ p U = (λ_ Z).inv ≫ (s ▷ Z)) :
    (Z ◁ ((λ_ X).inv ≫ (s ▷ X))) ≫ p (U ⊗ X) = p X ≫ (((λ_ X).inv ≫ (s ▷ X)) ▷ Z) := by
  have hs' : (Z ◁ s) ≫ p U = (ρ_ Z).hom ≫ (λ_ Z).inv ≫ (s ▷ Z) := by
    rw [← hs, Iso.hom_inv_id_assoc]
  have e1 : (Z ◁ (s ▷ X)) ≫ (α_ Z U X).inv ≫ (p U ▷ X) =
      (α_ Z (𝟙_ C) X).inv ≫ (((ρ_ Z).hom ≫ (λ_ Z).inv) ▷ X) ≫ ((s ▷ Z) ▷ X) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, hs']
    simp only [comp_whiskerRight, Category.assoc]
  have e2 : ((s ▷ Z) ▷ X) ≫ (α_ U Z X).hom ≫ (U ◁ p X) ≫ (α_ U X Z).inv =
      (α_ (𝟙_ C) Z X).hom ≫ (λ_ (Z ⊗ X)).hom ≫ p X ≫ (λ_ (X ⊗ Z)).inv ≫ (α_ (𝟙_ C) X Z).inv ≫ ((s ▷ X) ▷ Z) := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left,
      id_whiskerLeft]
    simp only [Category.assoc]
  calc (Z ◁ ((λ_ X).inv ≫ (s ▷ X))) ≫ p (U ⊗ X)
      = (Z ◁ (λ_ X).inv) ≫ ((Z ◁ (s ▷ X)) ≫ (α_ Z U X).inv ≫ (p U ▷ X)) ≫
          (((α_ U Z X).hom ≫ (U ◁ p X) ≫ (α_ U X Z).inv)) := by
        rw [hten, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
    _ = ((Z ◁ (λ_ X).inv) ≫ (α_ Z (𝟙_ C) X).inv ≫ (((ρ_ Z).hom ≫ (λ_ Z).inv) ▷ X) ≫ (α_ (𝟙_ C) Z X).hom ≫
          (λ_ (Z ⊗ X)).hom) ≫ p X ≫ ((λ_ (X ⊗ Z)).inv ≫ (α_ (𝟙_ C) X Z).inv) ≫ ((s ▷ X) ▷ Z) := by
        rw [e1]
        simp only [Category.assoc]
        rw [e2]
    _ = p X ≫ (((λ_ X).inv ≫ (s ▷ X)) ▷ Z) := by
        have c1 : (Z ◁ (λ_ X).inv) ≫ (α_ Z (𝟙_ C) X).inv ≫ (((ρ_ Z).hom ≫ (λ_ Z).inv) ▷ X) ≫
            (α_ (𝟙_ C) Z X).hom ≫ (λ_ (Z ⊗ X)).hom = 𝟙 _ := by monoidal
        have c2 : (λ_ (X ⊗ Z)).inv ≫ (α_ (𝟙_ C) X Z).inv = (λ_ X).inv ▷ Z := by monoidal
        rw [c1, c2, Category.id_comp, comp_whiskerRight]

/-- **A cut strand passing a state literally up to its cut passes the state whiskered by a word** (Lemma 15.16): if
the passage through `U` takes the state `s` to `s ▷ Z` followed by the cut `ec`, and the passage through `X` absorbs
the cut before it, then the passage through `U ⊗ X` passes `λ⁻¹ ≫ (s ▷ X)` literally. -/
theorem passNatural_state_whisker_cut {Z U X : C} (p : ∀ W, Z ⊗ W ⟶ W ⊗ Z) (ec : Z ⟶ Z) (s : 𝟙_ C ⟶ U)
    (hten : p (U ⊗ X) = (α_ Z U X).inv ≫ (p U ▷ X) ≫ (α_ U Z X).hom ≫ (U ◁ p X) ≫ (α_ U X Z).inv)
    (hs : (ρ_ Z).inv ≫ (Z ◁ s) ≫ p U = (λ_ Z).inv ≫ (s ▷ Z) ≫ (U ◁ ec))
    (habs : (ec ▷ X) ≫ p X = p X) :
    (Z ◁ ((λ_ X).inv ≫ (s ▷ X))) ≫ p (U ⊗ X) = p X ≫ (((λ_ X).inv ≫ (s ▷ X)) ▷ Z) := by
  have hs' : (Z ◁ s) ≫ p U = (ρ_ Z).hom ≫ (λ_ Z).inv ≫ (s ▷ Z) ≫ (U ◁ ec) := by
    rw [← hs, Iso.hom_inv_id_assoc]
  have e1 : (Z ◁ (s ▷ X)) ≫ (α_ Z U X).inv ≫ (p U ▷ X) =
      (α_ Z (𝟙_ C) X).inv ≫ (((ρ_ Z).hom ≫ (λ_ Z).inv) ▷ X) ≫ ((s ▷ Z) ▷ X) ≫ ((U ◁ ec) ▷ X) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, hs']
    simp only [comp_whiskerRight, Category.assoc]
  have e3 : ((U ◁ ec) ▷ X) ≫ (α_ U Z X).hom ≫ (U ◁ p X) = (α_ U Z X).hom ≫ (U ◁ p X) := by
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, habs]
  have e2 : ((s ▷ Z) ▷ X) ≫ (α_ U Z X).hom ≫ (U ◁ p X) ≫ (α_ U X Z).inv =
      (α_ (𝟙_ C) Z X).hom ≫ (λ_ (Z ⊗ X)).hom ≫ p X ≫ (λ_ (X ⊗ Z)).inv ≫ (α_ (𝟙_ C) X Z).inv ≫ ((s ▷ X) ▷ Z) := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left,
      id_whiskerLeft]
    simp only [Category.assoc]
  calc (Z ◁ ((λ_ X).inv ≫ (s ▷ X))) ≫ p (U ⊗ X)
      = (Z ◁ (λ_ X).inv) ≫ ((Z ◁ (s ▷ X)) ≫ (α_ Z U X).inv ≫ (p U ▷ X)) ≫
          (((α_ U Z X).hom ≫ (U ◁ p X) ≫ (α_ U X Z).inv)) := by
        rw [hten, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
    _ = (Z ◁ (λ_ X).inv) ≫ (α_ Z (𝟙_ C) X).inv ≫ (((ρ_ Z).hom ≫ (λ_ Z).inv) ▷ X) ≫ ((s ▷ Z) ▷ X) ≫
          ((((U ◁ ec) ▷ X) ≫ (α_ U Z X).hom ≫ (U ◁ p X)) ≫ (α_ U X Z).inv) := by
        rw [e1]
        simp only [Category.assoc]
    _ = ((Z ◁ (λ_ X).inv) ≫ (α_ Z (𝟙_ C) X).inv ≫ (((ρ_ Z).hom ≫ (λ_ Z).inv) ▷ X) ≫ (α_ (𝟙_ C) Z X).hom ≫
          (λ_ (Z ⊗ X)).hom) ≫ p X ≫ ((λ_ (X ⊗ Z)).inv ≫ (α_ (𝟙_ C) X Z).inv) ≫ ((s ▷ X) ▷ Z) := by
        rw [e3]
        simp only [Category.assoc]
        rw [e2]
    _ = p X ≫ (((λ_ X).inv ≫ (s ▷ X)) ▷ Z) := by
        have c1 : (Z ◁ (λ_ X).inv) ≫ (α_ Z (𝟙_ C) X).inv ≫ (((ρ_ Z).hom ≫ (λ_ Z).inv) ▷ X) ≫
            (α_ (𝟙_ C) Z X).hom ≫ (λ_ (Z ⊗ X)).hom = 𝟙 _ := by monoidal
        have c2 : (λ_ (X ⊗ Z)).inv ≫ (α_ (𝟙_ C) X Z).inv = (λ_ X).inv ▷ Z := by monoidal
        rw [c1, c2, Category.id_comp, comp_whiskerRight]

end State

namespace RNatCell

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY

/-- **The old cable of a strand of the cell is natural for every map of words of all the shores that its
strand passes naturally** (Section 15): `copyOld B (1 ⊗ T f) = (T f ⊗ 1) copyOld A`. -/
theorem strandCopyOld_natural_of (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) {A B : Detectors.Alpha.AWords (FObjY)} (f : A ⟶ B)
    (hnat : (Z ◁ f) ≫ p B = p A ≫ (f ▷ Z)) :
    strandCopyOld Y Z p B * ((1 : Matrix (Fine.wordTy (YB) (copyBase Y (Z)))
        (Fine.wordTy (YB) (copyBase Y (Z))) ℂ) ⊗ₖ copyTransport Y f) =
      (copyTransport Y f ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (copyBase Y (Z)))
        (Fine.wordTy (YB) (copyBase Y (Z))) ℂ)) * strandCopyOld Y Z p A := by
  unfold strandCopyOld strandCopyLetterPass strandCopyFramePassW strandCopyFramePass
  exact pairsOld_natural (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
    (fun W => S.outer.compPass (Fine.wordCar (PcY) (copyBase Y W)) Y.O.sort Y.O.res.ι) (copyTransport_comp Y)
    (copyTransport_tensorHom_mats Y) (copyTransport_tensorHom_mats' Y) (Z) A B
    (p) f (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (copyBase Y (Z)))).2
    (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (copyBase Y A))).2 hnat

/-- **The old cable of the vacuum lift `x` of the cell is natural for every map of words of all the shores that its
strand passes naturally** (Section 15): `copyOld B (1 ⊗ T f) = (T f ⊗ 1) copyOld A`. -/
theorem copyOld_natural (x : Bool) {A B : Detectors.Alpha.AWords (FObjY)} (f : A ⟶ B)
    (hnat : (copyLiftLetter Y x ◁ f) ≫ copyStrandPassF Y x B = copyStrandPassF Y x A ≫ (f ▷ copyLiftLetter Y x)) :
    copyOld Y x B * ((1 : Matrix (Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x)))
        (Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x))) ℂ) ⊗ₖ copyTransport Y f) =
      (copyTransport Y f ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x)))
        (Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x))) ℂ)) * copyOld Y x A :=
  by kernel_exact strandCopyOld_natural_of (Z := copyLiftLetter Y x) (p := copyStrandPassF Y x) (f := f) (hnat := hnat) ..

/-- **The old cable passes a state passed literally by the strand, beside any word** (Section 15): for
`s : 𝟙 ⟶ U` with `ρ⁻¹ ≫ (Z ◁ s) ≫ p U = λ⁻¹ ≫ (s ▷ Z)` and `σ = T (λ⁻¹ ≫ (s ▷ X))`,
`copyOld (U ⊗ X) (1 ⊗ σ) = (σ ⊗ 1) copyOld X`. -/
theorem strandCopyOld_state (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (htens : CopyPassesTensor Y (Z := Z) p) {U : Detectors.Alpha.AWords (FObjY)} (X : Detectors.Alpha.AWords (FObjY))
    (s : 𝟙_ (Detectors.Alpha.AWords (FObjY)) ⟶ U)
    (hs : (ρ_ (Z)).inv ≫ (Z ◁ s) ≫ p U =
      (λ_ (Z)).inv ≫ (s ▷ Z)) :
    strandCopyOld Y Z p (U ⊗ X) * ((1 : Matrix (Fine.wordTy (YB) (copyBase Y (Z)))
        (Fine.wordTy (YB) (copyBase Y (Z))) ℂ) ⊗ₖ copyTransport Y ((λ_ X).inv ≫ (s ▷ X))) =
      (copyTransport Y ((λ_ X).inv ≫ (s ▷ X)) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (copyBase Y (Z)))
        (Fine.wordTy (YB) (copyBase Y (Z))) ℂ)) * strandCopyOld Y Z p X :=
  strandCopyOld_natural_of Y Z p ((λ_ X).inv ≫ (s ▷ X))
    (passNatural_state_whisker (p) s (htens U X) hs)

/-- **The old cable of a cut strand carries a state passed literally up to the cut** (Lemma 15.16). -/
theorem strandCopyOld_stateCut (Z : Detectors.Alpha.AWords (FObjY))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (ec : Z ⟶ Z)
    (htens : CopyPassesTensor Y (Z := Z) p) {U : Detectors.Alpha.AWords (FObjY)} (X : Detectors.Alpha.AWords (FObjY))
    (s : 𝟙_ (Detectors.Alpha.AWords (FObjY)) ⟶ U)
    (hs : (ρ_ Z).inv ≫ (Z ◁ s) ≫ p U = (λ_ Z).inv ≫ (s ▷ Z) ≫ (U ◁ ec))
    (habs : (ec ▷ X) ≫ p X = p X) :
    strandCopyOld Y Z p (U ⊗ X) * ((1 : Matrix (Fine.wordTy (YB) (copyBase Y Z))
        (Fine.wordTy (YB) (copyBase Y Z)) ℂ) ⊗ₖ copyTransport Y ((λ_ X).inv ≫ (s ▷ X))) =
      (copyTransport Y ((λ_ X).inv ≫ (s ▷ X)) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (copyBase Y Z))
        (Fine.wordTy (YB) (copyBase Y Z)) ℂ)) * strandCopyOld Y Z p X :=
  strandCopyOld_natural_of Y Z p ((λ_ X).inv ≫ (s ▷ X))
    (passNatural_state_whisker_cut p ec s (htens U X) hs habs)

/-- **The old cable passes a state passed literally by the strand, beside any word** (Section 15): for
`s : 𝟙 ⟶ U` with `ρ⁻¹ ≫ (Z ◁ s) ≫ p U = λ⁻¹ ≫ (s ▷ Z)` and `σ = T (λ⁻¹ ≫ (s ▷ X))`,
`copyOld (U ⊗ X) (1 ⊗ σ) = (σ ⊗ 1) copyOld X`. -/
theorem copyOld_state (x : Bool) {U : Detectors.Alpha.AWords (FObjY)} (X : Detectors.Alpha.AWords (FObjY))
    (s : 𝟙_ (Detectors.Alpha.AWords (FObjY)) ⟶ U)
    (hs : (ρ_ (copyLiftLetter Y x)).inv ≫ (copyLiftLetter Y x ◁ s) ≫ copyStrandPassF Y x U =
      (λ_ (copyLiftLetter Y x)).inv ≫ (s ▷ copyLiftLetter Y x)) :
    copyOld Y x (U ⊗ X) * ((1 : Matrix (Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x)))
        (Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x))) ℂ) ⊗ₖ copyTransport Y ((λ_ X).inv ≫ (s ▷ X))) =
      (copyTransport Y ((λ_ X).inv ≫ (s ▷ X)) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x)))
        (Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x))) ℂ)) * copyOld Y x X :=
  by kernel_exact strandCopyOld_state (Z := copyLiftLetter Y x) (p := copyStrandPassF Y x) (X := X) (s := s) (hs := hs) (htens := vacStrand_copyPassesTensor Y x) ..

end RNatCell

end SymPlGH.Evaluation.Odd.Record
