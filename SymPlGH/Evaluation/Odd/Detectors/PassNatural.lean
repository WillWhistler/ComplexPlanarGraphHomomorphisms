module

public import SymPlGH.Evaluation.Odd.Detectors.Lifts
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Maps natural for the passages of one object, and bending (Lemma 15.16 of (a)–(b))

The proof of Lemma 15.16 for (a)–(b): bend `f^+` by the ordinary duality of `Z_T`
into an actual state `t_f` of the eligible word `Z_(T') Z_T^v`; (o) for `X` and `t_f`, unbent by
the genuine mate, gives the density law `r^+_(T')(1 ⊗ f^+) = (f^+ ⊗ U_f) r^+_T`; likewise the identity `Y → Y'`, bent
by the duality of `Y`, is an actual state `t` of the eligible word `Y' Y^v`, whose passages are `s` and the genuine
mate of `r`, and unbending `t` gives `s_X = (I ⊗ U) r_X`.

For passages `p : X ⊗ Z → Z ⊗ X` and `q : X ⊗ Z' → Z' ⊗ X` of one object `X`, a map
`g : Z → Z'` is *natural* (`PassNatural p q g`) when `q (1_X ⊗ g) = (g ⊗ 1_X) p`.

* Natural maps are closed under identities, composition and adjoints (the passages being unitary),
  under whiskering inside cabled passages, and contain the associators and unitors of cables.
* A state is transparent exactly when it is natural from the passage through the unit.
* `law_of_bent`: the unbending of the density law. If the cup `η : 1 → Tᵛ ⊗ T` of a duality of `T` (with the
  snake of `T`) passes literally through the cable of the passages through `Tᵛ` and `T`, and the
  bent state `η (1 ⊗ f)` of `Tᵛ ⊗ T'` passes the cable through `Tᵛ` and `T'` up to `1 ⊗ U` on `X`,
  then `r_T' (1_X ⊗ f) = (f ⊗ U) r_T`.
* `cap_natural_of_cup`: the genuine mate passes the second cup. If the cup `η : 1 → Wᵛ ⊗ W` passes
  the cable of `r, rᵛ` literally, then so does the cup `ε^* : 1 → W ⊗ Wᵛ` of the opposite duality
  (equivalently the cap `ε` is natural), by the two snakes and the unitarity of `r`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {X : C}

/-- **A map natural for two passages of `X`**: `q (1_X ⊗ g) = (g ⊗ 1_X) p`. -/
def PassNatural {Z Z' : C} (p : Passage d X Z) (q : Passage d X Z') (g : Z ⟶ Z') : Prop :=
  (X ◁ g) ≫ q.map = p.map ≫ (g ▷ X)

namespace PassNatural

/-- The identity is natural between a passage and itself. -/
theorem id {Z : C} (p : Passage d X Z) : PassNatural p p (𝟙 Z) := by
  simp [PassNatural]

/-- Maps natural for passages of one object compose. -/
theorem comp {Z Z' Z'' : C} {p : Passage d X Z} {q : Passage d X Z'} {r : Passage d X Z''}
    {g : Z ⟶ Z'} {h : Z' ⟶ Z''} (hg : PassNatural p q g) (hh : PassNatural q r h) :
    PassNatural p r (g ≫ h) := by
  unfold PassNatural at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hh, ← Category.assoc, hg, Category.assoc,
    comp_whiskerRight]

/-- The adjoint of a natural map is natural in the reverse direction. -/
theorem adjoint {Z Z' : C} {p : Passage d X Z} {q : Passage d X Z'} {g : Z ⟶ Z'}
    (hg : PassNatural p q g) : PassNatural q p (d.adjoint g) := by
  unfold PassNatural at *
  have e := congrArg d.adjoint hg
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight'] at e
  calc X ◁ d.adjoint g ≫ p.map
      = q.map ≫ (d.adjoint q.map ≫ X ◁ d.adjoint g) ≫ p.map := by
        simp only [← Category.assoc]; rw [q.unitary_left, Category.id_comp]
    _ = q.map ≫ d.adjoint g ▷ X := by
        rw [e, Category.assoc, p.unitary_right, Category.comp_id]

/-- Naturality for passages of one object passes to left whiskering of cables. -/
theorem whiskerLeft {Z₁ Z₂ Z₂' : C} (p : Passage d X Z₁) {q : Passage d X Z₂}
    {q' : Passage d X Z₂'} {g : Z₂ ⟶ Z₂'} (hg : PassNatural q q' g) :
    PassNatural (p.cable q) (p.cable q') (Z₁ ◁ g) := by
  unfold PassNatural at *
  simp only [Passage.cable, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hg,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle]

/-- Naturality for passages of one object passes to right whiskering of cables. -/
theorem whiskerRight {Z₁ Z₁' Z₂ : C} {p : Passage d X Z₁} {p' : Passage d X Z₁'}
    {g : Z₁ ⟶ Z₁'} (hg : PassNatural p p' g) (q : Passage d X Z₂) :
    PassNatural (p.cable q) (p'.cable q) (g ▷ Z₂) := by
  unfold PassNatural at *
  simp only [Passage.cable, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hg,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

/-- The associator is natural for cables of passages. -/
theorem associator {Z₁ Z₂ Z₃ : C} (p : Passage d X Z₁) (q : Passage d X Z₂)
    (r : Passage d X Z₃) :
    PassNatural ((p.cable q).cable r) (p.cable (q.cable r)) (α_ Z₁ Z₂ Z₃).hom := by
  unfold PassNatural
  simp only [Passage.cable]
  monoidal

/-- The left unitor is natural for the cable with the passage through the unit. -/
theorem leftUnitor {Z : C} (p : Passage d X Z) :
    PassNatural ((Passage.throughUnit X).cable p) p (λ_ Z).hom := by
  unfold PassNatural
  simp only [Passage.cable, Passage.throughUnit]
  monoidal

/-- The right unitor is natural for the cable with the passage through the unit. -/
theorem rightUnitor {Z : C} (p : Passage d X Z) :
    PassNatural (p.cable (Passage.throughUnit X)) p (ρ_ Z).hom := by
  unfold PassNatural
  simp only [Passage.cable, Passage.throughUnit]
  monoidal

end PassNatural

/-- A state is transparent exactly when it is natural from the passage through the unit. -/
theorem transparent_iff_passNatural {Z : C} (p : Passage d X Z) (s : 𝟙_ C ⟶ Z) :
    p.Transparent s ↔ PassNatural (Passage.throughUnit X) p s := by
  unfold Passage.Transparent PassNatural Passage.throughUnit
  constructor
  · intro h
    calc X ◁ s ≫ p.map = (ρ_ X).hom ≫ ((ρ_ X).inv ≫ X ◁ s ≫ p.map) := by simp
      _ = _ := by rw [h]; simp
  · intro h
    rw [h]; simp

section Bending

variable {T Td : C} (η : 𝟙_ C ⟶ Td ⊗ T) (ε : T ⊗ Td ⟶ 𝟙_ C)

/-- **Cancelling a bent cup** (the snake of `T`): maps `A, B : T ⊗ X → Y` agree once they agree
after inserting the cup `η` in front of `X`. -/
theorem eq_of_bent {Y : C} (zig : T ◁ η ≫ (α_ T Td T).inv ≫ ε ▷ T = (ρ_ T).hom ≫ (λ_ T).inv)
    {A B : T ⊗ X ⟶ Y}
    (h : (λ_ X).inv ≫ η ▷ X ≫ (α_ Td T X).hom ≫ Td ◁ A =
      (λ_ X).inv ≫ η ▷ X ≫ (α_ Td T X).hom ≫ Td ◁ B) : A = B := by
  have key : ∀ A : T ⊗ X ⟶ Y, A = T ◁ ((λ_ X).inv ≫ η ▷ X ≫ (α_ Td T X).hom ≫ Td ◁ A) ≫
      (α_ T Td Y).inv ≫ ε ▷ Y ≫ (λ_ Y).hom := by
    intro A
    have e1 : T ◁ ((λ_ X).inv ≫ η ▷ X ≫ (α_ Td T X).hom ≫ Td ◁ A) ≫ (α_ T Td Y).inv ≫ ε ▷ Y ≫
        (λ_ Y).hom = (T ◁ ((λ_ X).inv ≫ η ▷ X ≫ (α_ Td T X).hom) ≫ (α_ T Td (T ⊗ X)).inv ≫
          ε ▷ (T ⊗ X) ≫ (λ_ (T ⊗ X)).hom) ≫ A := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
    have e2 : T ◁ ((λ_ X).inv ≫ η ▷ X ≫ (α_ Td T X).hom) ≫ (α_ T Td (T ⊗ X)).inv ≫
        ε ▷ (T ⊗ X) ≫ (λ_ (T ⊗ X)).hom =
        𝟙 _ ⊗≫ (T ◁ η ≫ (α_ T Td T).inv ≫ ε ▷ T) ▷ X ⊗≫ 𝟙 _ := by monoidal
    rw [e1, e2, zig]
    have e3 : (𝟙 _ ⊗≫ ((ρ_ T).hom ≫ (λ_ T).inv) ▷ X ⊗≫ 𝟙 _ : T ⊗ X ⟶ T ⊗ X) = 𝟙 _ := by
      monoidal
    rw [e3, Category.id_comp]
  rw [key A, key B, h]

/-- **Cancelling a bent cup on an input** (the snake of `Tᵛ`): maps `N, M : A ⊗ Tᵛ → B` agree
once they agree after inserting the cup `η` behind `A` and composing. -/
theorem eq_of_curried {A B : C}
    (zag : η ▷ Td ≫ (α_ Td T Td).hom ≫ Td ◁ ε = (λ_ Td).hom ≫ (ρ_ Td).inv) {N M : A ⊗ Td ⟶ B}
    (h : (ρ_ A).inv ≫ A ◁ η ≫ (α_ A Td T).inv ≫ N ▷ T =
      (ρ_ A).inv ≫ A ◁ η ≫ (α_ A Td T).inv ≫ M ▷ T) : N = M := by
  have key : ∀ N : A ⊗ Td ⟶ B, N = ((ρ_ A).inv ≫ A ◁ η ≫ (α_ A Td T).inv ≫ N ▷ T) ▷ Td ≫
      (α_ B T Td).hom ≫ B ◁ ε ≫ (ρ_ B).hom := by
    intro N
    have e1 : ((ρ_ A).inv ≫ A ◁ η ≫ (α_ A Td T).inv ≫ N ▷ T) ▷ Td ≫ (α_ B T Td).hom ≫ B ◁ ε ≫
        (ρ_ B).hom = (((ρ_ A).inv ≫ A ◁ η ≫ (α_ A Td T).inv) ▷ Td ≫ (α_ (A ⊗ Td) T Td).hom ≫
          (A ⊗ Td) ◁ ε ≫ (ρ_ (A ⊗ Td)).hom) ≫ N := by
      simp only [comp_whiskerRight, Category.assoc]
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
    have e2 : ((ρ_ A).inv ≫ A ◁ η ≫ (α_ A Td T).inv) ▷ Td ≫ (α_ (A ⊗ Td) T Td).hom ≫
        (A ⊗ Td) ◁ ε ≫ (ρ_ (A ⊗ Td)).hom =
        𝟙 _ ⊗≫ A ◁ (η ▷ Td ≫ (α_ Td T Td).hom ≫ Td ◁ ε) ⊗≫ 𝟙 _ := by monoidal
    rw [e1, e2, zag]
    have e3 : (𝟙 _ ⊗≫ A ◁ ((λ_ Td).hom ≫ (ρ_ Td).inv) ⊗≫ 𝟙 _ : A ⊗ Td ⟶ A ⊗ Td) = 𝟙 _ := by
      monoidal
    rw [e3, Category.id_comp]
  rw [key N, key M, h]

/-- **The unbending of the density law of the proof of Lemma 15.16**: if the cup `η` of a duality of `T`
passes literally through the cable of the passages through `Tᵛ` and `T`, and the bent state
`η (1 ⊗ f)` of `Tᵛ ⊗ T'` passes the cable through `Tᵛ` and `T'` as `t ⊗ U`, then
`r_T' (1_X ⊗ f) = (f ⊗ U) r_T`. -/
theorem law_of_bent {T T' Td : C} {rT : Passage d X T} {rT' : Passage d X T'}
    {rTd : Passage d X Td} (η : 𝟙_ C ⟶ Td ⊗ T) (ε : T ⊗ Td ⟶ 𝟙_ C)
    (zig : T ◁ η ≫ (α_ T Td T).inv ≫ ε ▷ T = (ρ_ T).hom ≫ (λ_ T).inv)
    (hη : PassNatural (Passage.throughUnit X) (rTd.cable rT) η) (f : T ⟶ T') (U : X ⟶ X)
    (hU : X ◁ (η ≫ Td ◁ f) ≫ (rTd.cable rT').map =
      (ρ_ X).hom ≫ (λ_ X).inv ≫ (η ≫ Td ◁ f) ▷ X ≫ (Td ⊗ T') ◁ U) :
    X ◁ f ≫ rT'.map = rT.map ≫ f ▷ X ≫ T' ◁ U := by
  have hη' := hη
  unfold PassNatural Passage.cable Passage.throughUnit at hη'
  have h1 : X ◁ η ≫ (α_ X Td T).inv ≫ rTd.map ▷ T ≫ (α_ Td X T).hom =
      (ρ_ X).hom ≫ (λ_ X).inv ≫ η ▷ X ≫ (α_ Td T X).hom ≫ Td ◁ d.adjoint rT.map := by
    calc _ = (X ◁ η ≫ (α_ X Td T).inv ≫ rTd.map ▷ T ≫ (α_ Td X T).hom ≫ Td ◁ rT.map ≫
          (α_ Td T X).inv) ≫ (α_ Td T X).hom ≫ Td ◁ d.adjoint rT.map := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
            rT.unitary_left, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      _ = _ := by rw [hη']; simp only [Category.assoc]
  have hL : X ◁ (η ≫ Td ◁ f) ≫ (rTd.cable rT').map =
      (X ◁ η ≫ (α_ X Td T).inv ≫ rTd.map ▷ T ≫ (α_ Td X T).hom) ≫ Td ◁ (X ◁ f ≫ rT'.map) ≫
        (α_ Td T' X).inv := by
    simp only [Passage.cable, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc]
  have hR : (η ≫ Td ◁ f) ▷ X ≫ (Td ⊗ T') ◁ U =
      η ▷ X ≫ (α_ Td T X).hom ≫ Td ◁ (f ▷ X ≫ T' ◁ U) ≫ (α_ Td T' X).inv := by
    monoidal
  rw [hL, h1, hR] at hU
  have key : (λ_ X).inv ≫ η ▷ X ≫ (α_ Td T X).hom ≫
      Td ◁ (d.adjoint rT.map ≫ X ◁ f ≫ rT'.map) =
      (λ_ X).inv ≫ η ▷ X ≫ (α_ Td T X).hom ≫ Td ◁ (f ▷ X ≫ T' ◁ U) := by
    have e := congrArg (fun k => (ρ_ X).inv ≫ k ≫ (α_ Td T' X).hom) hU
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc] at e
    simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc] using e
  have hA := eq_of_bent η ε zig key
  calc X ◁ f ≫ rT'.map = rT.map ≫ (d.adjoint rT.map ≫ X ◁ f ≫ rT'.map) := by
        rw [← Category.assoc rT.map, rT.unitary_left, Category.id_comp]
    _ = _ := by rw [hA]

/-- **The genuine mate passes the second cup**: if the cup `η : 1 → Wᵛ ⊗ W` passes the cable of
the passages `rᵛ`, `r` literally, then the cap `ε : W ⊗ Wᵛ → 1` is natural for the cable of `r`,
`rᵛ` and the passage through the unit. -/
theorem cap_natural_of_cup {W Wd : C} (η : 𝟙_ C ⟶ Wd ⊗ W) (ε : W ⊗ Wd ⟶ 𝟙_ C)
    (zig : W ◁ η ≫ (α_ W Wd W).inv ≫ ε ▷ W = (ρ_ W).hom ≫ (λ_ W).inv)
    (zag : η ▷ Wd ≫ (α_ Wd W Wd).hom ≫ Wd ◁ ε = (λ_ Wd).hom ≫ (ρ_ Wd).inv)
    (r : Passage d X W) (rd : Passage d X Wd)
    (h : PassNatural (Passage.throughUnit X) (rd.cable r) η) :
    PassNatural (r.cable rd) (Passage.throughUnit X) ε := by
  have h' := h
  unfold PassNatural Passage.cable Passage.throughUnit at h'
  have hc : X ◁ η ≫ (α_ X Wd W).inv ≫ rd.map ▷ W =
      (ρ_ X).hom ≫ (λ_ X).inv ≫ η ▷ X ≫ (α_ Wd W X).hom ≫ Wd ◁ d.adjoint r.map ≫
        (α_ Wd X W).inv := by
    calc _ = (X ◁ η ≫ (α_ X Wd W).inv ≫ rd.map ▷ W ≫ (α_ Wd X W).hom ≫ Wd ◁ r.map ≫
          (α_ Wd W X).inv) ≫ (α_ Wd W X).hom ≫ Wd ◁ d.adjoint r.map ≫ (α_ Wd X W).inv := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            r.unitary_left, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id,
            Category.comp_id]
      _ = _ := by rw [h']; simp only [Category.assoc]
  let N : (X ⊗ W) ⊗ Wd ⟶ X :=
    (α_ X W Wd).hom ≫ (r.cable rd).map ≫ ε ▷ X ≫ (λ_ X).hom
  let M : (X ⊗ W) ⊗ Wd ⟶ X := (α_ X W Wd).hom ≫ X ◁ ε ≫ (ρ_ X).hom
  have hM : (ρ_ (X ⊗ W)).inv ≫ (X ⊗ W) ◁ η ≫ (α_ (X ⊗ W) Wd W).inv ≫ M ▷ W = 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ X ◁ (W ◁ η ≫ (α_ W Wd W).inv ≫ ε ▷ W) ⊗≫ 𝟙 (X ⊗ W) := by
          simp only [M]; monoidal
      _ = 𝟙 _ := by rw [zig]; monoidal
  have hN : (ρ_ (X ⊗ W)).inv ≫ (X ⊗ W) ◁ η ≫ (α_ (X ⊗ W) Wd W).inv ≫ N ▷ W = 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ ((X ⊗ W) ◁ η ≫ r.map ▷ (Wd ⊗ W)) ⊗≫ W ◁ (rd.map ▷ W) ⊗≫
          ε ▷ (X ⊗ W) ⊗≫ 𝟙 (X ⊗ W) := by
          simp only [N, Passage.cable]; monoidal
      _ = 𝟙 _ ⊗≫ r.map ▷ 𝟙_ C ⊗≫ W ◁ (X ◁ η ≫ (α_ X Wd W).inv ≫ rd.map ▷ W) ⊗≫
          ε ▷ (X ⊗ W) ⊗≫ 𝟙 (X ⊗ W) := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ r.map ▷ 𝟙_ C ⊗≫ (W ◁ η) ▷ X ⊗≫
          ((W ⊗ Wd) ◁ d.adjoint r.map ≫ ε ▷ (X ⊗ W)) ⊗≫ 𝟙 (X ⊗ W) := by
          rw [hc]; monoidal
      _ = 𝟙 _ ⊗≫ r.map ▷ 𝟙_ C ⊗≫ (W ◁ η ≫ (α_ W Wd W).inv ≫ ε ▷ W) ▷ X ⊗≫
          d.adjoint r.map ⊗≫ 𝟙 (X ⊗ W) := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (r.map ≫ d.adjoint r.map) ⊗≫ 𝟙 (X ⊗ W) := by
          rw [zig]; monoidal
      _ = 𝟙 _ := by rw [r.unitary_left]; monoidal
  have hNM : N = M := eq_of_curried η ε zag (hN.trans hM.symm)
  unfold PassNatural Passage.throughUnit
  have e := congrArg (fun k => (α_ X W Wd).inv ≫ k ≫ (λ_ X).inv) hNM
  simp only [N, M, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at e
  rw [e]

end Bending

end SymPlGH.Evaluation.Odd.Detectors
