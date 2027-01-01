module

public import SymPlGH.Decision.Spaces.Words.Context

/-!
# Relabelling the symmetric suffix of a normal word

See Lemma 43.2. A
unitary symmetric map `σ : U' → U''` is *compatible* when the cabled
passages of `U'` and `U''` through every letter correspond under `σ`
(`Compat`); coherence maps and their whiskerings are compatible. The
encodings starting at `R_i U'` and at `R_i U''` then correspond block by
block, with compatible maps on the outputs (`enc_relabel`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Spaces.Words

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C}
variable (𝒮 : SymmetricSpaces D d) (P : LetterPassages κ Λ R D)

/-- A unitary symmetric map under which the cabled passages correspond. -/
def Compat {U' U'' : Word Λ} (σ : real D U' ⟶ real D U'') : Prop :=
  σ ∈ 𝒮.S U' U'' ∧ IsUnitary d σ ∧ ∀ L : Λ ⊕ κ,
    P.passLetter U'' L = d.adjoint σ ▷ gl R D L ≫ P.passLetter U' L ≫ gl R D L ◁ σ

variable {𝒮 P}

/-- Compatible maps are closed under left whiskering. -/
theorem compat_tensorLeft (B : Word Λ) {U' U'' : Word Λ} {σ : real D U' ⟶ real D U''}
    (hσ : Compat 𝒮 P σ) : Compat 𝒮 P (U' := .tensor B U') (U'' := .tensor B U'') (real D B ◁ σ) := by
  refine ⟨𝒮.whiskerLeft_mem B hσ.1, LetterPassages.isUnitary_whiskerLeft _ hσ.2.1, fun L => ?_⟩
  change LetterPassages.cable _ (.tensor B U'') = _
  simp only [LetterPassages.cable]
  change _ ≫ real D B ◁ P.passLetter U'' L ≫ _ = _
  rw [hσ.2.2 L]
  calc (α_ _ _ _).hom ≫ real D B ◁ (d.adjoint σ ▷ gl R D L ≫ P.passLetter U' L ≫ gl R D L ◁ σ) ≫
        (α_ _ _ _).inv ≫ P.passLetter B L ▷ real D U'' ≫ (α_ _ _ _).hom
      = 𝟙 ((real D B ⊗ real D U'') ⊗ gl R D L) ⊗≫ (real D B ◁ (d.adjoint σ ▷ gl R D L)) ⊗≫
          (real D B ◁ P.passLetter U' L) ⊗≫
            ((real D B ⊗ gl R D L) ◁ σ ≫ P.passLetter B L ▷ real D U'') ⊗≫
              𝟙 (gl R D L ⊗ (real D B ⊗ real D U'')) := by monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [LetterPassages.passLetter, LetterPassages.cable, d.adjoint_whiskerLeft]
        monoidal

/-- The inverse left unitor is compatible with the relabelling. -/
theorem compat_leftUnitor_inv (U : Word Λ) :
    Compat 𝒮 P (U' := U) (U'' := .tensor .empty U) (λ_ (real D U)).inv := by
  refine ⟨𝒮.leftUnitor_inv_mem U, LetterPassages.isUnitary_leftUnitor_inv _, fun L => ?_⟩
  have h : d.adjoint (λ_ (real D U)).inv = (λ_ (real D U)).hom := by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  rw [h]
  change LetterPassages.cable _ (.tensor .empty U) = _
  simp only [LetterPassages.cable]
  monoidal

/-- **The encodings at two compatible suffixes correspond.** -/
theorem enc_relabel (E : Decompositions κ Λ R D) :
    ∀ (X : Word (Λ ⊕ κ)) (i : Option κ) {U' U'' : Word Λ} {σ : real D U' ⟶ real D U''},
      Compat 𝒮 P σ → ∀ q ∈ enc P E X i U', ∃ (V'' : Word Λ) (τ : real D q.2.1 ⟶ real D V''),
        Compat 𝒮 P τ ∧ (⟨q.1, V'', d.adjoint ((rem R i ◁ σ) ▷ real (gl R D) X) ≫ q.2.2 ≫ rem R q.1 ◁ τ⟩ :
          Block R D (normal R D i U'' ⊗ real (gl R D) X)) ∈ enc P E X i U''
  | .empty, i, U', U'', σ, hσ, q, hq => by
    simp only [enc, List.mem_singleton] at hq
    subst hq
    refine ⟨U'', σ, hσ, ?_⟩
    simp only [enc, List.mem_singleton, d.adjoint_whiskerRight, d.adjoint_whiskerLeft]
    congr 2
    rw [MonoidalCategory.rightUnitor_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp, hσ.2.1.2,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  | .letter (.inl a), i, U', U'', σ, hσ, q, hq => by
    simp only [enc, List.mem_singleton] at hq
    subst hq
    refine ⟨.tensor (.letter a) U'', real D (.letter a) ◁ σ, compat_tensorLeft _ hσ, ?_⟩
    simp only [enc, List.mem_singleton]
    congr 2
    rw [hσ.2.2 (.inl a)]
    simp only [d.adjoint_whiskerRight, d.adjoint_whiskerLeft, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    monoidal
  | .letter (.inr l), i, U', U'', σ, hσ, q, hq => by
    simp only [enc, List.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    refine ⟨.tensor x.2.1 U'', real D x.2.1 ◁ σ, compat_tensorLeft _ hσ, ?_⟩
    simp only [enc, List.mem_map]
    refine ⟨x, hx, ?_⟩
    congr 2
    rw [hσ.2.2 (.inr l)]
    calc _ = 𝟙 ((rem R i ⊗ real D U'') ⊗ gl R D (.inr l)) ⊗≫
          (rem R i ◁ (d.adjoint σ ▷ gl R D (.inr l))) ⊗≫
          (rem R i ◁ P.passLetter U' (.inr l)) ⊗≫ ((rem R i ⊗ gl R D (.inr l)) ◁ σ ≫ x.2.2 ▷ real D U'') ⊗≫
            𝟙 (rem R x.1 ⊗ (real D x.2.1 ⊗ real D U'')) := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          monoidal
      _ = _ := by
          rw [whisker_exchange]
          simp only [d.adjoint_whiskerRight, d.adjoint_whiskerLeft, MonoidalCategory.whiskerLeft_comp,
            Category.assoc]
          monoidal
  | .tensor X₁ X₂, i, U', U'', σ, hσ, q, hq => by
    simp only [enc, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨p, hp, r, hr, rfl⟩ := hq
    obtain ⟨Vp, τp, hτp, hp''⟩ := enc_relabel E X₁ i hσ p hp
    obtain ⟨Vr, τr, hτr, hr''⟩ := enc_relabel E X₂ p.1 hτp r hr
    refine ⟨Vr, τr, hτr, ?_⟩
    simp only [enc, List.mem_flatMap, List.mem_map]
    refine ⟨_, hp'', _, hr'', ?_⟩
    simp only
    congr 2
    have hu := hτp.2.1.1
    simp only [d.adjoint_whiskerRight, MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc (rem R p.1 ◁ τp) (d.adjoint (rem R p.1 ◁ τp)),
      show (rem R p.1 ◁ τp ≫ d.adjoint (rem R p.1 ◁ τp)) = 𝟙 _ from by
      rw [d.adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, hu,
        MonoidalCategory.whiskerLeft_id], MonoidalCategory.id_whiskerRight, Category.id_comp]
    monoidal

end SymPlGH.Decision.Spaces.Words
