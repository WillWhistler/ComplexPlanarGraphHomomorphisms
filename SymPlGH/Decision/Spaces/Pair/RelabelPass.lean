module

public import SymPlGH.Decision.Spaces.Pair.RelabelData

/-!
# The passages along a relabelling word functor

See Lemma 43.2. The passages of symmetric words through letters and words are
composites of the supplied swaps and passages with associators and unitors; a relabelling word
functor carries them to the passages of the image data (`RelabelFunctor.on_passLetter`,
`RelabelFunctor.on_pass`, `RelabelFunctor.on_passSym`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words

universe u v u' v'

/-- Closes the identifications of readings of general words, relabelled or not, with tensor
products of symmetric words, remainders and letters. -/
syntax "relabel_word_ident" : tactic
macro_rules
  | `(tactic| relabel_word_ident) => `(tactic| first
      | rfl
      | exact real_symW _ _ _
      | exact real_remW _ _ _
      | exact real_symR _ _ _ _ _
      | exact real_remR _ _ _ _ _
      | (refine congrArg₂ (· ⊗ ·) ?_ ?_ <;> relabel_word_ident))

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K']
variable {dK : MonoidalDagger K} {dK' : MonoidalDagger K'}
variable {κ Λ κ' Λ' : Type} {eΛ : Λ ≃ Λ'} {eκ : κ ≃ κ'}
variable {R : κ → K} {D : Λ → K} {R' : κ' → K'} {D' : Λ' → K'}

namespace RelabelFunctor

section Comp

variable {L L' : Type} {V : L → K} {W : L' → K'} {σ : L → L'} (Φ : RelabelFunctor dK dK' V W σ)

/-- `on_comp` with the middle word and its objects given, the identifications found by `relabel_word_ident`. -/
theorem on_comp_at (Y : Word L) (B : K) (B' : K') (hB : real V Y = B := by relabel_word_ident)
    (hB' : real W (wmap σ Y) = B' := by relabel_word_ident) {X Z : Word L} {A E : K} {A' E' : K'}
    {hA : real V X = A} {hE : real V Z = E} {hA' : real W (wmap σ X) = A'}
    {hE' : real W (wmap σ Z) = E'} {f : A ⟶ B} {g : B ⟶ E} :
    Φ.on hA hE hA' hE' (f ≫ g) = Φ.on hA hB hA' hB' f ≫ Φ.on hB hE hB' hE' g :=
  Φ.on_comp hA hB hE hA' hB' hE' f g

end Comp

variable (Φ : RelabelFunctor dK dK' (gl R D) (gl R' D') (Sum.map eΛ eκ))
  (P : LetterPassages κ Λ R D)

/-- A relabelling word functor sends the passage of a symmetric letter to the relabelled passage. -/
theorem on_letter (a : Λ) (L : Λ ⊕ κ) :
    Φ.on (X := .tensor (.letter (.inl a)) (.letter L)) (Y := .tensor (.letter L) (.letter (.inl a)))
      rfl rfl rfl rfl (P.letter a L) = (P.mapR Φ).letter (eΛ a) (Sum.map eΛ eκ L) := by
  rw [Φ.on_rfl]
  cases L with
  | inl b => exact (P.swap_mapR Φ a b).symm
  | inr l => exact (P.remPass_mapR Φ a l).symm

/-- Relabelling sends the passage of a symmetric word past a letter to the relabelled passage. -/
theorem on_passLetter (L : Λ ⊕ κ) : ∀ U : Word Λ,
    Φ.on (X := .tensor (symW κ U) (.letter L)) (Y := .tensor (.letter L) (symW κ U))
      (congrArg (· ⊗ gl R D L) (real_symW R D U)) (congrArg (gl R D L ⊗ ·) (real_symW R D U))
      (congrArg (· ⊗ gl R' D' (Sum.map eΛ eκ L)) (real_symR eΛ eκ R' D' U))
      (congrArg (gl R' D' (Sum.map eΛ eκ L) ⊗ ·) (real_symR eΛ eκ R' D' U))
      (P.passLetter U L) = (P.mapR Φ).passLetter (wmap eΛ U) (Sum.map eΛ eκ L)
  | .empty => by
    show Φ.on _ _ _ _ ((λ_ _).hom ≫ (ρ_ _).inv) = (λ_ _).hom ≫ (ρ_ _).inv
    rw [Φ.on_comp_at (.letter L) (gl R D L) (gl R' D' (Sum.map eΛ eκ L)), Φ.on_leftUnitor,
      Φ.on_rightUnitor_inv]
  | .letter a => Φ.on_letter P a L
  | .tensor U₁ U₂ => by
    have ih₁ := on_passLetter L U₁
    have ih₂ := on_passLetter L U₂
    show Φ.on _ _ _ _ ((α_ _ _ _).hom ≫ real D U₁ ◁ P.passLetter U₂ L ≫ (α_ _ _ _).inv ≫
      P.passLetter U₁ L ▷ real D U₂ ≫ (α_ _ _ _).hom) = (α_ _ _ _).hom ≫
        real D' (wmap eΛ U₁) ◁ (P.mapR Φ).passLetter (wmap eΛ U₂) (Sum.map eΛ eκ L) ≫
        (α_ _ _ _).inv ≫ (P.mapR Φ).passLetter (wmap eΛ U₁) (Sum.map eΛ eκ L) ▷
          real D' (wmap eΛ U₂) ≫ (α_ _ _ _).hom
    rw [Φ.on_comp_at (.tensor (symW κ U₁) (.tensor (symW κ U₂) (.letter L)))
        (real D U₁ ⊗ (real D U₂ ⊗ gl R D L))
        (real D' (wmap eΛ U₁) ⊗ (real D' (wmap eΛ U₂) ⊗ gl R' D' (Sum.map eΛ eκ L))),
      Φ.on_comp_at (.tensor (symW κ U₁) (.tensor (.letter L) (symW κ U₂)))
        (real D U₁ ⊗ (gl R D L ⊗ real D U₂))
        (real D' (wmap eΛ U₁) ⊗ (gl R' D' (Sum.map eΛ eκ L) ⊗ real D' (wmap eΛ U₂))),
      Φ.on_comp_at (.tensor (.tensor (symW κ U₁) (.letter L)) (symW κ U₂))
        ((real D U₁ ⊗ gl R D L) ⊗ real D U₂)
        ((real D' (wmap eΛ U₁) ⊗ gl R' D' (Sum.map eΛ eκ L)) ⊗ real D' (wmap eΛ U₂)),
      Φ.on_comp_at (.tensor (.tensor (.letter L) (symW κ U₁)) (symW κ U₂))
        ((gl R D L ⊗ real D U₁) ⊗ real D U₂)
        ((gl R' D' (Sum.map eΛ eκ L) ⊗ real D' (wmap eΛ U₁)) ⊗ real D' (wmap eΛ U₂)),
      Φ.on_associator (X := symW κ U₁) (Y := symW κ U₂) (Z := .letter L), Φ.on_whiskerLeft, ih₂, Φ.on_associator_inv, Φ.on_whiskerRight, ih₁,
      Φ.on_associator]
    all_goals relabel_word_ident

/-- Relabelling sends the passage of a symmetric word past a symmetric word to the relabelled
    passage. -/
theorem on_passSym (W : Word Λ) : ∀ B : Word Λ,
    Φ.on (X := .tensor (symW κ W) (symW κ B)) (Y := .tensor (symW κ B) (symW κ W))
      (A' := real D' (wmap eΛ W) ⊗ real D' (wmap eΛ B))
      (B' := real D' (wmap eΛ B) ⊗ real D' (wmap eΛ W))
      (by relabel_word_ident) (by relabel_word_ident) (by relabel_word_ident) (by relabel_word_ident) (passSym P W B) =
      passSym (P.mapR Φ) (wmap eΛ W) (wmap eΛ B)
  | .empty => by
    show Φ.on _ _ _ _ ((ρ_ _).hom ≫ (λ_ _).inv) = (ρ_ _).hom ≫ (λ_ _).inv
    rw [Φ.on_comp_at (symW κ W) (real D W) (real D' (wmap eΛ W)), Φ.on_rightUnitor,
      Φ.on_leftUnitor_inv]
    all_goals relabel_word_ident
  | .letter b => Φ.on_passLetter P (.inl b) W
  | .tensor B₁ B₂ => by
    have ih₁ := on_passSym W B₁
    have ih₂ := on_passSym W B₂
    show Φ.on _ _ _ _ ((α_ _ _ _).inv ≫ passSym P W B₁ ▷ real D B₂ ≫ (α_ _ _ _).hom ≫
      real D B₁ ◁ passSym P W B₂ ≫ (α_ _ _ _).inv) = _
    rw [Φ.on_comp_at (.tensor (.tensor (symW κ W) (symW κ B₁)) (symW κ B₂))
        ((real D W ⊗ real D B₁) ⊗ real D B₂)
        ((real D' (wmap eΛ W) ⊗ real D' (wmap eΛ B₁)) ⊗ real D' (wmap eΛ B₂)),
      Φ.on_comp_at (.tensor (.tensor (symW κ B₁) (symW κ W)) (symW κ B₂))
        ((real D B₁ ⊗ real D W) ⊗ real D B₂)
        ((real D' (wmap eΛ B₁) ⊗ real D' (wmap eΛ W)) ⊗ real D' (wmap eΛ B₂)),
      Φ.on_comp_at (.tensor (symW κ B₁) (.tensor (symW κ W) (symW κ B₂)))
        (real D B₁ ⊗ (real D W ⊗ real D B₂))
        (real D' (wmap eΛ B₁) ⊗ (real D' (wmap eΛ W) ⊗ real D' (wmap eΛ B₂))),
      Φ.on_comp_at (.tensor (symW κ B₁) (.tensor (symW κ B₂) (symW κ W)))
        (real D B₁ ⊗ (real D B₂ ⊗ real D W))
        (real D' (wmap eΛ B₁) ⊗ (real D' (wmap eΛ B₂) ⊗ real D' (wmap eΛ W))),
      Φ.on_associator_inv (X := symW κ W) (Y := symW κ B₁) (Z := symW κ B₂),
      Φ.on_whiskerRight, ih₁,
      Φ.on_associator (X := symW κ B₁) (Y := symW κ W) (Z := symW κ B₂),
      Φ.on_whiskerLeft, ih₂,
      Φ.on_associator_inv (X := symW κ B₁) (Y := symW κ B₂) (Z := symW κ W)]
    all_goals first | rfl | relabel_word_ident

/-- Relabelling sends the passage of a symmetric word past a general word to the relabelled
    passage. -/
theorem on_pass (U : Word Λ) : ∀ X : Word (Λ ⊕ κ),
    Φ.on (X := .tensor (symW κ U) X) (Y := .tensor X (symW κ U))
      (A' := real D' (wmap eΛ U) ⊗ real (gl R' D') (wmap (Sum.map eΛ eκ) X))
      (B' := real (gl R' D') (wmap (Sum.map eΛ eκ) X) ⊗ real D' (wmap eΛ U))
      (by relabel_word_ident) (by relabel_word_ident) (by relabel_word_ident) (by relabel_word_ident) (P.pass U X) =
      (P.mapR Φ).pass (wmap eΛ U) (wmap (Sum.map eΛ eκ) X)
  | .empty => by
    show Φ.on _ _ _ _ ((ρ_ _).hom ≫ (λ_ _).inv) = (ρ_ _).hom ≫ (λ_ _).inv
    rw [Φ.on_comp_at (symW κ U) (real D U) (real D' (wmap eΛ U)), Φ.on_rightUnitor,
      Φ.on_leftUnitor_inv]
    all_goals relabel_word_ident
  | .letter L => Φ.on_passLetter P L U
  | .tensor X₁ X₂ => by
    have ih₁ := on_pass U X₁
    have ih₂ := on_pass U X₂
    show Φ.on _ _ _ _ ((α_ _ _ _).inv ≫ P.pass U X₁ ▷ real (gl R D) X₂ ≫ (α_ _ _ _).hom ≫
      real (gl R D) X₁ ◁ P.pass U X₂ ≫ (α_ _ _ _).inv) = _
    rw [Φ.on_comp_at (.tensor (.tensor (symW κ U) X₁) X₂)
        ((real D U ⊗ real (gl R D) X₁) ⊗ real (gl R D) X₂)
        ((real D' (wmap eΛ U) ⊗ real (gl R' D') (wmap (Sum.map eΛ eκ) X₁)) ⊗
          real (gl R' D') (wmap (Sum.map eΛ eκ) X₂)),
      Φ.on_comp_at (.tensor (.tensor X₁ (symW κ U)) X₂)
        ((real (gl R D) X₁ ⊗ real D U) ⊗ real (gl R D) X₂)
        ((real (gl R' D') (wmap (Sum.map eΛ eκ) X₁) ⊗ real D' (wmap eΛ U)) ⊗
          real (gl R' D') (wmap (Sum.map eΛ eκ) X₂)),
      Φ.on_comp_at (.tensor X₁ (.tensor (symW κ U) X₂))
        (real (gl R D) X₁ ⊗ (real D U ⊗ real (gl R D) X₂))
        (real (gl R' D') (wmap (Sum.map eΛ eκ) X₁) ⊗
          (real D' (wmap eΛ U) ⊗ real (gl R' D') (wmap (Sum.map eΛ eκ) X₂))),
      Φ.on_comp_at (.tensor X₁ (.tensor X₂ (symW κ U)))
        (real (gl R D) X₁ ⊗ (real (gl R D) X₂ ⊗ real D U))
        (real (gl R' D') (wmap (Sum.map eΛ eκ) X₁) ⊗
          (real (gl R' D') (wmap (Sum.map eΛ eκ) X₂) ⊗ real D' (wmap eΛ U))),
      Φ.on_associator_inv (X := symW κ U) (Y := X₁) (Z := X₂),
      Φ.on_whiskerRight, ih₁,
      Φ.on_associator (X := X₁) (Y := symW κ U) (Z := X₂),
      Φ.on_whiskerLeft, ih₂,
      Φ.on_associator_inv (X := X₁) (Y := X₂) (Z := symW κ U)]
    all_goals first | rfl | relabel_word_ident

end RelabelFunctor

end SymPlGH.Decision.Spaces.Pair
