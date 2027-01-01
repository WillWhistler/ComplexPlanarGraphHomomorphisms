module

public import SymPlGH.Decision.Spaces.Words.Relabel

/-!
# Passing a symmetric suffix through a word

Lemma 43.2, arbitrary contexts: the choice of order gives the exact factorization
`E_{iU;X} = (E_{i;X} 1_U)(1_i c_{U,X})`, since when the next letter passes a suffix `B U` it passes `U` first,
then `B`, and all new outputs precede `U`. Here this is used in the form needed below: reading `X` from
`R_i (W U)` and reading `X` from `R_i W` with `U` passed through `X` (`passSuffix`) differ by maps of `H`
(`passSuffix_mem`), and the same for a plain suffix `U` (`passPlain_mem`).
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
variable {𝒮 : SymmetricSpaces D d} {bs : RemainderMaps κ Λ R D} {P : LetterPassages κ Λ R D}
  {E : Decompositions κ Λ R D} {gens : ∀ U V : Word Λ, Set (real D U ⟶ real D V)}

variable (P) in
/-- Pass the suffix `U` of `R_i (W U)` through the general word `X`. -/
def passSuffix (i : Option κ) (W U : Word Λ) (X : Word (Λ ⊕ κ)) :
    normal R D i (.tensor W U) ⊗ real (gl R D) X ⟶ (normal R D i W ⊗ real (gl R D) X) ⊗ real D U :=
  𝟙 _ ⊗≫ (rem R i ◁ real D W ◁ P.pass U X) ⊗≫ 𝟙 _

/-- **Reading from `R_i (W U)` and from `R_i W` with `U` passed through.** -/
theorem passSuffix_mem (ch : AppendChecks 𝒮 bs P E gens) :
    ∀ (X : Word (Λ ⊕ κ)) (i : Option κ) (W U : Word Λ), ∀ q ∈ enc P E X i (.tensor W U),
      ∀ q₀ ∈ enc P E X i W, d.adjoint q.2.2 ≫ passSuffix P i W U X ≫ q₀.2.2 ▷ real D U ≫
        (α_ _ _ _).hom ∈ H 𝒮 bs q.1 q.2.1 q₀.1 (.tensor q₀.2.1 U)
  | .empty, i, W, U, q, hq, q₀, hq₀ => by
    simp only [enc, List.mem_singleton] at hq hq₀
    subst hq hq₀
    have e : d.adjoint (ρ_ (normal R D i (.tensor W U))).hom ≫ passSuffix P i W U .empty ≫
        (ρ_ (normal R D i W)).hom ▷ real D U ≫ (α_ _ _ _).hom = rem R i ◁ 𝟙 _ := by
      simp only [passSuffix, LetterPassages.pass, d.adjoint_rightUnitor]
      monoidal
    simp only
    rw [e]
    exact whiskerLeft_mem i (𝒮.id_mem _)
  | .letter (.inl a), i, W, U, q, hq, q₀, hq₀ => by
    simp only [enc, List.mem_singleton] at hq hq₀
    subst hq hq₀
    have hU := (LetterPassages.passLetter_unitary ch.unitary U (.inl a)).2
    have hW := (LetterPassages.passLetter_unitary ch.unitary W (.inl a)).2
    have e : d.adjoint ((α_ _ _ _).hom ≫ rem R i ◁ P.passLetter (.tensor W U) (.inl a)) ≫
        passSuffix P i W U (.letter (.inl a)) ≫
          ((α_ _ _ _).hom ≫ rem R i ◁ P.passLetter W (.inl a)) ▷ real D U ≫ (α_ _ _ _).hom =
        rem R i ◁ (α_ (gl R D (.inl a)) (real D W) (real D U)).inv := by
      calc _ = 𝟙 (rem R i ⊗ (gl R D (.inl a) ⊗ (real D W ⊗ real D U))) ⊗≫
              (rem R i ◁ (d.adjoint (P.passLetter W (.inl a)) ▷ real D U)) ⊗≫
                (rem R i ◁ real D W ◁ (d.adjoint (P.passLetter U (.inl a)) ≫ P.passLetter U (.inl a))) ⊗≫
                  (rem R i ◁ (P.passLetter W (.inl a) ▷ real D U)) ⊗≫
                    𝟙 (rem R i ⊗ ((gl R D (.inl a) ⊗ real D W) ⊗ real D U)) := by
            have hc : P.passLetter (.tensor W U) (.inl a) = (α_ _ _ _).hom ≫
                real D W ◁ P.passLetter U (.inl a) ≫ (α_ _ _ _).inv ≫
                  P.passLetter W (.inl a) ▷ real D U ≫ (α_ _ _ _).hom := rfl
            simp only [passSuffix, LetterPassages.pass, hc, d.adjoint_comp, d.adjoint_whiskerLeft,
              d.adjoint_whiskerRight, d.adjoint_associator, adjoint_associator_inv',
              MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
            monoidal
        _ = 𝟙 (rem R i ⊗ (gl R D (.inl a) ⊗ (real D W ⊗ real D U))) ⊗≫
              (rem R i ◁ ((d.adjoint (P.passLetter W (.inl a)) ≫ P.passLetter W (.inl a)) ▷ real D U)) ⊗≫
                𝟙 (rem R i ⊗ ((gl R D (.inl a) ⊗ real D W) ⊗ real D U)) := by
            rw [hU, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id]
            simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
            monoidal
        _ = _ := by
            rw [hW, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]
            monoidal
    simp only
    rw [e]
    exact whiskerLeft_mem i (𝒮.assoc_inv_mem _ _ _)
  | .letter (.inr l), i, W, U, q, hq, q₀, hq₀ => by
    obtain ⟨x, hx, rfl⟩ := mem_enc_rem P E hq
    obtain ⟨y, hy, rfl⟩ := mem_enc_rem P E hq₀
    have hU := (LetterPassages.passLetter_unitary ch.unitary U (.inr l)).2
    have hW := (LetterPassages.passLetter_unitary ch.unitary W (.inr l)).2
    have e : d.adjoint (trans P (.tensor W U) x) ≫ passSuffix P i W U (.letter (.inr l)) ≫
        trans P W y ▷ real D U ≫ (α_ _ _ _).hom =
        extend (U := .tensor x.2.1 (.tensor W U)) (W := x.2.1) (Z := y.2.1) (V' := .tensor W U)
          (d.adjoint x.2.2 ≫ y.2.2) (𝟙 _) ≫ rem R y.1 ◁ (α_ _ _ _).inv := by
      calc _ = 𝟙 (rem R x.1 ⊗ (real D x.2.1 ⊗ (real D W ⊗ real D U))) ⊗≫
              (d.adjoint x.2.2 ▷ (real D W ⊗ real D U)) ⊗≫
              (rem R i ◁ (d.adjoint (P.passLetter W (.inr l)) ▷ real D U)) ⊗≫
                (rem R i ◁ real D W ◁ (d.adjoint (P.passLetter U (.inr l)) ≫ P.passLetter U (.inr l))) ⊗≫
                  (rem R i ◁ (P.passLetter W (.inr l) ▷ real D U)) ⊗≫
                    (y.2.2 ▷ real D W ▷ real D U) ⊗≫
                    𝟙 (rem R y.1 ⊗ ((real D y.2.1 ⊗ real D W) ⊗ real D U)) := by
            have hc : P.passLetter (.tensor W U) (.inr l) = (α_ _ _ _).hom ≫
                real D W ◁ P.passLetter U (.inr l) ≫ (α_ _ _ _).inv ≫
                  P.passLetter W (.inr l) ▷ real D U ≫ (α_ _ _ _).hom := rfl
            simp only [trans, passSuffix, LetterPassages.pass, hc, d.adjoint_comp, d.adjoint_whiskerLeft,
              d.adjoint_whiskerRight, d.adjoint_associator, adjoint_associator_inv',
              MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
            monoidal
        _ = 𝟙 (rem R x.1 ⊗ (real D x.2.1 ⊗ (real D W ⊗ real D U))) ⊗≫
              (d.adjoint x.2.2 ▷ (real D W ⊗ real D U)) ⊗≫
              (rem R i ◁ ((d.adjoint (P.passLetter W (.inr l)) ≫ P.passLetter W (.inr l)) ▷ real D U)) ⊗≫
                    (y.2.2 ▷ real D W ▷ real D U) ⊗≫
                    𝟙 (rem R y.1 ⊗ ((real D y.2.1 ⊗ real D W) ⊗ real D U)) := by
            rw [hU, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id]
            simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
            monoidal
        _ = _ := by
            rw [hW, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]
            simp only [extend, MonoidalCategory.comp_whiskerRight]
            monoidal
    simp only
    rw [e]
    exact whiskerLeft_comp_mem (𝒮.assoc_inv_mem _ _ _)
      (extend_mem (ch.range i l x hx y hy) (𝒮.id_mem _))
  | .tensor X₁ X₂, i, W, U, q, hq, q₀, hq₀ => by
    simp only [enc, List.mem_flatMap, List.mem_map] at hq hq₀
    obtain ⟨p, hp, r, hr, rfl⟩ := hq
    obtain ⟨p₀, hp₀, r₀, hr₀, rfl⟩ := hq₀
    have h₁ := passSuffix_mem ch X₁ i W U p hp p₀ hp₀
    have hiso := enc_isometry ch.unitary ch.isometric X₂ p₀.1 (.tensor p₀.2.1 U)
    simp only [IsIsometryList] at hiso
    set h₁' := d.adjoint p.2.2 ≫ passSuffix P i W U X₁ ≫ p₀.2.2 ▷ real D U ≫ (α_ _ _ _).hom
    have e : d.adjoint ((α_ _ _ _).inv ≫ p.2.2 ▷ real (gl R D) X₂ ≫ r.2.2) ≫
        passSuffix P i W U (.tensor X₁ X₂) ≫
          ((α_ _ _ _).inv ≫ p₀.2.2 ▷ real (gl R D) X₂ ≫ r₀.2.2) ▷ real D U ≫ (α_ _ _ _).hom =
        d.adjoint r.2.2 ≫ h₁' ▷ real (gl R D) X₂ ≫ passSuffix P p₀.1 p₀.2.1 U X₂ ≫
          r₀.2.2 ▷ real D U ≫ (α_ _ _ _).hom := by
      calc _ = 𝟙 (rem R r.1 ⊗ real D r.2.1) ⊗≫ d.adjoint r.2.2 ⊗≫
              (d.adjoint p.2.2 ▷ real (gl R D) X₂) ⊗≫
                ((rem R i ◁ real D W ◁ P.pass U X₁) ▷ real (gl R D) X₂) ⊗≫
                  ((normal R D i W ⊗ real (gl R D) X₁) ◁ P.pass U X₂ ≫
                    p₀.2.2 ▷ (real (gl R D) X₂ ⊗ real D U)) ⊗≫
                    (r₀.2.2 ▷ real D U) ⊗≫ 𝟙 (rem R r₀.1 ⊗ (real D r₀.2.1 ⊗ real D U)) := by
            simp only [passSuffix, LetterPassages.pass, d.adjoint_comp, d.adjoint_whiskerRight,
              adjoint_associator_inv', MonoidalCategory.comp_whiskerRight,
              MonoidalCategory.whiskerLeft_comp, Category.assoc]
            monoidal
        _ = _ := by
            rw [whisker_exchange]
            simp only [h₁', passSuffix, MonoidalCategory.comp_whiskerRight, Category.assoc]
            monoidal
    simp only
    rw [e, show d.adjoint r.2.2 ≫ h₁' ▷ real (gl R D) X₂ ≫ passSuffix P p₀.1 p₀.2.1 U X₂ ≫
        r₀.2.2 ▷ real D U ≫ (α_ _ _ _).hom =
        d.adjoint r.2.2 ≫ h₁' ▷ real (gl R D) X₂ ≫ 𝟙 _ ≫ passSuffix P p₀.1 p₀.2.1 U X₂ ≫
          r₀.2.2 ▷ real D U ≫ (α_ _ _ _).hom by simp, ← hiso]
    simp only [list_sum_comp, comp_list_sum, Category.assoc]
    refine list_sum_mem _ _ _ fun s hs => ?_
    have f₁ := appendGood_of_mem ch X₂ h₁ r hr s hs
    have f₂ := passSuffix_mem ch X₂ p₀.1 p₀.2.1 U s hs r₀ hr₀
    have := Words.comp_mem ch.pairs f₁ f₂
    simpa only [Category.assoc] using this

end SymPlGH.Decision.Spaces.Words
