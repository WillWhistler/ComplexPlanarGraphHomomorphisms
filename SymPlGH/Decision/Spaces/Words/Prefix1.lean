module

public import SymPlGH.Decision.Spaces.Words.Slide

/-!
# Prefixing a symmetric word

See Lemma 43.2, first prefix operation:
prefix a map `g : R_l U → R_l V` by a symmetric word `W` and move it past the
first remainder at both ends by `c_{W,l}` (`pre1`). On `1_l f` this gives
`1_l 1_W f` (`pre1_whiskerLeft`); on `b` it gives `(b 1_W)(1_l c_{W,B})`
by the slides (`pre1_term`). Hence the operation keeps `H` when the
slides of the symmetric letters through the listed maps hold (`pre1_mem`).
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
variable (P : LetterPassages κ Λ R D)

/-- Prefix `g : R_l U → R_l V` by the symmetric word `W`, moved past `R_l` at
both ends. -/
def pre1 (l : κ) (W : Word Λ) {U V : Word Λ} (g : gl R D (.inr l) ⊗ real D U ⟶ gl R D (.inr l) ⊗ real D V) :
    gl R D (.inr l) ⊗ real D (.tensor W U) ⟶ gl R D (.inr l) ⊗ real D (.tensor W V) :=
  (α_ _ _ _).inv ≫ d.adjoint (P.passLetter W (.inr l)) ▷ real D U ≫ (α_ _ _ _).hom ≫
    real D W ◁ g ≫ (α_ _ _ _).inv ≫ P.passLetter W (.inr l) ▷ real D V ≫ (α_ _ _ _).hom

variable {P}

/-- Prefixing a symmetric word to a whiskered map whiskers it further. -/
theorem pre1_whiskerLeft (hP : P.Unitary d) (l : κ) (W : Word Λ) {U V : Word Λ}
    (f : real D U ⟶ real D V) :
    pre1 (d := d) P l W (gl R D (.inr l) ◁ f) = gl R D (.inr l) ◁ (real D W ◁ f) := by
  have hW := (LetterPassages.passLetter_unitary hP W (.inr l)).2
  calc pre1 (d := d) P l W (gl R D (.inr l) ◁ f)
      = 𝟙 (gl R D (.inr l) ⊗ (real D W ⊗ real D U)) ⊗≫
          (d.adjoint (P.passLetter W (.inr l)) ▷ real D U ≫ (real D W ⊗ gl R D (.inr l)) ◁ f) ⊗≫
            (P.passLetter W (.inr l) ▷ real D V) ⊗≫ 𝟙 (gl R D (.inr l) ⊗ (real D W ⊗ real D V)) := by
        simp only [pre1]
        monoidal
    _ = 𝟙 (gl R D (.inr l) ⊗ (real D W ⊗ real D U)) ⊗≫
          ((gl R D (.inr l) ⊗ real D W) ◁ f) ⊗≫
            ((d.adjoint (P.passLetter W (.inr l)) ≫ P.passLetter W (.inr l)) ▷ real D V) ⊗≫
              𝟙 (gl R D (.inr l) ⊗ (real D W ⊗ real D V)) := by
        rw [← whisker_exchange]
        simp only [MonoidalCategory.comp_whiskerRight]
        monoidal
    _ = _ := by
        rw [hW]
        simp only [MonoidalCategory.id_whiskerRight]
        monoidal

/-- Prefixing a symmetric word to a term through which it slides gives the term of the passed
    state. -/
theorem pre1_term (hP : P.Unitary d) (l : κ) (W : Word Λ) {B U V : Word Λ}
    (b : gl R D (.inr l) ⊗ real D B ⟶ gl R D (.inr l)) (hb : SlideFor P W b)
    (s : real D U ⟶ real D B ⊗ real D V) :
    pre1 (d := d) P l W (term (i := some l) (j := some l) b s) =
      term (i := some l) (j := some l) (U := .tensor W U) (V := .tensor W V) b
        (real D W ◁ s ≫ (α_ _ _ _).inv ≫ passSym P W B ▷ real D V ≫ (α_ _ _ _).hom) := by
  have hW := (LetterPassages.passLetter_unitary hP W (.inr l)).2
  simp only [SlideFor] at hb
  calc pre1 (d := d) P l W (term (i := some l) (j := some l) b s)
      = 𝟙 (gl R D (.inr l) ⊗ (real D W ⊗ real D U)) ⊗≫
          (d.adjoint (P.passLetter W (.inr l)) ▷ real D U ≫ (real D W ⊗ gl R D (.inr l)) ◁ s) ⊗≫
            ((real D W ◁ b ≫ P.passLetter W (.inr l)) ▷ real D V) ⊗≫
              𝟙 (gl R D (.inr l) ⊗ (real D W ⊗ real D V)) := by
        simp only [pre1, term]
        monoidal
    _ = 𝟙 (gl R D (.inr l) ⊗ (real D W ⊗ real D U)) ⊗≫
          ((gl R D (.inr l) ⊗ real D W) ◁ s) ⊗≫
            ((d.adjoint (P.passLetter W (.inr l)) ≫ P.passLetter W (.inr l)) ▷ (real D B ⊗ real D V)) ⊗≫
              (gl R D (.inr l) ◁ (passSym P W B ▷ real D V)) ⊗≫
                (b ▷ (real D W ⊗ real D V)) ⊗≫ 𝟙 (gl R D (.inr l) ⊗ (real D W ⊗ real D V)) := by
        rw [← whisker_exchange, hb]
        simp only [MonoidalCategory.comp_whiskerRight]
        monoidal
    _ = _ := by
        rw [hW]
        simp only [MonoidalCategory.id_whiskerRight, term]
        monoidal

variable (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D) (P)

/-- The slides of every symmetric letter through every listed map
between nontrivial remainders. -/
def SlideTests : Prop :=
  ∀ (a : Λ) {m m' : κ} (x : bs.idx (some m) (some m')), SlideFor P (.letter a) (bs.map x)

variable {𝒮 bs P}

/-- **Prefixing a symmetric word keeps `H`.** -/
theorem pre1_mem (hP : P.Unitary d) (slides : SlideTests P bs)
    (hswap : ∀ a b, P.swap a b ∈ 𝒮.S (.tensor (.letter a) (.letter b)) (.tensor (.letter b) (.letter a)))
    (l : κ) (W : Word Λ) {U V : Word Λ}
    {g : gl R D (.inr l) ⊗ real D U ⟶ gl R D (.inr l) ⊗ real D V}
    (hg : g ∈ H 𝒮 bs (some l) U (some l) V) :
    pre1 (d := d) P l W g ∈ H 𝒮 bs (some l) (.tensor W U) (some l) (.tensor W V) := by
  refine Submodule.span_induction (p := fun g _ => pre1 (d := d) P l W g ∈
    H 𝒮 bs (some l) (.tensor W U) (some l) (.tensor W V)) ?_ ?_ ?_ ?_ hg
  · rintro _ (⟨x, s, hs, rfl⟩ | ⟨h, s, hs, rfl⟩)
    · have e := pre1_term (d := d) hP l W (bs.map x) (slideFor_word (fun a => slides a x) W) s
      rw [e]
      exact term_mem x (𝒮.comp_mem (𝒮.whiskerLeft_mem _ hs) (𝒮.comp_mem (𝒮.assoc_inv_mem _ _ _)
        (𝒮.comp_mem (𝒮.whiskerRight_mem (passSym_mem hswap W _) _) (𝒮.assoc_mem _ _ _))))
    · have e : pre1 (d := d) P l W (term (B := .empty) (ρ_ (rem R (some l))).hom s) =
          gl R D (.inr l) ◁ (real D W ◁ (s ≫ (λ_ _).hom)) := by
        rw [term_rho]; exact pre1_whiskerLeft hP l W _
      change pre1 (d := d) P l W (term (B := .empty) (ρ_ (rem R (some l))).hom s) ∈ _
      rw [e]
      exact whiskerLeft_mem (some l) (𝒮.whiskerLeft_mem W (𝒮.comp_mem hs (𝒮.leftUnitor_mem _)))
  · simp [pre1]
  · intro a b _ _ ha hb
    have e : pre1 (d := d) P l W (a + b) = pre1 (d := d) P l W a + pre1 (d := d) P l W b := by
      simp [pre1]
    rw [e]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    have e : pre1 (d := d) P l W (c • a) = c • pre1 (d := d) P l W a := by simp [pre1]
    rw [e]; exact Submodule.smul_mem _ c ha

end SymPlGH.Decision.Spaces.Words
