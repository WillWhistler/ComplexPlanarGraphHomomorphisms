module

public import SymPlGH.Decision.Spaces.Words.Remainder

/-!
# Prefixing a remainder

See Lemma 43.2, second prefix operation:
prefix a map `g : R_m U → R_{m'} W` by `R_i` and apply `e_{im}`, `e_{im'}` on
the first pair at both ends (`pre`). On `1_m f` this gives `(e_{im}^* e_{im'}) f`
(`pre_whiskerLeft`), in `H` when the range blocks of `e` are (`RangeTests`); on
`b` it is the prefix test of `b` tensored by the suffix (`pre_term`), in `H`
when that test passes (`PrefixTests`). Hence prefixing keeps `H`
(`pre_mem`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Words

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C}

/-- Prefix `g : R_m U → R_{m'} W` by `R_i` and apply the blocks `x`, `y` of
`e_{im}`, `e_{im'}` at both ends. -/
def pre {i : Option κ} {m m' : κ} {U W : Word Λ} (x : Block R D (rem R i ⊗ gl R D (.inr m)))
    (y : Block R D (rem R i ⊗ gl R D (.inr m')))
    (g : gl R D (.inr m) ⊗ real D U ⟶ gl R D (.inr m') ⊗ real D W) :
    normal R D x.1 (.tensor x.2.1 U) ⟶ normal R D y.1 (.tensor y.2.1 W) :=
  (α_ _ _ _).inv ≫ d.adjoint x.2.2 ▷ real D U ≫ (α_ _ _ _).hom ≫ rem R i ◁ g ≫ (α_ _ _ _).inv ≫
    y.2.2 ▷ real D W ≫ (α_ _ _ _).hom

/-- Prefixing is additive. -/
theorem pre_add {i : Option κ} {m m' : κ} {U W : Word Λ} (x : Block R D (rem R i ⊗ gl R D (.inr m)))
    (y : Block R D (rem R i ⊗ gl R D (.inr m'))) (g g' : gl R D (.inr m) ⊗ real D U ⟶ gl R D (.inr m') ⊗ real D W) :
    pre (d := d) x y (g + g') = pre (d := d) x y g + pre (d := d) x y g' := by
  simp [pre]

/-- Prefixing commutes with scalars. -/
theorem pre_smul {i : Option κ} {m m' : κ} {U W : Word Λ} (x : Block R D (rem R i ⊗ gl R D (.inr m)))
    (y : Block R D (rem R i ⊗ gl R D (.inr m'))) (c : ℂ) (g : gl R D (.inr m) ⊗ real D U ⟶ gl R D (.inr m') ⊗ real D W) :
    pre (d := d) x y (c • g) = c • pre (d := d) x y g := by
  simp [pre]

/-- Prefixing zero gives zero. -/
theorem pre_zero {i : Option κ} {m m' : κ} {U W : Word Λ} (x : Block R D (rem R i ⊗ gl R D (.inr m)))
    (y : Block R D (rem R i ⊗ gl R D (.inr m'))) :
    pre (d := d) x y (0 : gl R D (.inr m) ⊗ real D U ⟶ gl R D (.inr m') ⊗ real D W) = 0 := by
  simp [pre]

/-- Prefixing a term is the extended prefixed term. -/
theorem pre_term {i : Option κ} {m m' : κ} {B U W : Word Λ}
    (x : Block R D (rem R i ⊗ gl R D (.inr m))) (y : Block R D (rem R i ⊗ gl R D (.inr m')))
    (b : gl R D (.inr m) ⊗ real D B ⟶ gl R D (.inr m')) (s : real D U ⟶ real D B ⊗ real D W) :
    pre (d := d) x y (term (i := some m) (j := some m') b s) =
      extend (U := .tensor x.2.1 U) (W := .tensor x.2.1 B) (Z := .tensor y.2.1 .empty) (V' := W) (pre (d := d) x y (b ≫ (ρ_ _).inv))
        (real D x.2.1 ◁ s ≫ (α_ _ _ _).inv) ≫
        rem R y.1 ◁ ((ρ_ (real D y.2.1)).hom ▷ real D W) := by
  have e1 : pre (d := d) x y (term (i := some m) (j := some m') b s) =
      𝟙 (normal R D x.1 (.tensor x.2.1 U)) ⊗≫
        (d.adjoint x.2.2 ▷ real D U ≫ (rem R i ⊗ gl R D (.inr m)) ◁ s) ⊗≫
          (rem R i ◁ (b ▷ real D W)) ⊗≫ (y.2.2 ▷ real D W) ⊗≫ 𝟙 (normal R D y.1 (.tensor y.2.1 W)) := by
    simp only [pre, term]
    monoidal
  rw [e1, ← whisker_exchange]
  simp only [extend, pre]
  monoidal

/-- Prefixing a whiskered map is the extended block composite. -/
theorem pre_whiskerLeft {i : Option κ} {m : κ} {U W : Word Λ}
    (x y : Block R D (rem R i ⊗ gl R D (.inr m))) (f : real D U ⟶ real D W) :
    pre (d := d) x y (gl R D (.inr m) ◁ f) =
      extend (U := .tensor x.2.1 U) (V' := W) (d.adjoint x.2.2 ≫ y.2.2) (real D x.2.1 ◁ f) := by
  have e1 : pre (d := d) x y (gl R D (.inr m) ◁ f) =
      𝟙 (normal R D x.1 (.tensor x.2.1 U)) ⊗≫
        (d.adjoint x.2.2 ▷ real D U ≫ (rem R i ⊗ gl R D (.inr m)) ◁ f) ⊗≫
          (y.2.2 ▷ real D W) ⊗≫ 𝟙 (normal R D y.1 (.tensor y.2.1 W)) := by
    simp only [pre]
    monoidal
  rw [e1, ← whisker_exchange]
  simp only [extend]
  monoidal

variable (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D) (E : Decompositions κ Λ R D)

/-- The range blocks `e^* e` of each supplied isometry lie in `H`. -/
def RangeTests : Prop :=
  ∀ (i : Option κ) (m : κ), ∀ x ∈ E.blocks i m, ∀ y ∈ E.blocks i m,
    d.adjoint x.2.2 ≫ y.2.2 ∈ H 𝒮 bs x.1 x.2.1 y.1 y.2.1

/-- The prefix tests: prefixing each listed `b : R_m B → R_{m'}` by `R_i`
and applying `e_{im}`, `e_{im'}` gives maps in `H`. -/
def PrefixTests : Prop :=
  ∀ (i : Option κ) {m m' : κ} (b : bs.idx (some m) (some m')), ∀ x ∈ E.blocks i m,
    ∀ y ∈ E.blocks i m', pre (d := d) x y (bHat (bs.map b)) ∈
      H 𝒮 bs x.1 (.tensor x.2.1 (bs.word b)) y.1 (.tensor y.2.1 .empty)

variable {𝒮 bs E}

/-- **Prefixing a remainder keeps `H`.** -/
theorem pre_mem (range : RangeTests 𝒮 bs E) (pfx : PrefixTests 𝒮 bs E) {i : Option κ}
    {m m' : κ} {U W : Word Λ} {g : normal R D (some m) U ⟶ normal R D (some m') W}
    (hg : g ∈ H 𝒮 bs (some m) U (some m') W) {x : Block R D (rem R i ⊗ gl R D (.inr m))}
    (hx : x ∈ E.blocks i m) {y : Block R D (rem R i ⊗ gl R D (.inr m'))} (hy : y ∈ E.blocks i m') :
    pre (d := d) x y g ∈ H 𝒮 bs x.1 (.tensor x.2.1 U) y.1 (.tensor y.2.1 W) := by
  refine Submodule.span_induction (p := fun g _ => pre (d := d) x y g ∈
    H 𝒮 bs x.1 (.tensor x.2.1 U) y.1 (.tensor y.2.1 W)) ?_ ?_ ?_ ?_ hg
  · rintro _ (⟨b, s, hs, rfl⟩ | ⟨h, s, hs, rfl⟩)
    · have e := pre_term (d := d) x y (bs.map b) s
      rw [e]
      exact whiskerLeft_comp_mem (𝒮.whiskerRight_mem (𝒮.rightUnitor_mem _) _)
        (extend_mem (pfx i b x hx y hy)
          (𝒮.comp_mem (𝒮.whiskerLeft_mem _ hs) (𝒮.assoc_inv_mem _ _ _)))
    · cases Option.some.inj h
      have e : pre (d := d) x y (term (B := .empty) (ρ_ (rem R (some m))).hom s) =
          extend (U := .tensor x.2.1 U) (V' := W) (d.adjoint x.2.2 ≫ y.2.2)
            (real D x.2.1 ◁ (s ≫ (λ_ _).hom)) := by
        rw [term_rho]; exact pre_whiskerLeft x y _
      change pre (d := d) x y (term (B := .empty) (ρ_ (rem R (some m))).hom s) ∈ _
      rw [e]
      exact extend_mem (range i m x hx y hy)
        (𝒮.whiskerLeft_mem _ (𝒮.comp_mem hs (𝒮.leftUnitor_mem _)))
  · rw [pre_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [pre_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [pre_smul]; exact Submodule.smul_mem _ c ha

end SymPlGH.Decision.Spaces.Words
