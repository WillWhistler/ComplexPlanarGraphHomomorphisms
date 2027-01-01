module

public import SymPlGH.Decision.Spaces.Words.Basic

/-!
# Composition and adjoints in the spaces `H`

Lemma 43.2, the spaces `H` and the first paragraph of the proof of the
word lemma. With the tested pairs `b'(b 1_{B'})` in `H` (`TestedPairs`), `H` is
closed under composition (`comp_mem`): in composing two terms, interchange
the second symmetric map with the first `b` on disjoint factors; the composite
is the tested pair tensored with the output suffix, after a symmetric map
(`term_comp_term`). With every `b*` in `H` (`TestedAdjoints`), `H` is closed
under adjoints (`adjoint_mem`, by `adjoint_term`).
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

/-- The tested pair `b'(b 1_{B'})` of two supplied maps, as a map
`R_i (B B') → R_k 1`. -/
def pair {i j k : Option κ} {B B' : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j)
    (b' : rem R j ⊗ real D B' ⟶ rem R k) : normal R D i (.tensor B B') ⟶ normal R D k .empty :=
  (α_ _ _ _).inv ≫ b ▷ real D B' ≫ b' ≫ (ρ_ (rem R k)).inv

/-- `b*` of a supplied map, as a map `R_j 1 → R_i B`. -/
def star' {i j : Option κ} {B : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j) :
    normal R D j .empty ⟶ normal R D i B :=
  (ρ_ (rem R j)).hom ≫ d.adjoint b

/-- The adjoint of the inverse associator is the associator. -/
theorem adjoint_associator_inv' (X Y Z : C) : d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator, d.adjoint_adjoint]

variable (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D)

/-- The tests of Lemma 43.2 that every pair `b'(b 1_{B'})` lies in `H`. -/
def TestedPairs : Prop :=
  ∀ {i j k : Option κ} (x : bs.idx i j) (y : bs.idx j k),
    pair (bs.map x) (bs.map y) ∈ H 𝒮 bs i (.tensor (bs.word x) (bs.word y)) k .empty

/-- The tests of Lemma 43.2 that every `b*` lies in `H`. -/
def TestedAdjoints : Prop :=
  ∀ {i j : Option κ} (x : bs.idx i j), star' (d := d) (bs.map x) ∈ H 𝒮 bs j .empty i (bs.word x)

variable {𝒮 bs}

/-- The composite of two terms is the extended pair term of the composed states. -/
theorem term_comp_term {i j k : Option κ} {B B' U V V' : Word Λ}
    (b : rem R i ⊗ real D B ⟶ rem R j) (b' : rem R j ⊗ real D B' ⟶ rem R k)
    (s : real D U ⟶ real D B ⊗ real D V) (s' : real D V ⟶ real D B' ⊗ real D V') :
    term b s ≫ term b' s' =
      extend (V' := V') (pair b b') (s ≫ real D B ◁ s' ≫ (α_ _ _ _).inv) ≫
        rem R k ◁ (λ_ (real D V')).hom := by
  simp only [term, extend, pair, Category.assoc]
  rw [← whisker_exchange_assoc]
  monoidal

/-- **Closure under composition** (word lemma, Lemma 43.2). -/
theorem comp_mem (pairs : TestedPairs 𝒮 bs) {i j k : Option κ} {U V V' : Word Λ}
    {h : normal R D i U ⟶ normal R D j V} {h' : normal R D j V ⟶ normal R D k V'}
    (hh : h ∈ H 𝒮 bs i U j V) (hh' : h' ∈ H 𝒮 bs j V k V') : h ≫ h' ∈ H 𝒮 bs i U k V' := by
  refine Submodule.span_induction₂ (p := fun h h' _ _ => h ≫ h' ∈ H 𝒮 bs i U k V')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh hh'
  · rintro _ _ (⟨x, s, hs, rfl⟩ | ⟨rfl, s, hs, rfl⟩) (⟨y, s', hs', rfl⟩ | ⟨rfl, s', hs', rfl⟩)
    · rw [term_comp_term]
      refine whiskerLeft_comp_mem (𝒮.leftUnitor_mem _) (extend_mem (pairs x y) ?_)
      exact 𝒮.comp_mem hs (𝒮.comp_mem (𝒮.whiskerLeft_mem _ hs') (𝒮.assoc_inv_mem _ _ _))
    · rw [term_rho]
      exact whiskerLeft_comp_mem (𝒮.comp_mem hs' (𝒮.leftUnitor_mem _)) (term_mem x hs)
    · rw [term_rho]
      exact comp_whiskerLeft_mem (𝒮.comp_mem hs (𝒮.leftUnitor_mem _)) (term_mem y hs')
    · rw [term_rho, term_rho]
      exact comp_whiskerLeft_mem (𝒮.comp_mem hs (𝒮.leftUnitor_mem _))
        (whiskerLeft_mem _ (𝒮.comp_mem hs' (𝒮.leftUnitor_mem _)))
  · intro _ _; rw [Limits.zero_comp]; exact Submodule.zero_mem _
  · intro _ _; rw [Limits.comp_zero]; exact Submodule.zero_mem _
  · intro a b c _ _ _ ha hb; rw [Preadditive.add_comp]; exact Submodule.add_mem _ ha hb
  · intro a b c _ _ _ ha hb; rw [Preadditive.comp_add]; exact Submodule.add_mem _ ha hb
  · intro r a b _ _ ha; rw [Linear.smul_comp]; exact Submodule.smul_mem _ r ha
  · intro r a b _ _ ha; rw [Linear.comp_smul]; exact Submodule.smul_mem _ r ha

/-- The adjoint of a term is the extended star term of the adjoint state. -/
theorem adjoint_term {i j : Option κ} {B U V : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j)
    (s : real D U ⟶ real D B ⊗ real D V) :
    d.adjoint (term b s) =
      extend (star' (d := d) b) (λ_ (real D V)).inv ≫ rem R i ◁ d.adjoint s := by
  simp only [term, extend, star', d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    adjoint_associator_inv', MonoidalCategory.comp_whiskerRight, Category.assoc]
  monoidal

/-- The adjoint of a term with the right unitor is the whiskered adjoint state. -/
theorem adjoint_rho {i : Option κ} {U V : Word Λ} (s : real D U ⟶ real D .empty ⊗ real D V) :
    d.adjoint (term (R := R) (B := .empty) (ρ_ (rem R i)).hom s) =
      rem R i ◁ ((λ_ (real D V)).inv ≫ d.adjoint s) := by
  rw [term_rho, d.adjoint_whiskerLeft, d.adjoint_comp, d.adjoint_leftUnitor]

/-- **Closure under adjoints** (word lemma, Lemma 43.2). -/
theorem adjoint_mem (adjoints : TestedAdjoints 𝒮 bs) {i j : Option κ} {U V : Word Λ}
    {h : normal R D i U ⟶ normal R D j V} (hh : h ∈ H 𝒮 bs i U j V) :
    d.adjoint h ∈ H 𝒮 bs j V i U := by
  refine Submodule.span_induction (p := fun h _ => d.adjoint h ∈ H 𝒮 bs j V i U) ?_ ?_ ?_ ?_ hh
  · rintro _ (⟨x, s, hs, rfl⟩ | ⟨rfl, s, hs, rfl⟩)
    · rw [adjoint_term]
      exact whiskerLeft_comp_mem (𝒮.adjoint_mem hs)
        (extend_mem (adjoints x) (𝒮.leftUnitor_inv_mem _))
    · rw [adjoint_rho]
      exact whiskerLeft_mem _ (𝒮.comp_mem (𝒮.leftUnitor_inv_mem _) (𝒮.adjoint_mem hs))
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ ha

end SymPlGH.Decision.Spaces.Words
