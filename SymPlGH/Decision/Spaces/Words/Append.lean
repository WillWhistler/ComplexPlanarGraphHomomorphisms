module

public import SymPlGH.Decision.Spaces.Words.Encode

/-!
# Appending a word to the maps of `H`

See Lemma 43.2. For a map `h : R_i U → R_j V`
and a general word `Y`, the blocks of `T_{jV,Y} (h 1_Y) T_{iU,Y}^*` are
`AppendGood` when they all lie in `H`. Proved here:

* the property is linear in `h` and closed under composition, inserting
  `T T^* = 1` at the join (`appendGood_comp`);
* it holds at the empty word (`appendGood_empty`) and at a symmetric letter
  (`appendGood_sym`: tensor on the right and conjugate by symmetric swaps);
* it passes from two words to their product (`appendGood_tensor`).

So appending a word to every member of `H` stays in `H` once appending one
remainder letter does (`appendGood_of_mem` in AppendAll).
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
variable (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D) (P : LetterPassages κ Λ R D)
  (E : Decompositions κ Λ R D)

/-- Appending the word `Y` to `h`: every block of `T_{jV,Y} (h 1_Y) T_{iU,Y}^*`
lies in `H`. -/
def AppendGood (Y : Word (Λ ⊕ κ)) {i j : Option κ} {U V : Word Λ}
    (h : normal R D i U ⟶ normal R D j V) : Prop :=
  ∀ p ∈ enc P E Y i U, ∀ q ∈ enc P E Y j V,
    d.adjoint p.2.2 ≫ h ▷ real (gl R D) Y ≫ q.2.2 ∈ H 𝒮 bs p.1 p.2.1 q.1 q.2.1

variable {𝒮 bs P E}

/-- Maps that append well are closed under addition. -/
theorem appendGood_add {Y : Word (Λ ⊕ κ)} {i j : Option κ} {U V : Word Λ}
    {h h' : normal R D i U ⟶ normal R D j V} (hh : AppendGood 𝒮 bs P E Y h)
    (hh' : AppendGood 𝒮 bs P E Y h') : AppendGood 𝒮 bs P E Y (h + h') := by
  intro p hp q hq
  rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
  exact Submodule.add_mem _ (hh p hp q hq) (hh' p hp q hq)

/-- Maps that append well are closed under scalar multiplication. -/
theorem appendGood_smul {Y : Word (Λ ⊕ κ)} {i j : Option κ} {U V : Word Λ} (c : ℂ)
    {h : normal R D i U ⟶ normal R D j V} (hh : AppendGood 𝒮 bs P E Y h) :
    AppendGood 𝒮 bs P E Y (c • h) := by
  intro p hp q hq
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  exact Submodule.smul_mem _ c (hh p hp q hq)

/-- The zero map appends well. -/
theorem appendGood_zero {Y : Word (Λ ⊕ κ)} {i j : Option κ} {U V : Word Λ} :
    AppendGood 𝒮 bs P E Y (0 : normal R D i U ⟶ normal R D j V) := by
  intro p _ q _
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  exact Submodule.zero_mem _

/-- **Composition** (inserting `T T^* = 1` at the join). -/
theorem appendGood_comp (hP : P.Unitary d) (hE : E.Isometric d) (pairs : TestedPairs 𝒮 bs)
    {Y : Word (Λ ⊕ κ)} {i j k : Option κ} {U V W : Word Λ}
    {h : normal R D i U ⟶ normal R D j V} {h' : normal R D j V ⟶ normal R D k W}
    (hh : AppendGood 𝒮 bs P E Y h) (hh' : AppendGood 𝒮 bs P E Y h') :
    AppendGood 𝒮 bs P E Y (h ≫ h') := by
  intro p hp r hr
  have hiso := enc_isometry hP hE Y j V
  simp only [IsIsometryList] at hiso
  have e : d.adjoint p.2.2 ≫ (h ≫ h') ▷ real (gl R D) Y ≫ r.2.2 =
      ((enc P E Y j V).map fun q => (d.adjoint p.2.2 ≫ h ▷ real (gl R D) Y ≫ q.2.2) ≫
        (d.adjoint q.2.2 ≫ h' ▷ real (gl R D) Y ≫ r.2.2)).sum := by
    rw [MonoidalCategory.comp_whiskerRight,
      show h ▷ real (gl R D) Y ≫ h' ▷ real (gl R D) Y =
        h ▷ real (gl R D) Y ≫ 𝟙 _ ≫ h' ▷ real (gl R D) Y by simp,
      ← hiso]
    simp only [list_sum_comp, comp_list_sum, Category.assoc]
  rw [e]
  exact list_sum_mem _ _ _ fun q hq => Words.comp_mem pairs (hh p hp q hq) (hh' q hq r hr)

/-- **The empty word.** -/
theorem appendGood_empty {i j : Option κ} {U V : Word Λ} {h : normal R D i U ⟶ normal R D j V}
    (hh : h ∈ H 𝒮 bs i U j V) : AppendGood 𝒮 bs P E .empty h := by
  intro p hp q hq
  simp only [enc, List.mem_singleton] at hp hq
  subst hp hq
  have e : d.adjoint (ρ_ (normal R D i U)).hom ≫ h ▷ real (gl R D) .empty ≫ (ρ_ _).hom = h := by
    rw [d.adjoint_rightUnitor]
    simp
  simpa only [e] using hh


/-- **Products of words**: append the first word, then the second. -/
theorem appendGood_tensor {Y₁ Y₂ : Word (Λ ⊕ κ)} {i j : Option κ} {U V : Word Λ}
    {h : normal R D i U ⟶ normal R D j V} (h₁ : AppendGood 𝒮 bs P E Y₁ h)
    (h₂ : ∀ {i' j' : Option κ} {U' V' : Word Λ} {h' : normal R D i' U' ⟶ normal R D j' V'},
      h' ∈ H 𝒮 bs i' U' j' V' → AppendGood 𝒮 bs P E Y₂ h') :
    AppendGood 𝒮 bs P E (.tensor Y₁ Y₂) h := by
  intro x hx y hy
  simp only [enc, List.mem_flatMap, List.mem_map] at hx hy
  obtain ⟨p, hp, q, hq, rfl⟩ := hx
  obtain ⟨p', hp', q', hq', rfl⟩ := hy
  have e : d.adjoint ((α_ _ _ _).inv ≫ p.2.2 ▷ real (gl R D) Y₂ ≫ q.2.2) ≫
        h ▷ real (gl R D) (.tensor Y₁ Y₂) ≫ ((α_ _ _ _).inv ≫ p'.2.2 ▷ real (gl R D) Y₂ ≫ q'.2.2) =
      d.adjoint q.2.2 ≫ (d.adjoint p.2.2 ≫ h ▷ real (gl R D) Y₁ ≫ p'.2.2) ▷ real (gl R D) Y₂ ≫
        q'.2.2 := by
    simp only [d.adjoint_comp, d.adjoint_whiskerRight, adjoint_associator_inv', Category.assoc,
      MonoidalCategory.comp_whiskerRight]
    monoidal
  simp only at e ⊢
  rw [e]
  exact h₂ (h₁ p hp p' hp') q hq q' hq'

/-- Moving a map on the symmetric output past `b`. -/
theorem term_exchange {i j : Option κ} {B : Word Λ} {Y Z : C} (b : rem R i ⊗ real D B ⟶ rem R j)
    (x : Y ⟶ real D B ⊗ Z) {Z' : C} (g : Z ⟶ Z') :
    rem R i ◁ (x ≫ real D B ◁ g) ≫ (α_ _ _ _).inv ≫ b ▷ Z' =
      rem R i ◁ x ≫ (α_ _ _ _).inv ≫ b ▷ Z ≫ rem R j ◁ g := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange]

/-- The cabled swaps are symmetric maps. -/
theorem cable_mem (hswap : ∀ a b, P.swap a b ∈ 𝒮.S (.tensor (.letter a) (.letter b))
      (.tensor (.letter b) (.letter a))) (a : Λ) :
    ∀ U : Word Λ, P.passLetter U (.inl a) ∈ 𝒮.S (.tensor U (.letter a)) (.tensor (.letter a) U)
  | .empty => 𝒮.comp_mem (𝒮.leftUnitor_mem _) (𝒮.rightUnitor_inv_mem _)
  | .letter b => by
    exact hswap b a
  | .tensor U₁ U₂ => by
    have h₁ := cable_mem hswap a U₁
    have h₂ := cable_mem hswap a U₂
    show LetterPassages.cable _ (.tensor U₁ U₂) ∈ _
    simp only [LetterPassages.cable]
    exact 𝒮.comp_mem (𝒮.assoc_mem _ _ _) (𝒮.comp_mem (𝒮.whiskerLeft_mem _ h₂)
      (𝒮.comp_mem (𝒮.assoc_inv_mem _ _ _) (𝒮.comp_mem (𝒮.whiskerRight_mem h₁ _)
        (𝒮.assoc_mem _ _ _))))

/-- Appending a symmetric letter to a term of `H` gives the term of the extended state. -/
theorem sym_term {i j : Option κ} {B U V : Word Λ} (a : Λ) (b : rem R i ⊗ real D B ⟶ rem R j)
    (s : real D U ⟶ real D B ⊗ real D V) :
    d.adjoint ((α_ _ _ _).hom ≫ rem R i ◁ P.passLetter U (.inl a)) ≫
        term b s ▷ gl R D (.inl a) ≫ ((α_ _ _ _).hom ≫ rem R j ◁ P.passLetter V (.inl a)) =
      term (U := .tensor (.letter a) U) (V := .tensor (.letter a) V) b
        (d.adjoint (P.passLetter U (.inl a)) ≫ s ▷ gl R D (.inl a) ≫
          (α_ _ _ _).hom ≫ real D B ◁ P.passLetter V (.inl a)) := by
  have e1 : d.adjoint ((α_ _ _ _).hom ≫ rem R i ◁ P.passLetter U (.inl a)) ≫
        term b s ▷ gl R D (.inl a) ≫ ((α_ _ _ _).hom ≫ rem R j ◁ P.passLetter V (.inl a)) =
      rem R i ◁ (d.adjoint (P.passLetter U (.inl a)) ≫ s ▷ gl R D (.inl a) ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ b ▷ (real D V ⊗ gl R D (.inl a)) ≫
          rem R j ◁ P.passLetter V (.inl a) := by
    simp only [term, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_associator,
      MonoidalCategory.comp_whiskerRight, Category.assoc]
    monoidal
  rw [e1, ← term_exchange]
  simp only [term, Category.assoc]

/-- **A symmetric letter** (Lemma 43.2: tensor on the right and conjugate by
symmetric swaps). -/
theorem appendGood_sym (hswap : ∀ a b, P.swap a b ∈ 𝒮.S (.tensor (.letter a) (.letter b))
      (.tensor (.letter b) (.letter a))) (a : Λ) {i j : Option κ} {U V : Word Λ}
    {h : normal R D i U ⟶ normal R D j V} (hh : h ∈ H 𝒮 bs i U j V) :
    AppendGood 𝒮 bs P E (.letter (.inl a)) h := by
  intro p hp q hq
  simp only [enc, List.mem_singleton] at hp hq
  subst hp hq
  simp only
  refine Submodule.span_induction (p := fun h _ =>
    d.adjoint ((α_ _ _ _).hom ≫ rem R i ◁ P.passLetter U (.inl a)) ≫ h ▷ real (gl R D) (.letter (.inl a)) ≫
      ((α_ _ _ _).hom ≫ rem R j ◁ P.passLetter V (.inl a)) ∈
        H 𝒮 bs i (.tensor (.letter a) U) j (.tensor (.letter a) V)) ?_ ?_ ?_ ?_ hh
  · have hs : ∀ {B : Word Λ} {s : real D U ⟶ real D B ⊗ real D V}, s ∈ 𝒮.S U (.tensor B V) →
        d.adjoint (P.passLetter U (.inl a)) ≫ s ▷ gl R D (.inl a) ≫ (α_ _ _ _).hom ≫
          real D B ◁ P.passLetter V (.inl a) ∈
            𝒮.S (.tensor (.letter a) U) (.tensor B (.tensor (.letter a) V)) := by
      intro B s hs
      exact 𝒮.comp_mem (𝒮.adjoint_mem (cable_mem hswap a U)) (𝒮.comp_mem
        (𝒮.whiskerRight_mem hs (.letter a)) (𝒮.comp_mem (𝒮.assoc_mem _ _ _)
          (𝒮.whiskerLeft_mem _ (cable_mem hswap a V))))
    rintro _ (⟨x, s, hs', rfl⟩ | ⟨rfl, s, hs', rfl⟩)
    · rw [sym_term]; exact term_mem x (hs hs')
    · rw [sym_term]; exact term_rho_mem (hs hs')
  · simp
  · intro x y _ _ hx hy
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
    exact Submodule.smul_mem _ c hx

end SymPlGH.Decision.Spaces.Words
