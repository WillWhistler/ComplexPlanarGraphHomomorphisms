module

public import SymPlGH.Decision.Spaces.Diagram
public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Finite remainders over a symmetry: the spaces `H`

See Lemma 43.2. The ambient category `C` is a `ℂ`-linear monoidal
category with an adjoint (`MonoidalDagger`). Symmetric words are bracketed
words in the symmetric letters (`Word Λ`), read in `C` by `real D`
(products of the letter objects, `1` for the empty word). The symmetric maps
form a family of subspaces `S U V` of the maps between the readings, closed
under identities, composition, tensor product, adjoints and the coherence
maps (`SymmetricSpaces`): the category `𝒮` of Lemma 43.1 on words.

The remainders are objects `R k`; the index `none` stands for `R₀ = 1`
(`rem`). A normal word is `R_i U` (`normal R D i U`). Finitely many maps
`b : R_i B → R_j` are supplied (`RemainderMaps`). The space of Lemma 43.2
is the span `H i U j V` of the maps `(b 1_V)(1_i s)` (`term`) with `s : U → B V`
symmetric, together with the identity terms `(ρ 1_V)(1_i s)`.

Proved here: `H` contains `1_i f` for symmetric `f` (`whiskerLeft_mem`), is
stable under symmetric maps before and after (`comp_whiskerLeft_mem`,
`whiskerLeft_comp_mem`) and under right tensoring by a symmetric word with a
symmetric map in front (`extend_mem`).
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

/-- The reading of a bracketed word in `C`. -/
@[reducible] def real {Λ : Type} (D : Λ → C) : Word Λ → C
  | .empty => 𝟙_ C
  | .letter a => D a
  | .tensor U V => real D U ⊗ real D V

/-- The realization of a tensor of words is the tensor of the realizations. -/
@[simp] theorem real_tensor {Λ : Type} (D : Λ → C) (U V : Word Λ) :
    real D (.tensor U V) = real D U ⊗ real D V := rfl

/-- The realization of the empty word is the unit. -/
@[simp] theorem real_empty {Λ : Type} (D : Λ → C) : real D .empty = 𝟙_ C := rfl

/-- **The symmetric maps** (for Lemma 43.8): subspaces of the maps between word
readings, closed under the operations of a monoidal dagger category. -/
structure SymmetricSpaces {Λ : Type} (D : Λ → C) (d : MonoidalDagger C) where
  S : ∀ U V : Word Λ, Submodule ℂ (real D U ⟶ real D V)
  id_mem : ∀ U, 𝟙 (real D U) ∈ S U U
  comp_mem : ∀ {U V W} {f : real D U ⟶ real D V} {g : real D V ⟶ real D W},
    f ∈ S U V → g ∈ S V W → f ≫ g ∈ S U W
  tensor_mem : ∀ {U V U' V'} {f : real D U ⟶ real D V} {g : real D U' ⟶ real D V'},
    f ∈ S U V → g ∈ S U' V' → (f ⊗ₘ g) ∈ S (.tensor U U') (.tensor V V')
  adjoint_mem : ∀ {U V} {f : real D U ⟶ real D V}, f ∈ S U V → d.adjoint f ∈ S V U
  assoc_mem : ∀ U V W, (α_ (real D U) (real D V) (real D W)).hom ∈
    S (.tensor (.tensor U V) W) (.tensor U (.tensor V W))
  leftUnitor_mem : ∀ U, (λ_ (real D U)).hom ∈ S (.tensor .empty U) U
  rightUnitor_mem : ∀ U, (ρ_ (real D U)).hom ∈ S (.tensor U .empty) U

namespace SymmetricSpaces

variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C} (𝒮 : SymmetricSpaces D d)

/-- The inverse associator lies in the symmetric spaces. -/
theorem assoc_inv_mem (U V W : Word Λ) : (α_ (real D U) (real D V) (real D W)).inv ∈
    𝒮.S (.tensor U (.tensor V W)) (.tensor (.tensor U V) W) := by
  rw [← d.adjoint_associator]; exact 𝒮.adjoint_mem (𝒮.assoc_mem U V W)

/-- The inverse left unitor lies in the symmetric spaces. -/
theorem leftUnitor_inv_mem (U : Word Λ) : (λ_ (real D U)).inv ∈ 𝒮.S U (.tensor .empty U) := by
  rw [← d.adjoint_leftUnitor]; exact 𝒮.adjoint_mem (𝒮.leftUnitor_mem U)

/-- The inverse right unitor lies in the symmetric spaces. -/
theorem rightUnitor_inv_mem (U : Word Λ) : (ρ_ (real D U)).inv ∈ 𝒮.S U (.tensor U .empty) := by
  rw [← d.adjoint_rightUnitor]; exact 𝒮.adjoint_mem (𝒮.rightUnitor_mem U)

/-- The symmetric spaces are closed under left whiskering. -/
theorem whiskerLeft_mem (U : Word Λ) {V W : Word Λ} {f : real D V ⟶ real D W}
    (hf : f ∈ 𝒮.S V W) : real D U ◁ f ∈ 𝒮.S (.tensor U V) (.tensor U W) := by
  have := 𝒮.tensor_mem (𝒮.id_mem U) hf
  rwa [id_tensorHom] at this

/-- The symmetric spaces are closed under right whiskering. -/
theorem whiskerRight_mem {U V : Word Λ} {f : real D U ⟶ real D V} (hf : f ∈ 𝒮.S U V)
    (W : Word Λ) : f ▷ real D W ∈ 𝒮.S (.tensor U W) (.tensor V W) := by
  have := 𝒮.tensor_mem hf (𝒮.id_mem W)
  rwa [tensorHom_id] at this

end SymmetricSpaces

/-- The remainder objects with `R₀ = 1` at the index `none`. -/
@[reducible] def rem {κ : Type} (R : κ → C) : Option κ → C
  | none => 𝟙_ C
  | some k => R k

/-- The normal word `R_i U`. -/
abbrev normal {κ Λ : Type} (R : κ → C) (D : Λ → C) (i : Option κ) (U : Word Λ) : C :=
  rem R i ⊗ real D U

/-- The supplied maps `b : R_i B → R_j` of Lemma 43.2. -/
structure RemainderMaps (κ Λ : Type) (R : κ → C) (D : Λ → C) where
  /-- Names of the maps from `R_i` to `R_j`. -/
  idx : Option κ → Option κ → Type
  /-- The symmetric word `B` of a map. -/
  word : ∀ {i j}, idx i j → Word Λ
  /-- The map `b : R_i B → R_j`. -/
  map : ∀ {i j} (x : idx i j), rem R i ⊗ real D (word x) ⟶ rem R j

variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C}

/-- The map `(b 1_V)(1_i s)` for `b : R_i B → R_j` and `s : U → B V`. -/
def term {i j : Option κ} {B U V : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j)
    (s : real D U ⟶ real D B ⊗ real D V) : normal R D i U ⟶ normal R D j V :=
  rem R i ◁ s ≫ (α_ _ _ _).inv ≫ b ▷ real D V

/-- **The spaces of Lemma 43.2**: spanned by `(b 1_V)(1_i s)` over the
supplied `b` and the identities, and all symmetric `s`. -/
def H (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D) (i : Option κ) (U : Word Λ)
    (j : Option κ) (V : Word Λ) : Submodule ℂ (normal R D i U ⟶ normal R D j V) :=
  Submodule.span ℂ
    ({f | ∃ (x : bs.idx i j) (s : real D U ⟶ real D (bs.word x) ⊗ real D V),
        s ∈ 𝒮.S U (.tensor (bs.word x) V) ∧ f = term (bs.map x) s} ∪
      {f | ∃ (h : i = j) (s : real D U ⟶ real D .empty ⊗ real D V),
        s ∈ 𝒮.S U (.tensor .empty V) ∧ f = term (h ▸ (ρ_ (rem R i)).hom) s})

variable {𝒮 : SymmetricSpaces D d} {bs : RemainderMaps κ Λ R D}

/-- The term of a listed map `b` with a symmetric map is a term of `H`. -/
theorem term_mem {i j : Option κ} {U V : Word Λ} (x : bs.idx i j)
    {s : real D U ⟶ real D (bs.word x) ⊗ real D V} (hs : s ∈ 𝒮.S U (.tensor (bs.word x) V)) :
    term (bs.map x) s ∈ H 𝒮 bs i U j V :=
  Submodule.subset_span (Or.inl ⟨x, s, hs, rfl⟩)

/-- The term with the right unitor of the remainder and a map `s` into `empty ⊗ V` is the remainder
    whiskered with `s` followed by the left unitor of `V`. -/
theorem term_rho {i : Option κ} {U V : Word Λ} (s : real D U ⟶ real D .empty ⊗ real D V) :
    term (R := R) (B := .empty) (ρ_ (rem R i)).hom s = rem R i ◁ (s ≫ (λ_ (real D V)).hom) := by
  simp only [term]
  monoidal

/-- The term built from a symmetric map into the empty word is a term of `H`. -/
theorem term_rho_mem {i : Option κ} {U V : Word Λ} {s : real D U ⟶ real D .empty ⊗ real D V}
    (hs : s ∈ 𝒮.S U (.tensor .empty V)) :
    term (R := R) (B := .empty) (ρ_ (rem R i)).hom s ∈ H 𝒮 bs i U i V :=
  Submodule.subset_span (Or.inr ⟨rfl, s, hs, rfl⟩)

/-- `1_i f` belongs to `H` for every symmetric `f`. -/
theorem whiskerLeft_mem (i : Option κ) {U V : Word Λ} {f : real D U ⟶ real D V}
    (hf : f ∈ 𝒮.S U V) : rem R i ◁ f ∈ H 𝒮 bs i U i V := by
  have e : rem R i ◁ f =
      term (R := R) (B := .empty) (ρ_ (rem R i)).hom (f ≫ (λ_ (real D V)).inv) := by
    simp only [term]
    monoidal
  rw [e]
  exact term_rho_mem (𝒮.comp_mem hf (𝒮.leftUnitor_inv_mem V))

/-- Precomposing a term with a whiskered map composes its state. -/
theorem whiskerLeft_term {i j : Option κ} {B U' U V : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j)
    (f : real D U' ⟶ real D U) (s : real D U ⟶ real D B ⊗ real D V) :
    rem R i ◁ f ≫ term b s = term b (f ≫ s) := by
  simp only [term]
  monoidal

/-- Postcomposing a term with a whiskered map composes its state. -/
theorem term_whiskerLeft {i j : Option κ} {B U V V' : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j)
    (s : real D U ⟶ real D B ⊗ real D V) (g : real D V ⟶ real D V') :
    term b s ≫ rem R j ◁ g = term b (s ≫ real D B ◁ g) := by
  simp only [term, Category.assoc]
  rw [← whisker_exchange]
  monoidal

/-- Symmetric maps before a member keep it a member. -/
theorem comp_whiskerLeft_mem {i j : Option κ} {U' U V : Word Λ} {f : real D U' ⟶ real D U}
    (hf : f ∈ 𝒮.S U' U) {h : normal R D i U ⟶ normal R D j V}
    (hh : h ∈ H 𝒮 bs i U j V) : rem R i ◁ f ≫ h ∈ H 𝒮 bs i U' j V := by
  refine Submodule.span_induction (p := fun h _ => rem R i ◁ f ≫ h ∈ H 𝒮 bs i U' j V)
    ?_ ?_ ?_ ?_ hh
  · rintro _ (⟨x, s, hs, rfl⟩ | ⟨rfl, s, hs, rfl⟩)
    · rw [whiskerLeft_term]; exact term_mem x (𝒮.comp_mem hf hs)
    · rw [whiskerLeft_term]; exact term_rho_mem (𝒮.comp_mem hf hs)
  · rw [Limits.comp_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [Preadditive.comp_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [Linear.comp_smul]; exact Submodule.smul_mem _ c ha

/-- Symmetric maps after a member keep it a member. -/
theorem whiskerLeft_comp_mem {i j : Option κ} {U V V' : Word Λ} {g : real D V ⟶ real D V'}
    (hg : g ∈ 𝒮.S V V') {h : normal R D i U ⟶ normal R D j V}
    (hh : h ∈ H 𝒮 bs i U j V) : h ≫ rem R j ◁ g ∈ H 𝒮 bs i U j V' := by
  refine Submodule.span_induction (p := fun h _ => h ≫ rem R j ◁ g ∈ H 𝒮 bs i U j V')
    ?_ ?_ ?_ ?_ hh
  · rintro _ (⟨x, s, hs, rfl⟩ | ⟨rfl, s, hs, rfl⟩)
    · rw [term_whiskerLeft]; exact term_mem x (𝒮.comp_mem hs (𝒮.whiskerLeft_mem _ hg))
    · rw [term_whiskerLeft]; exact term_rho_mem (𝒮.comp_mem hs (𝒮.whiskerLeft_mem _ hg))
  · rw [Limits.zero_comp]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [Preadditive.add_comp]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [Linear.smul_comp]; exact Submodule.smul_mem _ c ha

/-- Right tensoring of a map `R_i W → R_k Z` by a symmetric word `V'`, with a
symmetric map `t : U → W V'` in front. -/
def extend {i k : Option κ} {W Z U V' : Word Λ} (m : normal R D i W ⟶ normal R D k Z)
    (t : real D U ⟶ real D W ⊗ real D V') : normal R D i U ⟶ normal R D k (.tensor Z V') :=
  rem R i ◁ t ≫ (α_ _ _ _).inv ≫ m ▷ real D V' ≫ (α_ _ _ _).hom

/-- Extending a term is the term of the extended state. -/
theorem extend_term {i k : Option κ} {B W Z U V' : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R k)
    (s : real D W ⟶ real D B ⊗ real D Z) (t : real D U ⟶ real D W ⊗ real D V') :
    extend (term b s) t = term (V := .tensor Z V') b (t ≫ s ▷ real D V' ≫ (α_ _ _ _).hom) := by
  simp only [extend, term]
  monoidal

/-- Extension is additive in the map. -/
theorem extend_add {i k : Option κ} {W Z U V' : Word Λ} (a b : normal R D i W ⟶ normal R D k Z)
    (t : real D U ⟶ real D W ⊗ real D V') : extend (a + b) t = extend a t + extend b t := by
  simp [extend]

/-- Extension commutes with scalar multiplication of the map. -/
theorem extend_smul {i k : Option κ} {W Z U V' : Word Λ} (c : ℂ) (a : normal R D i W ⟶ normal R D k Z)
    (t : real D U ⟶ real D W ⊗ real D V') : extend (c • a) t = c • extend a t := by
  simp [extend]

/-- **Right tensoring by a symmetric word** keeps members (word lemma of
Lemma 43.2: `H` is stable under right tensoring by symmetric identities). -/
theorem extend_mem {i k : Option κ} {W Z U V' : Word Λ} {m : normal R D i W ⟶ normal R D k Z}
    (hm : m ∈ H 𝒮 bs i W k Z) {t : real D U ⟶ real D W ⊗ real D V'}
    (ht : t ∈ 𝒮.S U (.tensor W V')) : extend m t ∈ H 𝒮 bs i U k (.tensor Z V') := by
  refine Submodule.span_induction (p := fun m _ => extend m t ∈ H 𝒮 bs i U k (.tensor Z V'))
    ?_ ?_ ?_ ?_ hm
  · rintro _ (⟨x, s, hs, rfl⟩ | ⟨rfl, s, hs, rfl⟩)
    · rw [extend_term]
      exact term_mem x (𝒮.comp_mem ht (𝒮.comp_mem (𝒮.whiskerRight_mem hs _) (𝒮.assoc_mem _ _ _)))
    · rw [extend_term]
      exact term_rho_mem (𝒮.comp_mem ht (𝒮.comp_mem (𝒮.whiskerRight_mem hs _) (𝒮.assoc_mem _ _ _)))
  · simp [extend]
  · intro a b _ _ ha hb
    rw [extend_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [extend_smul]
    exact Submodule.smul_mem _ c ha

end SymPlGH.Decision.Spaces.Words
