module

public import SymPlGH.Decision.Spaces.Pair.Relabelling
public import SymPlGH.Decision.Spaces.Pair.WordsMap
public import SymPlGH.Decision.Spaces.Words.AppendAll

/-!
# The data of the word lemma along a relabelling word functor

See Lemma 43.2 and Theorem 45.2. Let `Φ` be a relabelling word functor from the
general words in `R, D` (letters `Λ ⊕ κ`) to the general words in `R', D'` (letters
`Λ' ⊕ κ'`), along bijections `eΛ : Λ ≃ Λ'`, `eκ : κ ≃ κ'`. The relabelled symmetric words,
remainders and normal words are readings of the relabelled general words (`real_symR`,
`real_remR`, `real_normR`), so `Φ` acts on symmetric maps (`RelabelFunctor.symR`), on maps of
normal words (`RelabelFunctor.nrmR`), on the supplied maps (`RelabelFunctor.bmapR`) and on the
blocks of decompositions (`RelabelFunctor.blockR`). The images of the data are data for
`R', D'`:

* `SymmetricSpaces.mapR`: the symmetric maps between `U'` and `V'` are the images of the
  symmetric maps between the words relabelled to `U'` and `V'` (`mem_mapR_S`);
* `RemainderMaps.mapR`: the supplied maps are the images of the supplied maps, indexed by the
  source names with their relabelled ends;
* `LetterPassages.mapR`: the passages at relabelled letters are the images of the passages
  (`LetterPassages.swap_mapR`, `LetterPassages.remPass_mapR`);
* `Decompositions.mapR`: the blocks at relabelled indices are the images of the blocks
  (`Decompositions.blocks_mapR`);
* `gensMapR`: the images of a family of symmetric generators.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words

universe u v u' v'

section Ident

variable {κ Λ κ' Λ' : Type} (eΛ : Λ ≃ Λ') (eκ : κ ≃ κ')

/-- Relabelling a symmetric word gives the symmetric word of the relabelled letters. -/
theorem wmap_symW : ∀ U : Word Λ, wmap (Sum.map eΛ eκ) (symW κ U) = symW κ' (wmap eΛ U)
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => congrArg₂ Word.tensor (wmap_symW U) (wmap_symW V)

/-- Relabelling a remainder word gives the remainder word of the relabelled position. -/
theorem wmap_remW : ∀ i : Option κ, wmap (Sum.map eΛ eκ) (remW Λ i) = remW Λ' (i.map eκ)
  | none => rfl
  | some _ => rfl

/-- Renaming a word by `e⁻¹` and then by `e` gives it back. -/
theorem wmap_symm (U' : Word Λ') : wmap eΛ (wmap eΛ.symm U') = U' := by
  rw [wmap_comp, Equiv.self_comp_symm, wmap_id]

/-- Relabelling by an equivalence and back gives the word. -/
theorem wmap_symm' (U : Word Λ) : wmap eΛ.symm (wmap eΛ U) = U := by
  rw [wmap_comp, Equiv.symm_comp_self, wmap_id]

/-- Renaming an optional index by `e⁻¹` and then by `e` gives it back. -/
theorem map_symm_option (i' : Option κ') : (i'.map eκ.symm).map eκ = i' := by
  cases i' <;> simp

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The realization of a renamed symmetric word is the realization of the renamed word. -/
theorem real_symR (R' : κ' → C) (D' : Λ' → C) (U : Word Λ) :
    real (gl R' D') (wmap (Sum.map eΛ eκ) (symW κ U)) = real D' (wmap eΛ U) :=
  (congrArg (real (gl R' D')) (wmap_symW eΛ eκ U)).trans (real_symW R' D' _)

/-- The realization of a renamed remainder word is the renamed remainder. -/
theorem real_remR (R' : κ' → C) (D' : Λ' → C) (i : Option κ) :
    real (gl R' D') (wmap (Sum.map eΛ eκ) (remW Λ i)) = rem R' (i.map eκ) :=
  (congrArg (real (gl R' D')) (wmap_remW eΛ eκ i)).trans (real_remW R' D' _)

/-- The realization of a renamed normal word is the normal word of the renamed data. -/
theorem real_normR (R' : κ' → C) (D' : Λ' → C) (i : Option κ) (U : Word Λ) :
    real (gl R' D') (wmap (Sum.map eΛ eκ) (.tensor (remW Λ i) (symW κ U))) =
      normal R' D' (i.map eκ) (wmap eΛ U) :=
  congrArg₂ (· ⊗ ·) (real_remR eΛ eκ R' D' i) (real_symR eΛ eκ R' D' U)

/-- The realization of a renamed remainder letter is the renamed remainder letter. -/
theorem real_inrR (R' : κ' → C) (D' : Λ' → C) {l : κ} {l' : κ'} (hl : eκ l = l') :
    real (gl R' D') (wmap (Sum.map eΛ eκ) (.letter (.inr l))) = R' l' := by
  subst hl; rfl

/-- The realized relabelled symmetric letter is the relabelled letter. -/
theorem real_inlR (R' : κ' → C) (D' : Λ' → C) {a : Λ} {a' : Λ'} (ha : eΛ a = a') :
    real (gl R' D') (wmap (Sum.map eΛ eκ) (.letter (.inl a))) = D' a' := by
  subst ha; rfl

end Ident

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K']
variable {dK : MonoidalDagger K} {dK' : MonoidalDagger K'}
variable {κ Λ κ' Λ' : Type} {eΛ : Λ ≃ Λ'} {eκ : κ ≃ κ'}
variable {R : κ → K} {D : Λ → K} {R' : κ' → K'} {D' : Λ' → K'}

namespace RelabelFunctor

variable (Φ : RelabelFunctor dK dK' (gl R D) (gl R' D') (Sum.map eΛ eκ))

/-- The functor on symmetric maps, at words relabelled to `U'` and `V'`. -/
abbrev symR {U V : Word Λ} {U' V' : Word Λ'} (hU : wmap eΛ U = U') (hV : wmap eΛ V = V') :
    (real D U ⟶ real D V) →ₗ[ℂ] (real D' U' ⟶ real D' V') :=
  Φ.on (real_symW R D U) (real_symW R D V)
    ((real_symR eΛ eκ R' D' U).trans (congrArg (real D') hU))
    ((real_symR eΛ eκ R' D' V).trans (congrArg (real D') hV))

/-- The functor on maps of normal words. -/
abbrev nrmR {i j : Option κ} {U V : Word Λ} :
    (normal R D i U ⟶ normal R D j V) →ₗ[ℂ]
      (normal R' D' (i.map eκ) (wmap eΛ U) ⟶ normal R' D' (j.map eκ) (wmap eΛ V)) :=
  Φ.on (real_normW R D i U) (real_normW R D j V) (real_normR eΛ eκ R' D' i U)
    (real_normR eΛ eκ R' D' j V)

/-- The functor on supplied maps `b : R_i B → R_j`, at relabelled indices `i'`, `j'`. -/
abbrev bmapR {i j : Option κ} {i' j' : Option κ'} {B : Word Λ} (hi : i.map eκ = i')
    (hj : j.map eκ = j') :
    (rem R i ⊗ real D B ⟶ rem R j) →ₗ[ℂ] (rem R' i' ⊗ real D' (wmap eΛ B) ⟶ rem R' j') :=
  Φ.on (real_normW R D i B) (real_remW R D j)
    ((real_normR eΛ eκ R' D' i B).trans (congrArg (fun k => rem R' k ⊗ real D' (wmap eΛ B)) hi))
    ((real_remR eΛ eκ R' D' j).trans (congrArg (rem R') hj))

/-- The functor on blocks `R_i R_l → R_k V`, at relabelled indices `i'`, `l'`. -/
abbrev blkR {i k : Option κ} {l : κ} {i' : Option κ'} {l' : κ'} {V : Word Λ} (hi : i.map eκ = i')
    (hl : eκ l = l') :
    (rem R i ⊗ gl R D (.inr l) ⟶ normal R D k V) →ₗ[ℂ]
      (rem R' i' ⊗ gl R' D' (.inr l') ⟶ normal R' D' (k.map eκ) (wmap eΛ V)) :=
  Φ.on (X := .tensor (remW Λ i) (.letter (.inr l))) (congrArg (· ⊗ R l) (real_remW R D i))
    (real_normW R D k V)
    (congrArg₂ (· ⊗ ·) ((real_remR eΛ eκ R' D' i).trans (congrArg (rem R') hi))
      (real_inrR eΛ eκ R' D' hl))
    (real_normR eΛ eκ R' D' k V)

/-- The image of a block of a decomposition. -/
def blockR {i : Option κ} {l : κ} {i' : Option κ'} {l' : κ'} (hi : i.map eκ = i')
    (hl : eκ l = l') (x : Block R D (rem R i ⊗ gl R D (.inr l))) :
    Block R' D' (rem R' i' ⊗ gl R' D' (.inr l')) :=
  ⟨x.1.map eκ, wmap eΛ x.2.1, Φ.blkR hi hl x.2.2⟩

end RelabelFunctor

section Spaces

variable (Φ : RelabelFunctor dK dK' (gl R D) (gl R' D') (Sum.map eΛ eκ))

/-- The images of the symmetric maps between the words relabelled to `U'` and `V'`. -/
def _root_.SymPlGH.Decision.Spaces.Words.SymmetricSpaces.mapRS (𝒮 : SymmetricSpaces D dK) (U' V' : Word Λ') :
    Submodule ℂ (real D' U' ⟶ real D' V') :=
  (𝒮.S (wmap eΛ.symm U') (wmap eΛ.symm V')).map (Φ.symR (wmap_symm eΛ U') (wmap_symm eΛ V'))

variable {Φ}

/-- A map lies in the relabelled symmetric spaces exactly when it is the relabelled image of a
    symmetric map. -/
theorem _root_.SymPlGH.Decision.Spaces.Words.SymmetricSpaces.mem_mapRS {𝒮 : SymmetricSpaces D dK} {U' V' : Word Λ'}
    {f' : real D' U' ⟶ real D' V'} :
    f' ∈ 𝒮.mapRS Φ U' V' ↔ ∃ (U V : Word Λ) (hU : wmap eΛ U = U') (hV : wmap eΛ V = V'),
      ∃ f ∈ 𝒮.S U V, Φ.symR hU hV f = f' := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, _, _, _, f, hf, rfl⟩
  · rintro ⟨U, V, hU, hV, f, hf, rfl⟩
    subst hU hV
    have key : ∀ (U₁ V₁ : Word Λ) (h₁ : U₁ = U) (h₂ : V₁ = V) (hU₁ : wmap eΛ U₁ = wmap eΛ U)
        (hV₁ : wmap eΛ V₁ = wmap eΛ V),
        ∃ f₁ ∈ 𝒮.S U₁ V₁, Φ.symR hU₁ hV₁ f₁ = Φ.symR (eΛ := eΛ) rfl rfl f := by
      intro U₁ V₁ h₁ h₂ _ _
      subst h₁ h₂
      exact ⟨f, hf, rfl⟩
    exact key _ _ (wmap_symm' eΛ U) (wmap_symm' eΛ V) _ _

variable (Φ) in
/-- **The image of symmetric spaces** along a relabelling word functor. -/
def _root_.SymPlGH.Decision.Spaces.Words.SymmetricSpaces.mapR (𝒮 : SymmetricSpaces D dK) :
    SymmetricSpaces D' dK' where
  S := 𝒮.mapRS Φ
  id_mem U' := SymmetricSpaces.mem_mapRS.2 ⟨_, _, wmap_symm eΛ U', wmap_symm eΛ U', 𝟙 _,
    𝒮.id_mem _, Φ.on_id _ _⟩
  comp_mem := by
    intro U' V' W' f' g' hf hg
    obtain ⟨U, V, rfl, rfl, f, hf₀, rfl⟩ := SymmetricSpaces.mem_mapRS.1 hf
    obtain ⟨V₂, W, hV₂, rfl, g, hg₀, rfl⟩ := SymmetricSpaces.mem_mapRS.1 hg
    obtain rfl := wmap_injective eΛ.injective hV₂
    exact SymmetricSpaces.mem_mapRS.2 ⟨U, W, rfl, rfl, f ≫ g, 𝒮.comp_mem hf₀ hg₀,
      Φ.on_comp _ (real_symW R D _) _ _ (real_symR eΛ eκ R' D' _) _ f g⟩
  tensor_mem := by
    intro U' V' U₂' V₂' f' g' hf hg
    obtain ⟨U, V, rfl, rfl, f, hf₀, rfl⟩ := SymmetricSpaces.mem_mapRS.1 hf
    obtain ⟨U₂, V₂, rfl, rfl, g, hg₀, rfl⟩ := SymmetricSpaces.mem_mapRS.1 hg
    exact SymmetricSpaces.mem_mapRS.2 ⟨.tensor U U₂, .tensor V V₂, rfl, rfl, f ⊗ₘ g,
      𝒮.tensor_mem hf₀ hg₀, Φ.on_tensor _ _ _ _ _ _ _ _ _ _ _ _ f g⟩
  adjoint_mem := by
    intro U' V' f' hf
    obtain ⟨U, V, rfl, rfl, f, hf₀, rfl⟩ := SymmetricSpaces.mem_mapRS.1 hf
    exact SymmetricSpaces.mem_mapRS.2 ⟨V, U, rfl, rfl, dK.adjoint f, 𝒮.adjoint_mem hf₀,
      Φ.on_adjoint _ _ _ _ f⟩
  assoc_mem U' V' W' := SymmetricSpaces.mem_mapRS.2
    ⟨.tensor (.tensor (wmap eΛ.symm U') (wmap eΛ.symm V')) (wmap eΛ.symm W'),
      .tensor (wmap eΛ.symm U') (.tensor (wmap eΛ.symm V') (wmap eΛ.symm W')),
      congrArg₂ Word.tensor (congrArg₂ Word.tensor (wmap_symm eΛ U') (wmap_symm eΛ V'))
        (wmap_symm eΛ W'),
      congrArg₂ Word.tensor (wmap_symm eΛ U') (congrArg₂ Word.tensor (wmap_symm eΛ V')
        (wmap_symm eΛ W')), _, 𝒮.assoc_mem _ _ _,
      Φ.on_associator (real_symW R D _) (real_symW R D _) (real_symW R D _)
        ((real_symR eΛ eκ R' D' _).trans (congrArg (real D') (wmap_symm eΛ U')))
        ((real_symR eΛ eκ R' D' _).trans (congrArg (real D') (wmap_symm eΛ V')))
        ((real_symR eΛ eκ R' D' _).trans (congrArg (real D') (wmap_symm eΛ W'))) _ _ _ _⟩
  leftUnitor_mem U' := SymmetricSpaces.mem_mapRS.2
    ⟨.tensor .empty (wmap eΛ.symm U'), wmap eΛ.symm U',
      congrArg (Word.tensor .empty) (wmap_symm eΛ U'), wmap_symm eΛ U', _,
      𝒮.leftUnitor_mem _,
      Φ.on_leftUnitor (real_symW R D _)
        ((real_symR eΛ eκ R' D' _).trans (congrArg (real D') (wmap_symm eΛ U'))) _ _⟩
  rightUnitor_mem U' := SymmetricSpaces.mem_mapRS.2
    ⟨.tensor (wmap eΛ.symm U') .empty, wmap eΛ.symm U',
      congrArg (fun X => Word.tensor X .empty) (wmap_symm eΛ U'), wmap_symm eΛ U', _,
      𝒮.rightUnitor_mem _,
      Φ.on_rightUnitor (real_symW R D _)
        ((real_symR eΛ eκ R' D' _).trans (congrArg (real D') (wmap_symm eΛ U'))) _ _⟩

/-- A map lies in the relabelled symmetric spaces exactly when it is the relabelling of a map of
    the original spaces. -/
theorem _root_.SymPlGH.Decision.Spaces.Words.SymmetricSpaces.mem_mapR
    {𝒮 : SymmetricSpaces D dK} {U' V' : Word Λ'} {f' : real D' U' ⟶ real D' V'} :
    f' ∈ (𝒮.mapR Φ).S U' V' ↔ ∃ (U V : Word Λ) (hU : wmap eΛ U = U') (hV : wmap eΛ V = V'),
      ∃ f ∈ 𝒮.S U V, Φ.symR hU hV f = f' :=
  SymmetricSpaces.mem_mapRS

/-- The symmetric maps between relabelled words are the images of the symmetric maps. -/
theorem _root_.SymPlGH.Decision.Spaces.Words.SymmetricSpaces.mem_mapR_S
    {𝒮 : SymmetricSpaces D dK} {U V : Word Λ} {f' : real D' (wmap eΛ U) ⟶ real D' (wmap eΛ V)} :
    f' ∈ (𝒮.mapR Φ).S (wmap eΛ U) (wmap eΛ V) ↔ ∃ f ∈ 𝒮.S U V, Φ.symR rfl rfl f = f' := by
  rw [SymmetricSpaces.mem_mapR]
  constructor
  · rintro ⟨U₁, V₁, hU, hV, f, hf, rfl⟩
    obtain rfl := wmap_injective eΛ.injective hU
    obtain rfl := wmap_injective eΛ.injective hV
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨U, V, rfl, rfl, f, hf, rfl⟩

variable (Φ) in
/-- The images of a family of symmetric generators. -/
def gensMapR (gens : ∀ U V : Word Λ, Set (real D U ⟶ real D V)) :
    ∀ U' V' : Word Λ', Set (real D' U' ⟶ real D' V') :=
  fun U' V' => {f' | ∃ (U V : Word Λ) (hU : wmap eΛ U = U') (hV : wmap eΛ V = V'),
    ∃ f ∈ gens U V, Φ.symR hU hV f = f'}

end Spaces

section Data

variable (Φ : RelabelFunctor dK dK' (gl R D) (gl R' D') (Sum.map eΛ eκ))

/-- **The images of the supplied maps**: the names from `R'_{i'}` to `R'_{j'}` are the names
of the supplied maps from `R_i` to `R_j` with `i, j` relabelled to `i', j'`. -/
def _root_.SymPlGH.Decision.Spaces.Words.RemainderMaps.mapR (bs : RemainderMaps κ Λ R D) :
    RemainderMaps κ' Λ' R' D' where
  idx i' j' := {x : Σ i j, bs.idx i j // x.1.map eκ = i' ∧ x.2.1.map eκ = j'}
  word x := wmap eΛ (bs.word x.1.2.2)
  map x := Φ.bmapR x.2.1 x.2.2 (bs.map x.1.2.2)

/-- The name of a supplied map in the image. -/
def _root_.SymPlGH.Decision.Spaces.Words.RemainderMaps.nameR (bs : RemainderMaps κ Λ R D)
    {i j : Option κ} (x : bs.idx i j) : (bs.mapR Φ).idx (i.map eκ) (j.map eκ) :=
  ⟨⟨i, j, x⟩, rfl, rfl⟩

/-- The passage of two letters along `Φ`, at letters relabelled to `a'`, `b'`. -/
abbrev RelabelFunctor.letterR {L₁ L₂ : Λ ⊕ κ} {A B : K} {A' B' : K'}
    (hA : gl R D L₁ ⊗ gl R D L₂ = A) (hB : gl R D L₂ ⊗ gl R D L₁ = B)
    (hA' : gl R' D' (Sum.map eΛ eκ L₁) ⊗ gl R' D' (Sum.map eΛ eκ L₂) = A')
    (hB' : gl R' D' (Sum.map eΛ eκ L₂) ⊗ gl R' D' (Sum.map eΛ eκ L₁) = B') :
    (A ⟶ B) →ₗ[ℂ] (A' ⟶ B') :=
  Φ.on (X := .tensor (.letter L₁) (.letter L₂)) (Y := .tensor (.letter L₂) (.letter L₁)) hA hB hA' hB'

/-- **The images of the passages**, at the letters relabelled from the preimages. -/
def _root_.SymPlGH.Decision.Spaces.Words.LetterPassages.mapR (P : LetterPassages κ Λ R D) :
    LetterPassages κ' Λ' R' D' where
  swap a' b' := Φ.letterR (L₁ := .inl (eΛ.symm a')) (L₂ := .inl (eΛ.symm b')) rfl rfl
    (congrArg₂ (· ⊗ ·) (real_inlR eΛ eκ R' D' (eΛ.apply_symm_apply a'))
      (real_inlR eΛ eκ R' D' (eΛ.apply_symm_apply b')))
    (congrArg₂ (· ⊗ ·) (real_inlR eΛ eκ R' D' (eΛ.apply_symm_apply b'))
      (real_inlR eΛ eκ R' D' (eΛ.apply_symm_apply a')))
    (P.swap (eΛ.symm a') (eΛ.symm b'))
  remPass a' l' := Φ.letterR (L₁ := .inl (eΛ.symm a')) (L₂ := .inr (eκ.symm l')) rfl rfl
    (congrArg₂ (· ⊗ ·) (real_inlR eΛ eκ R' D' (eΛ.apply_symm_apply a'))
      (real_inrR eΛ eκ R' D' (eκ.apply_symm_apply l')))
    (congrArg₂ (· ⊗ ·) (real_inrR eΛ eκ R' D' (eκ.apply_symm_apply l'))
      (real_inlR eΛ eκ R' D' (eΛ.apply_symm_apply a')))
    (P.remPass (eΛ.symm a') (eκ.symm l'))

/-- The relabelled swap of renamed letters is the relabelling of the swap. -/
theorem _root_.SymPlGH.Decision.Spaces.Words.LetterPassages.swap_mapR
    (P : LetterPassages κ Λ R D) (a b : Λ) :
    (P.mapR Φ).swap (eΛ a) (eΛ b) =
      Φ.map (X := .tensor (.letter (.inl a)) (.letter (.inl b)))
        (Y := .tensor (.letter (.inl b)) (.letter (.inl a))) (P.swap a b) := by
  have key : ∀ (a₁ b₁ : Λ) (h₁ : a₁ = a) (h₂ : b₁ = b) hA' hB',
      Φ.letterR (L₁ := .inl a₁) (L₂ := .inl b₁) rfl rfl hA' hB' (P.swap a₁ b₁) =
        Φ.map (X := .tensor (.letter (.inl a)) (.letter (.inl b)))
          (Y := .tensor (.letter (.inl b)) (.letter (.inl a))) (P.swap a b) := by
    intro a₁ b₁ h₁ h₂ _ _
    subst h₁ h₂
    exact Φ.on_rfl _
  exact key _ _ (eΛ.symm_apply_apply a) (eΛ.symm_apply_apply b) _ _

/-- The relabelled remainder passage of renamed letters is the relabelling of the passage. -/
theorem _root_.SymPlGH.Decision.Spaces.Words.LetterPassages.remPass_mapR
    (P : LetterPassages κ Λ R D) (a : Λ) (l : κ) :
    (P.mapR Φ).remPass (eΛ a) (eκ l) =
      Φ.map (X := .tensor (.letter (.inl a)) (.letter (.inr l)))
        (Y := .tensor (.letter (.inr l)) (.letter (.inl a))) (P.remPass a l) := by
  have key : ∀ (a₁ : Λ) (l₁ : κ) (h₁ : a₁ = a) (h₂ : l₁ = l) hA' hB',
      Φ.letterR (L₁ := .inl a₁) (L₂ := .inr l₁) rfl rfl hA' hB' (P.remPass a₁ l₁) =
        Φ.map (X := .tensor (.letter (.inl a)) (.letter (.inr l)))
          (Y := .tensor (.letter (.inr l)) (.letter (.inl a))) (P.remPass a l) := by
    intro a₁ l₁ h₁ h₂ _ _
    subst h₁ h₂
    exact Φ.on_rfl _
  exact key _ _ (eΛ.symm_apply_apply a) (eκ.symm_apply_apply l) _ _

/-- **The images of the decompositions**, block by block, at the preimages of the indices. -/
def _root_.SymPlGH.Decision.Spaces.Words.Decompositions.mapR (E : Decompositions κ Λ R D) :
    Decompositions κ' Λ' R' D' where
  blocks i' l' := (E.blocks (i'.map eκ.symm) (eκ.symm l')).map
    (Φ.blockR (map_symm_option eκ i') (eκ.apply_symm_apply l'))

/-- The relabelled blocks at renamed indices are the relabelled blocks. -/
theorem _root_.SymPlGH.Decision.Spaces.Words.Decompositions.blocks_mapR
    (E : Decompositions κ Λ R D) (i : Option κ) (l : κ) :
    (E.mapR Φ).blocks (i.map eκ) (eκ l) = (E.blocks i l).map (Φ.blockR rfl rfl) := by
  have key : ∀ (i₁ : Option κ) (l₁ : κ) (h₁ : i₁ = i) (h₂ : l₁ = l)
      (hi : i₁.map eκ = i.map eκ) (hl : eκ l₁ = eκ l),
      (E.blocks i₁ l₁).map (Φ.blockR hi hl) = (E.blocks i l).map (Φ.blockR rfl rfl) := by
    intro i₁ l₁ h₁ h₂ _ _
    subst h₁ h₂
    rfl
  exact key _ _ (by cases i <;> simp) (eκ.symm_apply_apply l) _ _

end Data

end SymPlGH.Decision.Spaces.Pair
