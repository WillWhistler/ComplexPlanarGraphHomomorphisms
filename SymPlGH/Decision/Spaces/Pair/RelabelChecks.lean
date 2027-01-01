module

public import SymPlGH.Decision.Spaces.Pair.RelabelTerms
public import SymPlGH.Decision.Spaces.Words.Contextual

/-!
# The finite tests of the word lemma along a relabelling word functor

See Lemma 43.2 and Theorem 45.2. A relabelling word functor `Φ` carries the spaces
`H` of the data into the spaces `H` of the image data (`RelabelFunctor.mem_H_mapR`): it sends
each spanning map `(b 1_V)(1_i s)` to the spanning map of the image of `b` with the image of
`s`. Since every map on which a finite test of Lemma 43.2 is stated is carried to the same map of
the image data, every test transports:

* `AppendChecks.mapR`: the tests used for appending hold for the image data, with the images
  of the symmetric generators;
* `SlideWord.mapR`, `ContextTest.mapR`: the slide and context tests of a map between general
  words hold for its image.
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

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K']
variable {dK : MonoidalDagger K} {dK' : MonoidalDagger K'}
variable {κ Λ κ' Λ' : Type} {eΛ : Λ ≃ Λ'} {eκ : κ ≃ κ'}
variable {R : κ → K} {D : Λ → K} {R' : κ' → K'} {D' : Λ' → K'}

namespace RelabelFunctor

variable (Φ : RelabelFunctor dK dK' (gl R D) (gl R' D') (Sum.map eΛ eκ))
  {𝒮 : SymmetricSpaces D dK} {bs : RemainderMaps κ Λ R D}

/-- **`H` along a relabelling word functor**: the image of a map of `H` lies in `H` of the
image data. -/
theorem mem_H_mapR {i j : Option κ} {U V : Word Λ} {h : normal R D i U ⟶ normal R D j V}
    (hh : h ∈ H 𝒮 bs i U j V) :
    Φ.nrmR h ∈ H (𝒮.mapR Φ) (bs.mapR Φ) (i.map eκ) (wmap eΛ U) (j.map eκ) (wmap eΛ V) := by
  refine Submodule.span_induction (p := fun h _ => Φ.nrmR h ∈
    H (𝒮.mapR Φ) (bs.mapR Φ) (i.map eκ) (wmap eΛ U) (j.map eκ) (wmap eΛ V)) ?_ ?_ ?_ ?_ hh
  · rintro _ (⟨x, s, hs, rfl⟩ | ⟨rfl, s, hs, rfl⟩)
    · rw [Φ.nrmR_term]
      exact term_mem (bs.nameR Φ x)
        ((SymmetricSpaces.mem_mapR_S (U := U) (V := .tensor (bs.word x) V)).2 ⟨s, hs, rfl⟩)
    · show Φ.nrmR (Words.term (B := .empty) (ρ_ (rem R i)).hom s) ∈ _
      rw [Φ.nrmR_term]
      have e : Φ.bmapR (B := .empty) (i := i) (j := i) rfl rfl (ρ_ (rem R i)).hom =
          (ρ_ (rem R' (i.map eκ))).hom :=
        Φ.on_rightUnitor (X := remW Λ i) (by relabel_word_ident) (by relabel_word_ident) _ _
      rw [e]
      exact term_rho_mem ((SymmetricSpaces.mem_mapR_S (U := U) (V := .tensor .empty V)).2 ⟨s, hs, rfl⟩)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

variable {L L' : Type} {V : L → K} {W : L' → K'} {σ : L → L'}

/-- A relabelling word functor sends unitaries between realized words to unitaries. -/
theorem on_isUnitary (Ψ : RelabelFunctor dK dK' V W σ) {X Y : Word L} {A B : K} {A' B' : K'}
    (hA : real V X = A) (hB : real V Y = B) (hA' : real W (wmap σ X) = A')
    (hB' : real W (wmap σ Y) = B') {f : A ⟶ B} (hf : IsUnitary dK f) :
    IsUnitary dK' (Ψ.on hA hB hA' hB' f) := by
  constructor
  · rw [← Ψ.on_adjoint, ← Ψ.on_comp, hf.1, Ψ.on_id]
  · rw [← Ψ.on_adjoint, ← Ψ.on_comp, hf.2, Ψ.on_id]

/-- A linear map commutes with list sums. -/
theorem list_sum_map_linear {α M N : Type*} [AddCommMonoid M] [Module ℂ M] [AddCommMonoid N]
    [Module ℂ N] (F : M →ₗ[ℂ] N) (l : List α) (g : α → M) :
    (l.map fun x => F (g x)).sum = F (l.map g).sum := by
  rw [map_list_sum, List.map_map]
  rfl

/-- A relabelling word functor sends isometry lists of blocks to isometry lists. -/
theorem on_isIsometryList {i : Option κ} {l : κ} {i' : Option κ'} {l' : κ'}
    (hi : i.map eκ = i') (hl : eκ l = l') {bl : List (Block R D (rem R i ⊗ gl R D (.inr l)))}
    (h : IsIsometryList dK bl) : IsIsometryList dK' (bl.map (Φ.blockR hi hl)) := by
  unfold IsIsometryList at h ⊢
  have key : ∀ x : Block R D (rem R i ⊗ gl R D (.inr l)),
      (Φ.blockR hi hl x).2.2 ≫ dK'.adjoint (Φ.blockR hi hl x).2.2 =
        Φ.on (X := .tensor (remW Λ i) (.letter (.inr l))) (Y := .tensor (remW Λ i) (.letter (.inr l)))
          (by relabel_word_ident) (by relabel_word_ident)
          (congrArg₂ (· ⊗ ·) ((real_remR eΛ eκ R' D' i).trans (congrArg (rem R') hi))
            (real_inrR eΛ eκ R' D' hl))
          (congrArg₂ (· ⊗ ·) ((real_remR eΛ eκ R' D' i).trans (congrArg (rem R') hi))
            (real_inrR eΛ eκ R' D' hl)) (x.2.2 ≫ dK.adjoint x.2.2) := by
    intro x
    rw [Φ.on_comp (Y := .tensor (remW Λ x.1) (symW κ x.2.1)) _ (real_normW R D x.1 x.2.1) _ _
      (real_normR eΛ eκ R' D' x.1 x.2.1), Φ.on_adjoint]
    rfl
  rw [List.map_map]
  simp only [Function.comp_def, key]
  rw [list_sum_map_linear, h, Φ.on_id]

/-- The relabelled range map of two blocks is the range map of the relabelled blocks. -/
theorem nrmR_range {i : Option κ} {m : κ} (x y : Block R D (rem R i ⊗ gl R D (.inr m))) :
    Φ.nrmR (dK.adjoint x.2.2 ≫ y.2.2) =
      dK'.adjoint (Φ.blockR rfl rfl x).2.2 ≫ (Φ.blockR rfl rfl y).2.2 := by
  unfold nrmR
  rw [Φ.on_comp_at (.tensor (remW Λ i) (.letter (.inr m))) (rem R i ⊗ R m)
      (rem R' (i.map eκ) ⊗ R' (eκ m)), Φ.on_adjoint]
  rfl

variable (P : LetterPassages κ Λ R D)

/-- The slide of a symmetric word through a supplied map, along `Φ`. -/
theorem slideFor_mapR {m m' : κ} {B : Word Λ} {b : gl R D (.inr m) ⊗ real D B ⟶ gl R D (.inr m')}
    (W : Word Λ) (hs : SlideFor P W b) :
    SlideFor (P.mapR Φ) (wmap eΛ W) (Φ.bmapR (i := some m) (j := some m') rfl rfl b) := by
  have hm := congrArg (Φ.on (X := .tensor (symW κ W) (.tensor (.letter (.inr m)) (symW κ B)))
    (Y := .tensor (.letter (.inr m')) (symW κ W))
    (A' := real D' (wmap eΛ W) ⊗ (gl R' D' (Sum.map eΛ eκ (.inr m)) ⊗ real D' (wmap eΛ B)))
    (B' := gl R' D' (Sum.map eΛ eκ (.inr m')) ⊗ real D' (wmap eΛ W))
    (by relabel_word_ident) (by relabel_word_ident) (by relabel_word_ident) (by relabel_word_ident)) hs
  rw [Φ.on_comp_at (.tensor (symW κ W) (.letter (.inr m'))) (real D W ⊗ R m')
      (real D' (wmap eΛ W) ⊗ gl R' D' (Sum.map eΛ eκ (.inr m'))),
    Φ.on_whiskerLeft (X := symW κ W)] at hm
  erw [Φ.on_passLetter P (.inr m') W] at hm
  rw [Φ.on_comp_at (.tensor (.tensor (symW κ W) (.letter (.inr m))) (symW κ B))
      ((real D W ⊗ R m) ⊗ real D B)
      ((real D' (wmap eΛ W) ⊗ gl R' D' (Sum.map eΛ eκ (.inr m))) ⊗ real D' (wmap eΛ B)),
    Φ.on_comp_at (.tensor (.tensor (.letter (.inr m)) (symW κ W)) (symW κ B))
      ((R m ⊗ real D W) ⊗ real D B)
      ((gl R' D' (Sum.map eΛ eκ (.inr m)) ⊗ real D' (wmap eΛ W)) ⊗ real D' (wmap eΛ B)),
    Φ.on_comp_at (.tensor (.letter (.inr m)) (.tensor (symW κ W) (symW κ B)))
      (R m ⊗ (real D W ⊗ real D B))
      (gl R' D' (Sum.map eΛ eκ (.inr m)) ⊗ (real D' (wmap eΛ W) ⊗ real D' (wmap eΛ B))),
    Φ.on_comp_at (.tensor (.letter (.inr m)) (.tensor (symW κ B) (symW κ W)))
      (R m ⊗ (real D B ⊗ real D W))
      (gl R' D' (Sum.map eΛ eκ (.inr m)) ⊗ (real D' (wmap eΛ B) ⊗ real D' (wmap eΛ W))),
    Φ.on_comp_at (.tensor (.tensor (.letter (.inr m)) (symW κ B)) (symW κ W))
      ((R m ⊗ real D B) ⊗ real D W)
      ((gl R' D' (Sum.map eΛ eκ (.inr m)) ⊗ real D' (wmap eΛ B)) ⊗ real D' (wmap eΛ W)),
    Φ.on_associator_inv (X := symW κ W) (Y := .letter (.inr m)) (Z := symW κ B),
    Φ.on_whiskerRight (Y := symW κ B)] at hm
  erw [Φ.on_passLetter P (.inr m) W] at hm
  rw [Φ.on_associator (X := .letter (.inr m)) (Y := symW κ W) (Z := symW κ B),
    Φ.on_whiskerLeft (X := .letter (.inr m)), Φ.on_passSym P W B,
    Φ.on_associator_inv (X := .letter (.inr m)) (Y := symW κ B) (Z := symW κ W),
    Φ.on_whiskerRight (Y := symW κ W)] at hm
  · exact hm
  all_goals relabel_word_ident

/-- **The slide test along `Φ`.** -/
theorem _root_.SymPlGH.Decision.Spaces.Words.SlideWord.mapR {X Y : Word (Λ ⊕ κ)}
    {g : real (gl R D) X ⟶ real (gl R D) Y} {U : Word Λ} (hs : SlideWord P U g) :
    SlideWord (P.mapR Φ) (wmap eΛ U) (Φ.map g) := by
  have hm := congrArg (Φ.on (X := .tensor (symW κ U) X) (Y := .tensor Y (symW κ U))
    (A' := real D' (wmap eΛ U) ⊗ real (gl R' D') (wmap (Sum.map eΛ eκ) X))
    (B' := real (gl R' D') (wmap (Sum.map eΛ eκ) Y) ⊗ real D' (wmap eΛ U))
    (by relabel_word_ident) (by relabel_word_ident) (by relabel_word_ident) (by relabel_word_ident)) hs
  rw [Φ.on_comp_at (.tensor (symW κ U) Y) (real D U ⊗ real (gl R D) Y)
      (real D' (wmap eΛ U) ⊗ real (gl R' D') (wmap (Sum.map eΛ eκ) Y)),
    Φ.on_comp_at (.tensor X (symW κ U)) (real (gl R D) X ⊗ real D U)
      (real (gl R' D') (wmap (Sum.map eΛ eκ) X) ⊗ real D' (wmap eΛ U)),
    Φ.on_whiskerLeft (X := symW κ U), Φ.on_whiskerRight (Y := symW κ U), Φ.on_pass P U X,
    Φ.on_pass P U Y] at hm
  · simp only [Φ.on_rfl] at hm
    exact hm
  all_goals relabel_word_ident

/-- The relabelled context map is the context map of the relabelled encodings. -/
theorem nrmR_context {i : Option κ} {X Y : Word (Λ ⊕ κ)}
    (g : real (gl R D) X ⟶ real (gl R D) Y)
    (p : Block R D (normal R D i .empty ⊗ real (gl R D) X))
    (p' : Block R D (normal R D i .empty ⊗ real (gl R D) Y)) :
    Φ.nrmR (dK.adjoint p.2.2 ≫ normal R D i .empty ◁ g ≫ p'.2.2) =
      dK'.adjoint (Φ.encR p).2.2 ≫ normal R' D' (i.map eκ) .empty ◁ Φ.map g ≫
        (Φ.encR p').2.2 := by
  unfold nrmR
  rw [Φ.on_comp_at (.tensor (.tensor (remW Λ i) (symW κ .empty)) X)
      (normal R D i .empty ⊗ real (gl R D) X)
      (normal R' D' (i.map eκ) .empty ⊗ real (gl R' D') (wmap (Sum.map eΛ eκ) X)),
    Φ.on_comp_at (.tensor (.tensor (remW Λ i) (symW κ .empty)) Y)
      (normal R D i .empty ⊗ real (gl R D) Y)
      (normal R' D' (i.map eκ) .empty ⊗ real (gl R' D') (wmap (Sum.map eΛ eκ) Y)),
    Φ.on_adjoint, Φ.on_whiskerLeft (X := .tensor (remW Λ i) (symW κ .empty)), Φ.on_rfl]
  all_goals first | rfl | relabel_word_ident

/-- **A remainder reached by the image decompositions is the image of a reached remainder.** -/
theorem reached_of_mapR {E : Decompositions κ Λ R D} {i : Option κ}
    (h : Reached (E.mapR Φ) (i.map eκ)) : Reached E i := by
  rcases h with h | ⟨j', l', x', hx', hx'1⟩
  · left
    cases i with
    | none => rfl
    | some i => simp at h
  · right
    simp only [Decompositions.mapR, List.mem_map] at hx'
    obtain ⟨x, hx, rfl⟩ := hx'
    refine ⟨j'.map eκ.symm, eκ.symm l', x, hx, ?_⟩
    exact Option.map_injective eκ.injective hx'1

/-- **The context test along `Φ`.** -/
theorem _root_.SymPlGH.Decision.Spaces.Words.ContextTest.mapR {E : Decompositions κ Λ R D}
    {X Y : Word (Λ ⊕ κ)} {g : real (gl R D) X ⟶ real (gl R D) Y}
    (hc : ContextTest 𝒮 bs P E g) :
    ContextTest (𝒮.mapR Φ) (bs.mapR Φ) (P.mapR Φ) (E.mapR Φ) (Φ.map g) := by
  intro i' hi' q hq q' hq'
  obtain ⟨i, rfl⟩ : ∃ i : Option κ, i.map eκ = i' := ⟨_, map_symm_option eκ i'⟩
  have hi := Φ.reached_of_mapR hi'
  have e1 := Φ.enc_mapR P E X i .empty
  have e2 := Φ.enc_mapR P E Y i .empty
  erw [e1] at hq
  erw [e2] at hq'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hq'
  have hm := Φ.mem_H_mapR (hc i hi p hp p' hp')
  rw [Φ.nrmR_context g p p'] at hm
  exact hm

/-- Relabelling preserves identities of symmetric words. -/
theorem symR_id (U : Word Λ) : Φ.symR (U := U) (V := U) rfl rfl (𝟙 _) = 𝟙 _ := Φ.on_id _ _

/-- Relabelling preserves composition of maps of symmetric words. -/
theorem symR_comp {U V W : Word Λ} (f : real D U ⟶ real D V) (g : real D V ⟶ real D W) :
    Φ.symR rfl rfl (f ≫ g) = Φ.symR rfl rfl f ≫ Φ.symR rfl rfl g :=
  Φ.on_comp _ (real_symW R D V) _ _ (real_symR eΛ eκ R' D' V) _ f g

/-- Relabelling preserves tensor products of maps of symmetric words. -/
theorem symR_tensor {U V U₂ V₂ : Word Λ} (f : real D U ⟶ real D V) (g : real D U₂ ⟶ real D V₂) :
    Φ.symR (U := .tensor U U₂) (V := .tensor V V₂) rfl rfl (f ⊗ₘ g) =
      Φ.symR rfl rfl f ⊗ₘ Φ.symR rfl rfl g :=
  Φ.on_tensor _ _ _ _ _ _ _ _ _ _ _ _ f g

/-- Relabelling preserves adjoints of maps of symmetric words. -/
theorem symR_adjoint {U V : Word Λ} (f : real D U ⟶ real D V) :
    Φ.symR rfl rfl (dK.adjoint f) = dK'.adjoint (Φ.symR rfl rfl f) :=
  Φ.on_adjoint _ _ _ _ f

/-- Relabelling sends associators to associators. -/
theorem symR_assoc (U V W : Word Λ) :
    Φ.symR (U := .tensor (.tensor U V) W) (V := .tensor U (.tensor V W)) rfl rfl
      (α_ (real D U) (real D V) (real D W)).hom =
      (α_ (real D' (wmap eΛ U)) (real D' (wmap eΛ V)) (real D' (wmap eΛ W))).hom :=
  Φ.on_associator (real_symW R D U) (real_symW R D V) (real_symW R D W)
    (real_symR eΛ eκ R' D' U) (real_symR eΛ eκ R' D' V) (real_symR eΛ eκ R' D' W) _ _ _ _

/-- Relabelling sends left unitors to left unitors. -/
theorem symR_leftUnitor (U : Word Λ) :
    Φ.symR (U := .tensor .empty U) (V := U) rfl rfl (λ_ (real D U)).hom =
      (λ_ (real D' (wmap eΛ U))).hom :=
  Φ.on_leftUnitor (real_symW R D U) (real_symR eΛ eκ R' D' U) _ _

/-- Relabelling sends right unitors to right unitors. -/
theorem symR_rightUnitor (U : Word Λ) :
    Φ.symR (U := .tensor U .empty) (V := U) rfl rfl (ρ_ (real D U)).hom =
      (ρ_ (real D' (wmap eΛ U))).hom :=
  Φ.on_rightUnitor (real_symW R D U) (real_symR eΛ eκ R' D' U) _ _

/-- The image spaces are generated by the images of generators. -/
theorem generatedBy_mapR {gens : ∀ U V : Word Λ, Set (real D U ⟶ real D V)}
    (hg : 𝒮.GeneratedBy gens) : (𝒮.mapR Φ).GeneratedBy (gensMapR Φ gens) := by
  intro T' hgen hid hcomp htens hadj hassoc hl hr U' V' f' hf'
  obtain ⟨U, V, rfl, rfl, f, hf, rfl⟩ := SymmetricSpaces.mem_mapR.1 hf'
  let T : ∀ U V : Word Λ, Submodule ℂ (real D U ⟶ real D V) := fun U V =>
    (T' (wmap eΛ U) (wmap eΛ V)).comap (Φ.symR rfl rfl)
  refine hg T (fun U V g hg => hgen _ _ ⟨U, V, rfl, rfl, g, hg, rfl⟩) (fun U => ?_)
    (fun {U V W f g} hf hg => ?_) (fun {U V U₂ V₂ f g} hf hg => ?_) (fun {U V f} hf => ?_)
    (fun U V W => ?_) (fun U => ?_) (fun U => ?_) U V hf
  · show Φ.symR rfl rfl (𝟙 _) ∈ T' _ _
    rw [Φ.symR_id]; exact hid _
  · show Φ.symR rfl rfl (f ≫ g) ∈ T' _ _
    rw [Φ.symR_comp]; exact hcomp hf hg
  · show Φ.symR (U := .tensor U U₂) (V := .tensor V V₂) rfl rfl (f ⊗ₘ g) ∈ T' _ _
    rw [Φ.symR_tensor]; exact htens hf hg
  · show Φ.symR rfl rfl (dK.adjoint f) ∈ T' _ _
    rw [Φ.symR_adjoint]; exact hadj hf
  · show Φ.symR (U := .tensor (.tensor U V) W) (V := .tensor U (.tensor V W)) rfl rfl _ ∈ T' _ _
    rw [Φ.symR_assoc]; exact hassoc _ _ _
  · show Φ.symR (U := .tensor .empty U) (V := U) rfl rfl _ ∈ T' _ _
    rw [Φ.symR_leftUnitor]; exact hl _
  · show Φ.symR (U := .tensor U .empty) (V := U) rfl rfl _ ∈ T' _ _
    rw [Φ.symR_rightUnitor]; exact hr _

/-- **The finite tests of Lemma 43.2 transport along a relabelling word functor**: the image
data satisfy all tests used for appending, with the images of the symmetric generators. -/
theorem _root_.SymPlGH.Decision.Spaces.Words.AppendChecks.mapR {E : Decompositions κ Λ R D}
    {gens : ∀ U V : Word Λ, Set (real D U ⟶ real D V)} (h : AppendChecks 𝒮 bs P E gens) :
    AppendChecks (𝒮.mapR Φ) (bs.mapR Φ) (P.mapR Φ) (E.mapR Φ) (gensMapR Φ gens) where
  unitary := ⟨fun _ _ => Φ.on_isUnitary _ _ _ _ (h.unitary.1 _ _),
    fun _ _ => Φ.on_isUnitary _ _ _ _ (h.unitary.2 _ _)⟩
  isometric _ _ := Φ.on_isIsometryList _ _ (h.isometric _ _)
  swap_mem a' b' := SymmetricSpaces.mem_mapR.2
    ⟨.tensor (.letter (eΛ.symm a')) (.letter (eΛ.symm b')),
      .tensor (.letter (eΛ.symm b')) (.letter (eΛ.symm a')), by simp [wmap], by simp [wmap], _,
      h.swap_mem _ _, rfl⟩
  generated := Φ.generatedBy_mapR h.generated
  pairs := by
    intro i' j' k' x' y'
    obtain ⟨⟨i, j, x⟩, rfl, hj⟩ := x'
    obtain ⟨⟨j₂, k, y⟩, hj₂, rfl⟩ := y'
    subst hj
    obtain rfl := Option.map_injective eκ.injective hj₂
    have hm := Φ.mem_H_mapR (h.pairs x y)
    rw [Φ.nrmR_pair] at hm
    exact hm
  adjoints := by
    intro i' j' x'
    obtain ⟨⟨i, j, x⟩, rfl, rfl⟩ := x'
    have hm := Φ.mem_H_mapR (h.adjoints x)
    rw [Φ.nrmR_star'] at hm
    exact hm
  remainder := by
    intro i' j' b' l' x' hx y' hy
    obtain ⟨⟨i, j, b⟩, rfl, rfl⟩ := b'
    obtain ⟨l, rfl⟩ := eκ.surjective l'
    erw [Decompositions.blocks_mapR] at hx hy
    obtain ⟨x, hx₀, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy₀, rfl⟩ := List.mem_map.1 hy
    have hm := Φ.mem_H_mapR (h.remainder b l x hx₀ y hy₀)
    rw [Φ.nrmR_bTest] at hm
    exact hm
  range := by
    intro i' m' x' hx y' hy
    obtain ⟨i, rfl⟩ : ∃ i : Option κ, i.map eκ = i' := ⟨_, map_symm_option eκ i'⟩
    obtain ⟨m, rfl⟩ := eκ.surjective m'
    rw [Decompositions.blocks_mapR] at hx hy
    obtain ⟨x, hx₀, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy₀, rfl⟩ := List.mem_map.1 hy
    have hm := Φ.mem_H_mapR (h.range i m x hx₀ y hy₀)
    rw [Φ.nrmR_range] at hm
    exact hm
  pfx := by
    intro i' m' m'' b' x' hx y' hy
    obtain ⟨i, rfl⟩ : ∃ i : Option κ, i.map eκ = i' := ⟨_, map_symm_option eκ i'⟩
    obtain ⟨⟨_ | m, _ | m₂, b⟩, h1, h2⟩ := b'
    · simp at h1
    · simp at h1
    · simp at h2
    obtain rfl : eκ m = m' := Option.some.inj h1
    obtain rfl : eκ m₂ = m'' := Option.some.inj h2
    rw [Decompositions.blocks_mapR] at hx hy
    obtain ⟨x, hx₀, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy₀, rfl⟩ := List.mem_map.1 hy
    have hm := Φ.mem_H_mapR (h.pfx i b x hx₀ y hy₀)
    rw [Φ.nrmR_pre, Φ.nrmR_bHat] at hm
    exact hm
  slides := by
    intro a' m' m'' b'
    obtain ⟨a, rfl⟩ := eΛ.surjective a'
    obtain ⟨⟨_ | m, _ | m₂, b⟩, h1, h2⟩ := b'
    · simp at h1
    · simp at h1
    · simp at h2
    obtain rfl : eκ m = m' := Option.some.inj h1
    obtain rfl : eκ m₂ = m'' := Option.some.inj h2
    exact Φ.slideFor_mapR P (.letter a) (h.slides a b)
  passages := by
    intro l' U' V' g' hg'
    obtain ⟨U, V, rfl, rfl, g, hg, rfl⟩ := hg'
    obtain ⟨l, rfl⟩ := eκ.surjective l'
    have hm := Φ.mem_H_mapR (h.passages l U V g hg)
    rw [Φ.nrmR_qmap] at hm
    exact hm

end RelabelFunctor

end SymPlGH.Decision.Spaces.Pair
