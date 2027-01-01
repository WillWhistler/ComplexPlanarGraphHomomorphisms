module

public import SymPlGH.Decision.Compile.Bal.SkelTransfer
public import SymPlGH.Decision.Bounded.BalShapeDataB
public import SymPlGH.Decision.Spaces.Pair.RelabelChecks

/-!
# The listed terms and the encodings of the balanced model read maps of the realized category

Lemmas 43.2 and 43.6 with Theorem 45.2, completeness direction. Sharp data in a category `C`, read in
the balanced word category through a word functor `Φ`, give data whose spaces `H` are the images of the spaces `H`
of the sharp data (`RelabelFunctor.H_mapR_le`, the converse of `mem_H_mapR`). So every listed term of every
tested space of the balanced model reads a map of `C` between words with the flat codes of the tested words
(`hterms_phiRd`), and so does every block of the encoding of a general word (`encodings_phiRd`): the flat
reading of a map of `C` through `Φ` (`PhiRd`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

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

/-- **The spaces `H` of the image data are the images of the spaces `H`** (Lemma 43.2): every map of `H` of the
image data at relabelled indices is the image of a map of `H`. -/
theorem H_mapR_le {i j : Option κ} {U V : Word Λ} :
    H (𝒮.mapR Φ) (bs.mapR Φ) (i.map eκ) (wmap eΛ U) (j.map eκ) (wmap eΛ V) ≤
      (H 𝒮 bs i U j V).map Φ.nrmR := by
  refine Submodule.span_le.2 ?_
  rintro _ (⟨⟨⟨i₁, j₁, x⟩, hi, hj⟩, s, hs, rfl⟩ | ⟨h, s, hs, rfl⟩)
  · obtain rfl := Option.map_injective eκ.injective hi
    obtain rfl := Option.map_injective eκ.injective hj
    obtain ⟨s₀, hs₀, rfl⟩ := (SymmetricSpaces.mem_mapR_S (Φ := Φ) (U := U) (V := .tensor (bs.word x) V)).1 hs
    exact ⟨Words.term (bs.map x) s₀, term_mem x hs₀, Φ.nrmR_term _ _⟩
  · obtain rfl := Option.map_injective eκ.injective h
    obtain ⟨s₀, hs₀, rfl⟩ := (SymmetricSpaces.mem_mapR_S (Φ := Φ) (U := U) (V := .tensor .empty V)).1 hs
    refine ⟨Words.term (B := .empty) (ρ_ (rem R i)).hom s₀, term_rho_mem hs₀, ?_⟩
    rw [Φ.nrmR_term]
    have e : Φ.bmapR (B := .empty) (i := i) (j := i) rfl rfl (ρ_ (rem R i)).hom =
        (ρ_ (rem R' (i.map eκ))).hom :=
      Φ.on_rightUnitor (X := remW Λ i) (by relabel_word_ident) (by relabel_word_ident) _ _
    rw [e]

variable (P : LetterPassages κ Λ R D)

/-- **The image of the start of an encoding** is the start of the encoding of the image word. -/
theorem on_start (Y : Word (Λ ⊕ κ)) :
    Φ.on (X := Y) (Y := .tensor (.tensor (remW Λ none) (symW κ .empty)) Y)
      (B := normal R D none .empty ⊗ real (gl R D) Y)
      (B' := normal R' D' none .empty ⊗ real (gl R' D') (wmap (Sum.map eΛ eκ) Y))
      rfl rfl rfl rfl (Words.start Y) = Words.start (wmap (Sum.map eΛ eκ) Y) := by
  unfold Words.start
  rw [Φ.on_comp_at (.tensor .empty Y) (𝟙_ K ⊗ real (gl R D) Y)
      (𝟙_ K' ⊗ real (gl R' D') (wmap (Sum.map eΛ eκ) Y)),
    Φ.on_leftUnitor_inv (X := Y) rfl rfl,
    Φ.on_whiskerRight (X := .empty) (X₂ := .tensor (remW Λ none) (symW κ .empty)) (Y := Y) rfl rfl rfl rfl
      rfl rfl,
    Φ.on_rightUnitor_inv (X := .empty) rfl rfl]

/-- **The encodings of the image data are the images of the encodings** (Lemma 43.2): the blocks of the
encoding of the image of a word are the images of the blocks of its encoding. -/
theorem encodings_mapR (E : Decompositions κ Λ R D) (Y : Word (Λ ⊕ κ)) :
    encodings (P.mapR Φ) (E.mapR Φ) (wmap (Sum.map eΛ eκ) Y) =
      (encodings P E Y).map fun p => ⟨p.1.map eκ, wmap eΛ p.2.1,
        Φ.on (X := Y) (Y := .tensor (remW Λ p.1) (symW κ p.2.1)) rfl (by relabel_word_ident) rfl
          (by relabel_word_ident) p.2.2⟩ := by
  have h : enc (P.mapR Φ) (E.mapR Φ) (wmap (Sum.map eΛ eκ) Y) none .empty =
      (enc P E Y none .empty).map Φ.encR := Φ.enc_mapR P E Y none .empty
  unfold encodings
  rw [h, List.map_map, List.map_map]
  refine List.map_congr_left fun p _ => block_ext ?_
  symm
  rw [Φ.on_comp_at (.tensor (.tensor (remW Λ none) (symW κ .empty)) Y) (normal R D none .empty ⊗ real (gl R D) Y)
      (normal R' D' none .empty ⊗ real (gl R' D') (wmap (Sum.map eΛ eκ) Y)) rfl rfl, Φ.on_start]
  rfl

end RelabelFunctor

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

variable (dims : List ℕ) (e : κ ≃ Fin (dims.length - 2))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)
  (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0)
  (Φ : WordFunctor d (BalObj.monoidalDagger A₀) (gl R D) (balW A₀ e))

/-- **The flat reading of a map of `C` between words with the flat codes `lX`, `lY`**, through the word
functor `Φ` into the balanced word category. -/
def PhiRd (lX lY : List ℕ) (Mt : FM) : Prop :=
  ∃ (X Y : Word (Bool ⊕ κ)) (g : real (gl R D) X ⟶ real (gl R D) Y),
    gcodes e X = lX ∧ gcodes e Y = lY ∧ (balData A₀ dims hcard).flatCat.read (Φ.map g) = Mt

/-- The reading of the image of a map of normal words is the reading of a map of `C` between the normal
words. -/
theorem read_nrmR {i j : Option κ} {U V : Word Bool} (f : normal R D i U ⟶ normal R D j V) :
    (balData A₀ dims hcard).flatCat.read ((balΨ dims e A₀ Φ).nrmR f) =
      (balData A₀ dims hcard).flatCat.read (Φ.map (X := .tensor (remW Bool i) (symW κ U))
        (Y := .tensor (remW Bool j) (symW κ V))
        (eqToHom (real_normW R D i U) ≫ f ≫ eqToHom (real_normW R D j V).symm)) := by
  exact ((balData A₀ dims hcard).flatCat.read_eqToHom
      (real_normR boolFin e (shR A₀) (shD A₀) i U).symm (real_normR boolFin e (shR A₀) (shD A₀) j V)
      ((balΨ dims e A₀ Φ).map (eqToHom (real_normW R D i U) ≫ f ≫ eqToHom (real_normW R D j V).symm))).trans
    ((balData A₀ dims hcard).flatCat.read_eqToHom (real_balW A₀ e _).symm (real_balW A₀ e _)
      (Φ.map (eqToHom (real_normW R D i U) ≫ f ≫ eqToHom (real_normW R D j V).symm)))

/-- The reading of the image of a map between readings of words is the reading of a map of `C` between
the words. -/
theorem read_on {X Y : Word (Bool ⊕ κ)} {A B : C} {A' B' : BalObj A₀} (hA : real (gl R D) X = A)
    (hB : real (gl R D) Y = B) (hA' : real (gl (shR A₀ (n := dims.length - 2)) (shD A₀))
      (wmap (Sum.map boolFin e) X) = A')
    (hB' : real (gl (shR A₀ (n := dims.length - 2)) (shD A₀)) (wmap (Sum.map boolFin e) Y) = B')
    (f : A ⟶ B) :
    (balData A₀ dims hcard).flatCat.read ((balΨ dims e A₀ Φ).on hA hB hA' hB' f) =
      (balData A₀ dims hcard).flatCat.read (Φ.map (eqToHom hA ≫ f ≫ eqToHom hB.symm)) :=
  ((balData A₀ dims hcard).flatCat.read_eqToHom hA'.symm hB' _).trans
    ((balData A₀ dims hcard).flatCat.read_eqToHom (real_balW A₀ e _).symm (real_balW A₀ e _) _)

/-- The flat reading of the image of a map between normal words is read by the code lists of the
    words. -/
theorem phiRd_nrmR {i j : Option κ} {U V : Word Bool} (f : normal R D i U ⟶ normal R D j V) :
    PhiRd dims e A₀ hcard Φ (gcodes e (.tensor (remW Bool i) (symW κ U)))
      (gcodes e (.tensor (remW Bool j) (symW κ V)))
      ((balData A₀ dims hcard).flatCat.read ((balΨ dims e A₀ Φ).nrmR f)) :=
  ⟨_, _, _, rfl, rfl, (read_nrmR dims e A₀ hcard Φ f).symm⟩

variable (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (consts G : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok))

local notation "SK" => balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
local notation "M" => balM dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
local notation "Dt" => balDt dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra

/-- The code list of a symmetric word is its symmetric code list in the skeleton. -/
theorem gcodes_symW : ∀ U : Word Bool,
    gcodes e (symW κ U) = (SK).shape.sl (wmap boolFin U)
  | .empty => rfl
  | .letter b => by cases b <;> rfl
  | .tensor U V => by
    simp only [gcodes, leaves, List.map_append] at *
    rw [show (SK).shape.sl (wmap boolFin (.tensor U V)) =
      (SK).shape.sl (wmap boolFin U) ++ (SK).shape.sl (wmap boolFin V) from rfl,
      ← gcodes_symW U, ← gcodes_symW V]
    rfl

/-- **The flat codes of a normal word of `C` are those of its image in the shape.** -/
theorem gcodes_normW (i : Option κ) (U : Word Bool) :
    gcodes e (.tensor (remW Bool i) (symW κ U)) =
      (SK).shape.rl (i.map e) ++ (SK).shape.sl (wmap boolFin U) := by
  rw [show gcodes e (.tensor (remW Bool i) (symW κ U)) = gcodes e (remW Bool i) ++ gcodes e (symW κ U) by
    simp only [gcodes, leaves, List.map_append], gcodes_symW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]
  congr 1
  cases i with
  | none => rfl
  | some l =>
    show [2 + (e l).val + 1] = [2 + (e l).val + 1]
    rfl

include hbs in
/-- **The listed terms of every tested space of the balanced model read maps of `C`** between words with the
codes of the tested words Lemma 43.2, for data passing the checks of the word lemma with symmetric
spaces `𝒮` containing the listed symmetric generators. -/
theorem hterms_phiRd (𝒮 : SymmetricSpaces D d) (h : AppendChecks 𝒮 bs (centralPassages R Z) E (listGens sg))
    (hsg : ∀ g ∈ sg, g.2.2 ∈ 𝒮.S g.1 g.2.1) (qs : List (List ℕ × List ℕ × List (List ℕ))) :
    ∀ (i j : Option (Fin (dims.length - 2))) (U V : Word (Fin 2)), ∀ f ∈ ((M).withQ qs).hterms i j U V,
      PhiRd dims e A₀ hcard Φ ((SK).shape.rl i ++ (SK).shape.sl U) ((SK).shape.rl j ++ (SK).shape.sl V)
        ((M).r.read f) := by
  intro i j U V
  obtain ⟨i₀, rfl⟩ : ∃ i₀ : Option κ, i = i₀.map e := ⟨i.map e.symm, (map_symm_option e i).symm⟩
  obtain ⟨j₀, rfl⟩ : ∃ j₀ : Option κ, j = j₀.map e := ⟨j.map e.symm, (map_symm_option e j).symm⟩
  obtain ⟨U₀, rfl⟩ : ∃ U₀ : Word Bool, U = wmap boolFin U₀ :=
    ⟨wmap boolFin.symm U, (wmap_symm boolFin U).symm⟩
  obtain ⟨V₀, rfl⟩ : ∃ V₀ : Word Bool, V = wmap boolFin V₀ :=
    ⟨wmap boolFin.symm V, (wmap_symm boolFin V).symm⟩
  intro f hf
  have hD := (balDt_matches dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).withQ qs
  have hS := (bal_slots dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).withQ qs
  have hH := Model.hterms_mem hD (Model.hr_of_slots hS) (Model.hb_of_slots hS) _ _ _ _ f hf
  have hH' : f ∈ H (balSB dims e A₀ Φ 𝒮) (balBs dims e A₀ Φ bs) (i₀.map e) (wmap boolFin U₀) (j₀.map e)
      (wmap boolFin V₀) := by
    have hsym := sym_eqB dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra 𝒮 h hsg
    have e1 : ((Dt).withQ qs).sym = (Dt).sym := rfl
    rw [e1, hsym] at hH
    exact hH
  obtain ⟨f₀, -, rfl⟩ := (balΨ dims e A₀ Φ).H_mapR_le hH'
  have key := phiRd_nrmR dims e A₀ hcard Φ f₀
  rw [gcodes_normW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra,
    gcodes_normW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra] at key
  exact key

/-- **The flat codes of a word of `C` are those of its image in the shape.** -/
theorem gcodes_wmap : ∀ Y : Word (Bool ⊕ κ),
    gcodes e Y = (SK).shape.gl' (wmap (Sum.map boolFin e) Y)
  | .empty => rfl
  | .letter (.inl a) => by cases a <;> rfl
  | .letter (.inr _) => rfl
  | .tensor Y₁ Y₂ => by
    rw [show gcodes e (.tensor Y₁ Y₂) = gcodes e Y₁ ++ gcodes e Y₂ by simp only [gcodes, leaves, List.map_append],
      gcodes_wmap Y₁, gcodes_wmap Y₂]
    rfl

/-- **The blocks of the encoding of every general word of the balanced model read maps of `C`** between
words with the codes of the general word and of the block Lemma 43.2. -/
theorem encodings_phiRd (X : Word (Fin 2 ⊕ Fin (dims.length - 2))) :
    ∀ p ∈ encodings (Dt).P (Dt).E X,
      PhiRd dims e A₀ hcard Φ ((SK).shape.gl' X) ((SK).shape.rl p.1 ++ (SK).shape.sl p.2.1)
        ((M).r.read p.2.2) := by
  obtain ⟨Y₀, rfl⟩ : ∃ Y₀ : Word (Bool ⊕ κ), X = wmap (Sum.map boolFin e) Y₀ :=
    ⟨wmap (Equiv.sumCongr boolFin e).symm X, (wmap_symm (Equiv.sumCongr boolFin e) X).symm⟩
  intro p hp
  have h := (balΨ dims e A₀ Φ).encodings_mapR (centralPassages R Z) E Y₀
  have hp' : p ∈ encodings ((centralPassages R Z).mapR (balΨ dims e A₀ Φ)) (E.mapR (balΨ dims e A₀ Φ))
      (wmap (Sum.map boolFin e) Y₀) := hp
  rw [h] at hp'
  obtain ⟨p₀, -, rfl⟩ := List.mem_map.1 hp'
  exact ⟨Y₀, .tensor (remW Bool p₀.1) (symW κ p₀.2.1), _,
    gcodes_wmap dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra Y₀,
    gcodes_normW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra p₀.1 p₀.2.1,
    (read_on dims e A₀ hcard Φ _ _ _ _ p₀.2.2).symm⟩

end SymPlGH.Decision.Compile.Bal
