module

public import SymPlGH.Decision.Spaces.Words.Passage

/-!
# Encodings of general words by normal words

Lemma 43.2, the transitions `T` and their composites `E`. The supplied
isometries `e_{il} : R_i R_l → ⊕ R_k B` are lists of blocks
(`Decompositions`). Appending a letter `L` to a normal word `R_i U` is
`T_{iU,L} = (e_{i,L} 1_U)(1_i c_{U,L})`: a new symmetric letter goes before
the old symmetric suffix, and a remainder letter is absorbed by `e`. The
successive transitions reading a general word `Y` from `R_i U` are the blocks
`enc P E Y i U`; from the unit they give the encoding `encodings X` of a
general word `X`. With unitary passages and isometric `e`, every encoding is
an isometry (`enc_isometry`, `encodings_isometry`).

A map `f : X → Y` between general words is *encoded in `H`* when every block
`q f p*` of `E_Y f E_X^*` lies in `H` (`Hfam`). These spaces are closed under
linear combinations, composition (`Hfam.comp_mem`, inserting `E^* E = 1` at
the join) and adjoints (`Hfam.adjoint_mem`).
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

section Lists

variable {X Y Z : C}

/-- Composition distributes over a list sum on the left factor. -/
theorem list_sum_comp {ι : Type*} (l : List ι) (f : ι → (X ⟶ Y)) (g : Y ⟶ Z) :
    (l.map f).sum ≫ g = (l.map fun i => f i ≫ g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Preadditive.add_comp, ih]

/-- Composition distributes over a list sum on the right factor. -/
theorem comp_list_sum {ι : Type*} (l : List ι) (f : X ⟶ Y) (g : ι → (Y ⟶ Z)) :
    f ≫ (l.map g).sum = (l.map fun i => f ≫ g i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Preadditive.comp_add, ih]

/-- Right whiskering distributes over a list sum. -/
theorem list_sum_whiskerRight {ι : Type*} (l : List ι) (f : ι → (X ⟶ Y)) (W : C) :
    (l.map f).sum ▷ W = (l.map fun i => f i ▷ W).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [MonoidalPreadditive.add_whiskerRight, ih]

/-- The sum over a `flatMap` is the sum of the sums over the parts. -/
theorem list_sum_flatMap {ι ι' M : Type*} [AddCommMonoid M] (l : List ι) (g : ι → List ι')
    (f : ι' → M) : ((l.flatMap g).map f).sum = (l.map fun i => ((g i).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- A list sum of members of a submodule lies in it. -/
theorem list_sum_mem {M : Type*} [AddCommMonoid M] [Module ℂ M] (S : Submodule ℂ M) {ι : Type*}
    (l : List ι) (f : ι → M) (h : ∀ i ∈ l, f i ∈ S) : (l.map f).sum ∈ S := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact S.add_mem (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

end Lists

/-- A block of a decomposition of an object into normal words. -/
abbrev Block (R : κ → C) (D : Λ → C) (A : C) : Type _ :=
  Σ (k : Option κ) (V : Word Λ), A ⟶ normal R D k V

/-- A list of blocks is an isometry: `∑ p p* = 1`. -/
def IsIsometryList (d : MonoidalDagger C) {A : C} (bl : List (Block R D A)) : Prop :=
  (bl.map fun p => p.2.2 ≫ d.adjoint p.2.2).sum = 𝟙 A

/-- The supplied isometries `e_{il} : R_i R_l → ⊕ R_k B` of Lemma 43.2, as
lists of blocks. -/
structure Decompositions (κ Λ : Type) (R : κ → C) (D : Λ → C) where
  blocks : ∀ (i : Option κ) (l : κ), List (Block R D (rem R i ⊗ gl R D (.inr l)))

section Enc

variable (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D)

/-- The successive transitions `E_{iU;Y}` reading the general word `Y` from
the normal word `R_i U`, as blocks. -/
def enc : (Y : Word (Λ ⊕ κ)) → (i : Option κ) → (U : Word Λ) →
    List (Block R D (normal R D i U ⊗ real (gl R D) Y))
  | .empty, i, U => [⟨i, U, (ρ_ _).hom⟩]
  | .letter (.inl a), i, U =>
      [⟨i, .tensor (.letter a) U, (α_ _ _ _).hom ≫ rem R i ◁ P.passLetter U (.inl a)⟩]
  | .letter (.inr l), i, U => (E.blocks i l).map fun x =>
      ⟨x.1, .tensor x.2.1 U, (α_ _ _ _).hom ≫ rem R i ◁ P.passLetter U (.inr l) ≫
        (α_ _ _ _).inv ≫ x.2.2 ▷ real D U ≫ (α_ _ _ _).hom⟩
  | .tensor Y₁ Y₂, i, U => (enc Y₁ i U).flatMap fun p =>
      (enc Y₂ p.1 p.2.1).map fun q => ⟨q.1, q.2.1, (α_ _ _ _).inv ≫ p.2.2 ▷ _ ≫ q.2.2⟩

/-- The start `X → R₀ 1 X` of the encoding from the unit. -/
def start (X : Word (Λ ⊕ κ)) : real (gl R D) X ⟶ normal R D none .empty ⊗ real (gl R D) X :=
  (λ_ _).inv ≫ (ρ_ (𝟙_ C)).inv ▷ _

/-- **The encoding `E_X`** of a general word from the unit. -/
def encodings (X : Word (Λ ⊕ κ)) : List (Block R D (real (gl R D) X)) :=
  (enc P E X none .empty).map fun p => ⟨p.1, p.2.1, start X ≫ p.2.2⟩

/-- The supplied decompositions are isometries. -/
def Decompositions.Isometric (d : MonoidalDagger C) : Prop :=
  ∀ i l, IsIsometryList d (E.blocks i l)

variable {P E}

open LetterPassages in
/-- For unitary passages and isometric decompositions, the encodings of every word form an
    isometric list. -/
theorem enc_isometry (hP : P.Unitary d) (hE : E.Isometric d) :
    ∀ (Y : Word (Λ ⊕ κ)) (i : Option κ) (U : Word Λ), IsIsometryList d (enc P E Y i U)
  | .empty, i, U => by
    simp [IsIsometryList, enc, d.adjoint_rightUnitor]
  | .letter (.inl a), i, U => by
    simp only [IsIsometryList, enc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    exact (isUnitary_comp (isUnitary_assoc_hom _ _ _)
      (isUnitary_whiskerLeft _ (passLetter_unitary hP U _))).1
  | .letter (.inr l), i, U => by
    simp only [IsIsometryList, enc, List.map_map, Function.comp_def]
    have hA := (isUnitary_comp (isUnitary_assoc_hom _ _ _) (isUnitary_comp
      (isUnitary_whiskerLeft (rem R i) (passLetter_unitary hP U (.inr l)))
      (isUnitary_assoc_inv _ _ _))).1
    have key : ∀ x : Block R D (rem R i ⊗ gl R D (.inr l)),
        ((α_ _ _ _).hom ≫ rem R i ◁ P.passLetter U (.inr l) ≫ (α_ _ _ _).inv ≫
            x.2.2 ▷ real D U ≫ (α_ _ _ _).hom) ≫
          d.adjoint ((α_ _ _ _).hom ≫ rem R i ◁ P.passLetter U (.inr l) ≫ (α_ _ _ _).inv ≫
            x.2.2 ▷ real D U ≫ (α_ _ _ _).hom) =
        ((α_ _ _ _).hom ≫ rem R i ◁ P.passLetter U (.inr l) ≫ (α_ _ _ _).inv) ≫
          (x.2.2 ≫ d.adjoint x.2.2) ▷ real D U ≫
            d.adjoint ((α_ _ _ _).hom ≫ rem R i ◁ P.passLetter U (.inr l) ≫ (α_ _ _ _).inv) := by
      intro x
      simp only [d.adjoint_comp, d.adjoint_whiskerRight, adjoint_associator_inv',
        d.adjoint_associator, MonoidalCategory.comp_whiskerRight, Category.assoc,
        Iso.hom_inv_id_assoc]
    simp only [key]
    rw [← comp_list_sum, ← list_sum_comp, ← list_sum_whiskerRight]
    have hx := hE i l
    simp only [IsIsometryList] at hx
    rw [hx, MonoidalCategory.id_whiskerRight, Category.id_comp]
    exact hA
  | .tensor Y₁ Y₂, i, U => by
    simp only [IsIsometryList, enc, list_sum_flatMap, List.map_map, Function.comp_def]
    have key : ∀ (p : Block R D (normal R D i U ⊗ real (gl R D) Y₁))
        (q : Block R D (normal R D p.1 p.2.1 ⊗ real (gl R D) Y₂)),
        ((α_ _ _ _).inv ≫ p.2.2 ▷ real (gl R D) Y₂ ≫ q.2.2) ≫
            d.adjoint ((α_ _ _ _).inv ≫ p.2.2 ▷ real (gl R D) Y₂ ≫ q.2.2) =
          (α_ _ _ _).inv ≫ p.2.2 ▷ _ ≫ (q.2.2 ≫ d.adjoint q.2.2) ≫
            d.adjoint p.2.2 ▷ _ ≫ (α_ _ _ _).hom := by
      intro p q
      simp only [d.adjoint_comp, d.adjoint_whiskerRight, adjoint_associator_inv', Category.assoc]
    simp only [key]
    have inner : ∀ p : Block R D (normal R D i U ⊗ real (gl R D) Y₁),
        ((enc P E Y₂ p.1 p.2.1).map fun q => (α_ _ _ _).inv ≫ p.2.2 ▷ real (gl R D) Y₂ ≫
          (q.2.2 ≫ d.adjoint q.2.2) ≫ d.adjoint p.2.2 ▷ _ ≫ (α_ _ _ _).hom).sum =
        (α_ _ _ _).inv ≫ (p.2.2 ≫ d.adjoint p.2.2) ▷ real (gl R D) Y₂ ≫ (α_ _ _ _).hom := by
      intro p
      have hq := enc_isometry hP hE Y₂ p.1 p.2.1
      simp only [IsIsometryList] at hq
      rw [← comp_list_sum, ← comp_list_sum]
      simp only [← Category.assoc]
      rw [← list_sum_comp, ← list_sum_comp]
      simp only [Category.assoc]
      rw [hq, Category.id_comp, ← MonoidalCategory.comp_whiskerRight_assoc]
    simp only [inner]
    rw [← comp_list_sum, ← list_sum_comp, ← list_sum_whiskerRight]
    have hp := enc_isometry hP hE Y₁ i U
    simp only [IsIsometryList] at hp
    rw [hp, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- The start map of every word is unitary. -/
theorem start_unitary (X : Word (Λ ⊕ κ)) : IsUnitary d (start (R := R) (D := D) X) :=
  LetterPassages.isUnitary_comp (LetterPassages.isUnitary_leftUnitor_inv _)
    (LetterPassages.isUnitary_whiskerRight (LetterPassages.isUnitary_rightUnitor_inv _) _)

/-- For unitary passages and isometric decompositions, the encodings of every word form an
    isometric list. -/
theorem encodings_isometry (hP : P.Unitary d) (hE : E.Isometric d) (X : Word (Λ ⊕ κ)) :
    IsIsometryList d (encodings P E X) := by
  have h := enc_isometry hP hE X none .empty
  simp only [IsIsometryList] at h ⊢
  simp only [encodings, List.map_map, Function.comp_def, d.adjoint_comp, Category.assoc]
  rw [← comp_list_sum]
  simp only [← Category.assoc]
  rw [← list_sum_comp]
  rw [h, Category.id_comp]
  exact (start_unitary X).1

end Enc

variable (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D) (P : LetterPassages κ Λ R D)
  (E : Decompositions κ Λ R D)

/-- **Maps encoded in `H`**: every block `q f p*` of `E_Y f E_X^*` lies in `H`. -/
def Hfam (X Y : Word (Λ ⊕ κ)) : Submodule ℂ (real (gl R D) X ⟶ real (gl R D) Y) where
  carrier := {f | ∀ p ∈ encodings P E X, ∀ q ∈ encodings P E Y,
    d.adjoint p.2.2 ≫ f ≫ q.2.2 ∈ H 𝒮 bs p.1 p.2.1 q.1 q.2.1}
  add_mem' := by
    intro a b ha hb p hp q hq
    rw [Preadditive.add_comp, Preadditive.comp_add]
    exact Submodule.add_mem _ (ha p hp q hq) (hb p hp q hq)
  zero_mem' := by
    intro p _ q _
    rw [Limits.zero_comp, Limits.comp_zero]
    exact Submodule.zero_mem _
  smul_mem' := by
    intro c a ha p hp q hq
    rw [Linear.smul_comp, Linear.comp_smul]
    exact Submodule.smul_mem _ c (ha p hp q hq)

variable {𝒮 bs P E}

/-- **Composition of encoded maps** (word lemma: intermediate encodings cancel). -/
theorem Hfam.comp_mem (hP : P.Unitary d) (hE : E.Isometric d) (pairs : TestedPairs 𝒮 bs)
    {X Y Z : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}
    {g : real (gl R D) Y ⟶ real (gl R D) Z} (hf : f ∈ Hfam 𝒮 bs P E X Y)
    (hg : g ∈ Hfam 𝒮 bs P E Y Z) : f ≫ g ∈ Hfam 𝒮 bs P E X Z := by
  intro p hp r hr
  have hY := encodings_isometry hP hE Y
  simp only [IsIsometryList] at hY
  have e : d.adjoint p.2.2 ≫ (f ≫ g) ≫ r.2.2 =
      ((encodings P E Y).map fun q => (d.adjoint p.2.2 ≫ f ≫ q.2.2) ≫
        (d.adjoint q.2.2 ≫ g ≫ r.2.2)).sum := by
    rw [show f ≫ g = f ≫ 𝟙 _ ≫ g by simp, ← hY, list_sum_comp, comp_list_sum, list_sum_comp,
      comp_list_sum]
    simp only [Category.assoc]
  rw [e]
  exact list_sum_mem _ _ _ fun q hq =>
    Words.comp_mem pairs (hf p hp q hq) (hg q hq r hr)

/-- **Adjoints of encoded maps.** -/
theorem Hfam.adjoint_mem (adjoints : TestedAdjoints 𝒮 bs) {X Y : Word (Λ ⊕ κ)}
    {f : real (gl R D) X ⟶ real (gl R D) Y} (hf : f ∈ Hfam 𝒮 bs P E X Y) :
    d.adjoint f ∈ Hfam 𝒮 bs P E Y X := by
  intro q hq p hp
  have h := Words.adjoint_mem adjoints (hf p hp q hq)
  simpa only [d.adjoint_comp, d.adjoint_adjoint, Category.assoc] using h

end SymPlGH.Decision.Spaces.Words
