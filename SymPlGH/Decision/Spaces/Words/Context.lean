module

public import SymPlGH.Decision.Spaces.Words.AppendAll

/-!
# Identities, right tensoring and coherence maps among the encoded maps

See Lemma 43.2 (appending a letter, where `E_X E_X^* ∈ H`, and arbitrary contexts). With the checks of `AppendChecks`:

* the identity of every general word is encoded in `H` (`Hfam.id_mem`), by
  appending the word to the identity of the unit;
* encoded maps stay encoded after tensoring on the right with any word
  (`Hfam.whiskerRight_mem`): the blocks are those of the map with the word
  appended;
* a unitary map whose blocks are the blocks of the target after it
  (`EncRel`) is encoded (`Hfam.mem_of_encRel`); the associators and unitors
  are such maps, also after tensoring with words on either side.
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

/-- Every encoding of a word is the start map followed by an encoding block. -/
theorem mem_encodings {X : Word (Λ ⊕ κ)} {Q : Block R D (real (gl R D) X)}
    (hQ : Q ∈ encodings P E X) :
    ∃ p ∈ enc P E X none .empty, Q = ⟨p.1, p.2.1, start X ≫ p.2.2⟩ := by
  simp only [encodings, List.mem_map] at hQ
  obtain ⟨p, hp, rfl⟩ := hQ
  exact ⟨p, hp, rfl⟩

/-- The identity of the empty normal word lies in `H`. -/
theorem one_mem_H_unit : (𝟙 (normal R D none .empty)) ∈ H 𝒮 bs none .empty none .empty := by
  have := whiskerLeft_mem (𝒮 := 𝒮) (bs := bs) (R := R) none (𝒮.id_mem .empty)
  rwa [MonoidalCategory.whiskerLeft_id] at this

/-- **Identities are encoded** (`E_X E_X^* ∈ H`). -/
theorem Hfam.id_mem (ch : AppendChecks 𝒮 bs P E gens) (X : Word (Λ ⊕ κ)) :
    𝟙 (real (gl R D) X) ∈ Hfam 𝒮 bs P E X X := by
  intro Q hQ Q' hQ'
  obtain ⟨p, hp, rfl⟩ := mem_encodings hQ
  obtain ⟨q, hq, rfl⟩ := mem_encodings hQ'
  have h := appendGood_of_mem ch X one_mem_H_unit p hp q hq
  have hs := (start_unitary (d := d) (R := R) (D := D) X).2
  have e : d.adjoint (start X ≫ p.2.2) ≫ 𝟙 _ ≫ start X ≫ q.2.2 =
      d.adjoint p.2.2 ≫ 𝟙 (normal R D none .empty) ▷ real (gl R D) X ≫ q.2.2 := by
    rw [d.adjoint_comp, Category.id_comp, Category.assoc, ← Category.assoc (d.adjoint (start X)),
      hs, Category.id_comp, MonoidalCategory.id_whiskerRight, Category.id_comp]
  simp only
  rw [e]
  exact h

/-- Every encoding of a tensor of words is the product of an encoding of the first word and one of
    the second. -/
theorem mem_encodings_tensor {X Z : Word (Λ ⊕ κ)} {Q : Block R D (real (gl R D) (.tensor X Z))}
    (hQ : Q ∈ encodings P E (.tensor X Z)) :
    ∃ p ∈ enc P E X none .empty, ∃ q ∈ enc P E Z p.1 p.2.1,
      Q = ⟨q.1, q.2.1, (start X ≫ p.2.2) ▷ real (gl R D) Z ≫ q.2.2⟩ := by
  obtain ⟨r, hr, rfl⟩ := mem_encodings hQ
  simp only [enc, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨p, hp, q, hq, rfl⟩ := hr
  refine ⟨p, hp, q, hq, ?_⟩
  simp only [start]
  congr 2
  monoidal

/-- **Right tensoring keeps encoded maps.** -/
theorem Hfam.whiskerRight_mem (ch : AppendChecks 𝒮 bs P E gens) {X Y : Word (Λ ⊕ κ)}
    {f : real (gl R D) X ⟶ real (gl R D) Y} (hf : f ∈ Hfam 𝒮 bs P E X Y) (Z : Word (Λ ⊕ κ)) :
    f ▷ real (gl R D) Z ∈ Hfam 𝒮 bs P E (.tensor X Z) (.tensor Y Z) := by
  intro Q hQ Q' hQ'
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_encodings_tensor hQ
  obtain ⟨p', hp', q', hq', rfl⟩ := mem_encodings_tensor hQ'
  have inner := hf ⟨p.1, p.2.1, start X ≫ p.2.2⟩ (List.mem_map.2 ⟨p, hp, rfl⟩)
    ⟨p'.1, p'.2.1, start Y ≫ p'.2.2⟩ (List.mem_map.2 ⟨p', hp', rfl⟩)
  have h := appendGood_of_mem ch Z inner q hq q' hq'
  have e : d.adjoint ((start X ≫ p.2.2) ▷ real (gl R D) Z ≫ q.2.2) ≫ f ▷ real (gl R D) Z ≫
        (start Y ≫ p'.2.2) ▷ real (gl R D) Z ≫ q'.2.2 =
      d.adjoint q.2.2 ≫ (d.adjoint (start X ≫ p.2.2) ≫ f ≫ start Y ≫ p'.2.2) ▷ real (gl R D) Z ≫
        q'.2.2 := by
    simp only [d.adjoint_comp, d.adjoint_whiskerRight, MonoidalCategory.comp_whiskerRight,
      Category.assoc]
  simp only
  rw [e]
  exact h


variable (P E) in
/-- The blocks of the encoding of `X` are those of `Y` after `c`. -/
def EncRel {X Y : Word (Λ ⊕ κ)} (c : real (gl R D) X ⟶ real (gl R D) Y) : Prop :=
  ∀ (i : Option κ) (U : Word Λ), ∀ p ∈ enc P E X i U, ∃ p' ∈ enc P E Y i U,
    p = ⟨p'.1, p'.2.1, normal R D i U ◁ c ≫ p'.2.2⟩

/-- Associators are compatible with encodings. -/
theorem encRel_assoc (X Y Z : Word (Λ ⊕ κ)) :
    EncRel P E (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
      (α_ (real (gl R D) X) (real (gl R D) Y) (real (gl R D) Z)).hom := by
  intro i U p hp
  simp only [enc, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨pq, ⟨p₁, hp₁, q₁, hq₁, rfl⟩, r, hr, rfl⟩ := hp
  refine ⟨⟨r.1, r.2.1, (α_ _ _ _).inv ≫ p₁.2.2 ▷ _ ≫ ((α_ _ _ _).inv ≫ q₁.2.2 ▷ _ ≫ r.2.2)⟩, ?_, ?_⟩
  · simp only [enc, List.mem_flatMap, List.mem_map]
    exact ⟨p₁, hp₁, ⟨r.1, r.2.1, (α_ _ _ _).inv ≫ q₁.2.2 ▷ _ ≫ r.2.2⟩, ⟨q₁, hq₁, r, hr, rfl⟩, rfl⟩
  · congr 2
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    monoidal

/-- Left unitors are compatible with encodings. -/
theorem encRel_leftUnitor (X : Word (Λ ⊕ κ)) :
    EncRel P E (X := .tensor .empty X) (Y := X) (λ_ (real (gl R D) X)).hom := by
  intro i U p hp
  simp only [enc, List.mem_flatMap, List.mem_map, List.mem_singleton] at hp
  obtain ⟨_, rfl, q, hq, rfl⟩ := hp
  refine ⟨q, hq, ?_⟩
  congr 2
  monoidal

/-- Right unitors are compatible with encodings. -/
theorem encRel_rightUnitor (X : Word (Λ ⊕ κ)) :
    EncRel P E (X := .tensor X .empty) (Y := X) (ρ_ (real (gl R D) X)).hom := by
  intro i U p hp
  simp only [enc, List.mem_flatMap, List.mem_map, List.mem_singleton] at hp
  obtain ⟨q, hq, _, rfl, rfl⟩ := hp
  refine ⟨q, hq, ?_⟩
  congr 2
  simp only [real]
  monoidal

/-- Maps compatible with encodings are closed under right whiskering. -/
theorem encRel_whiskerRight {X Y : Word (Λ ⊕ κ)} {c : real (gl R D) X ⟶ real (gl R D) Y}
    (hc : EncRel P E c) (Z : Word (Λ ⊕ κ)) :
    EncRel P E (X := .tensor X Z) (Y := .tensor Y Z) (c ▷ real (gl R D) Z) := by
  intro i U p hp
  simp only [enc, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨p₁, hp₁, q, hq, rfl⟩ := hp
  obtain ⟨p₁', hp₁', rfl⟩ := hc i U p₁ hp₁
  refine ⟨⟨q.1, q.2.1, (α_ _ _ _).inv ≫ p₁'.2.2 ▷ _ ≫ q.2.2⟩, ?_, ?_⟩
  · simp only [enc, List.mem_flatMap, List.mem_map]
    exact ⟨p₁', hp₁', q, hq, rfl⟩
  · congr 2
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    monoidal

/-- Maps compatible with encodings are closed under left whiskering. -/
theorem encRel_whiskerLeft {X Y : Word (Λ ⊕ κ)} {c : real (gl R D) X ⟶ real (gl R D) Y}
    (hc : EncRel P E c) (Z : Word (Λ ⊕ κ)) :
    EncRel P E (X := .tensor Z X) (Y := .tensor Z Y) (real (gl R D) Z ◁ c) := by
  intro i U p hp
  simp only [enc, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨p₁, hp₁, q, hq, rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hc p₁.1 p₁.2.1 q hq
  refine ⟨⟨q'.1, q'.2.1, (α_ _ _ _).inv ≫ p₁.2.2 ▷ _ ≫ q'.2.2⟩, ?_, ?_⟩
  · simp only [enc, List.mem_flatMap, List.mem_map]
    exact ⟨p₁, hp₁, q', hq', rfl⟩
  · congr 2
    rw [← whisker_exchange_assoc]
    monoidal

/-- The start map is natural. -/
theorem start_natural {X Y : Word (Λ ⊕ κ)} (c : real (gl R D) X ⟶ real (gl R D) Y) :
    c ≫ start Y = start X ≫ normal R D none .empty ◁ c := by
  simp only [start]
  monoidal

/-- **A unitary map whose blocks are those of the target after it is encoded.** -/
theorem Hfam.mem_of_encRel (ch : AppendChecks 𝒮 bs P E gens) {X Y : Word (Λ ⊕ κ)}
    {c : real (gl R D) X ⟶ real (gl R D) Y} (hu : IsUnitary d c)
    (hc : EncRel P E c) : c ∈ Hfam 𝒮 bs P E X Y := by
  intro Q hQ Q' hQ'
  obtain ⟨p, hp, rfl⟩ := mem_encodings hQ
  obtain ⟨p', hp', rfl⟩ := hc none .empty p hp
  have hid := Hfam.id_mem ch Y ⟨p'.1, p'.2.1, start Y ≫ p'.2.2⟩ (List.mem_map.2 ⟨p', hp', rfl⟩) Q' hQ'
  have hs := (start_unitary (d := d) (R := R) (D := D) X).2
  have hsY := (start_unitary (d := d) (R := R) (D := D) Y).2
  have e : d.adjoint (start X ≫ normal R D none .empty ◁ c ≫ p'.2.2) ≫ c ≫ Q'.2.2 =
      d.adjoint (start Y ≫ p'.2.2) ≫ 𝟙 _ ≫ Q'.2.2 := by
    obtain ⟨q, hq, rfl⟩ := mem_encodings hQ'
    have l1 : d.adjoint (start X ≫ normal R D none .empty ◁ c ≫ p'.2.2) ≫ c ≫ start Y ≫ q.2.2 =
        d.adjoint p'.2.2 ≫ q.2.2 := by
      rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft]
      simp only [Category.assoc]
      rw [← Category.assoc c (start Y), start_natural]
      simp only [Category.assoc]
      rw [reassoc_of% hs, ← MonoidalCategory.whiskerLeft_comp_assoc, hu.2,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    have l2 : d.adjoint (start Y ≫ p'.2.2) ≫ 𝟙 _ ≫ start Y ≫ q.2.2 = d.adjoint p'.2.2 ≫ q.2.2 := by
      rw [d.adjoint_comp, Category.id_comp]
      simp only [Category.assoc]
      rw [reassoc_of% hsY]
    exact l1.trans l2.symm
  simp only
  rw [e]
  exact hid

end SymPlGH.Decision.Spaces.Words
