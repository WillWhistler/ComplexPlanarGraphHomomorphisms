module

public import SymPlGH.Decision.Spaces.Words.Passing

/-!
# Contextual maps of generators

See Lemma 43.2. A generator `g : X → Y` of
the whole category slides symmetric letters through it (the first equation of
(4), `SlideWord`), hence symmetric words (`slideWord_of_letters`). The
encodings from the unit pass only through `R₀` and the targets of the blocks of
the decompositions (`Reached`, `enc_reached`), and the second equation of the context tests is
asked at the empty suffix at these remainders (`ContextTest`; Lemma 43.2 uses it
on each summand of the target of `E_P`). Encoding `1_{iU} g` at both ends then
gives maps of `H` for every normal word `R_i U` with `R_i` reached
(`context_mem`): the passage of `U` through `X` and `Y` reduces it to the test
tensored by `1_U`. Consequently `1_Z g` is encoded for every general word `Z`
(`Hfam.whiskerLeft_gen_mem`): the blocks of `E_{ZY}(1_Z g)E_{ZX}^*` are sums
of products of such contextual maps and appended blocks of `E_Z E_Z^*`.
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

/-- The passage of the empty word is the unitors. -/
theorem pass_empty : ∀ X : Word (Λ ⊕ κ),
    P.pass .empty X = (λ_ (real (gl R D) X)).hom ≫ (ρ_ _).inv
  | .empty => by simp only [LetterPassages.pass]; monoidal
  | .letter L => rfl
  | .tensor X₁ X₂ => by
    simp only [LetterPassages.pass, pass_empty X₁, pass_empty X₂]
    monoidal

/-- The passage of a tensor word is the passages of the factors between associators. -/
theorem pass_tensorLeft (U₁ U₂ : Word Λ) : ∀ X : Word (Λ ⊕ κ),
    P.pass (.tensor U₁ U₂) X = (α_ _ _ _).hom ≫ real D U₁ ◁ P.pass U₂ X ≫ (α_ _ _ _).inv ≫
      P.pass U₁ X ▷ real D U₂ ≫ (α_ _ _ _).hom
  | .empty => by simp only [LetterPassages.pass]; monoidal
  | .letter L => rfl
  | .tensor X₁ X₂ => by
    have e1 : P.pass (.tensor U₁ U₂) (.tensor X₁ X₂) =
        𝟙 ((real D U₁ ⊗ real D U₂) ⊗ (real (gl R D) X₁ ⊗ real (gl R D) X₂)) ⊗≫
          ((real D U₁ ◁ P.pass U₂ X₁) ▷ real (gl R D) X₂) ⊗≫
            (P.pass U₁ X₁ ▷ (real D U₂ ⊗ real (gl R D) X₂) ≫
              (real (gl R D) X₁ ⊗ real D U₁) ◁ P.pass U₂ X₂) ⊗≫
              ((real (gl R D) X₁ ◁ P.pass U₁ X₂) ▷ real D U₂) ⊗≫
                𝟙 ((real (gl R D) X₁ ⊗ real (gl R D) X₂) ⊗ (real D U₁ ⊗ real D U₂)) := by
      simp only [LetterPassages.pass, pass_tensorLeft U₁ U₂ X₁, pass_tensorLeft U₁ U₂ X₂,
        MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      monoidal
    rw [e1, ← whisker_exchange]
    simp only [LetterPassages.pass]
    monoidal

variable (P) in
/-- The symmetric word `U` slides through `g`: `c_{U,Y} (1_U g) = (g 1_U) c_{U,X}`. -/
def SlideWord (U : Word Λ) {X Y : Word (Λ ⊕ κ)} (g : real (gl R D) X ⟶ real (gl R D) Y) : Prop :=
  real D U ◁ g ≫ P.pass U Y = P.pass U X ≫ g ▷ real D U

/-- **Slides of letters through `g` extend to symmetric words** by cabling. -/
theorem slideWord_of_letters {X Y : Word (Λ ⊕ κ)} {g : real (gl R D) X ⟶ real (gl R D) Y}
    (h : ∀ a, SlideWord P (.letter a) g) : ∀ U, SlideWord P U g
  | .empty => by
    simp only [SlideWord, pass_empty]
    monoidal
  | .letter a => h a
  | .tensor U₁ U₂ => by
    have ih₁ := slideWord_of_letters h U₁
    have ih₂ := slideWord_of_letters h U₂
    simp only [SlideWord] at ih₁ ih₂ ⊢
    calc real D (.tensor U₁ U₂) ◁ g ≫ P.pass (.tensor U₁ U₂) Y
        = 𝟙 ((real D U₁ ⊗ real D U₂) ⊗ real (gl R D) X) ⊗≫
            real D U₁ ◁ (real D U₂ ◁ g ≫ P.pass U₂ Y) ⊗≫ (P.pass U₁ Y ▷ real D U₂) ⊗≫
              𝟙 (real (gl R D) Y ⊗ (real D U₁ ⊗ real D U₂)) := by
          rw [pass_tensorLeft]
          monoidal
      _ = 𝟙 ((real D U₁ ⊗ real D U₂) ⊗ real (gl R D) X) ⊗≫
            (real D U₁ ◁ P.pass U₂ X) ⊗≫ ((real D U₁ ◁ g ≫ P.pass U₁ Y) ▷ real D U₂) ⊗≫
              𝟙 (real (gl R D) Y ⊗ (real D U₁ ⊗ real D U₂)) := by
          rw [ih₂]
          monoidal
      _ = _ := by
          rw [ih₁, pass_tensorLeft]
          monoidal


/-- The suffix passage is the passage whiskered between associators. -/
theorem passSuffix_eq (i : Option κ) (W U : Word Λ) (X : Word (Λ ⊕ κ)) :
    passSuffix P i W U X = (α_ _ _ _).hom ≫ rem R i ◁ (α_ _ _ _).hom ≫
      rem R i ◁ real D W ◁ P.pass U X ≫ rem R i ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
        (α_ _ _ _).inv ▷ real D U := by
  simp only [passSuffix]
  monoidal

variable (P) in
/-- Pass the plain suffix `U` of `R_i U` through `X`. -/
def passPlain (i : Option κ) (U : Word Λ) (X : Word (Λ ⊕ κ)) :
    normal R D i U ⊗ real (gl R D) X ⟶ (normal R D i .empty ⊗ real (gl R D) X) ⊗ real D U :=
  (rem R i ◁ (λ_ (real D U)).inv) ▷ real (gl R D) X ≫ passSuffix P i .empty U X

/-- The plain passage is unitary when the passages are. -/
theorem passPlain_unitary (hP : P.Unitary d) (i : Option κ) (U : Word Λ) (X : Word (Λ ⊕ κ)) :
    IsUnitary d (passPlain P (R := R) i U X) := by
  open LetterPassages in
  simp only [passPlain, passSuffix_eq]
  exact isUnitary_comp (isUnitary_whiskerRight (isUnitary_whiskerLeft _ (isUnitary_leftUnitor_inv _)) _)
    (isUnitary_comp (isUnitary_assoc_hom _ _ _) (isUnitary_comp (isUnitary_whiskerLeft _
      (isUnitary_assoc_hom _ _ _)) (isUnitary_comp (isUnitary_whiskerLeft _ (isUnitary_whiskerLeft _
        (pass_unitary hP U X))) (isUnitary_comp (isUnitary_whiskerLeft _ (isUnitary_assoc_inv _ _ _))
          (isUnitary_comp (isUnitary_assoc_inv _ _ _) (isUnitary_whiskerRight
            (isUnitary_assoc_inv _ _ _) _))))))

/-- Reading `X` from `R_i U` and from `R_i` with `U` passed through `X` differ
by maps of `H`. -/
theorem passPlain_mem (ch : AppendChecks 𝒮 bs P E gens) (X : Word (Λ ⊕ κ)) (i : Option κ)
    (U : Word Λ) : ∀ q ∈ enc P E X i U, ∀ q₀ ∈ enc P E X i .empty,
      d.adjoint q.2.2 ≫ passPlain P i U X ≫ q₀.2.2 ▷ real D U ≫ (α_ _ _ _).hom ∈
        H 𝒮 bs q.1 q.2.1 q₀.1 (.tensor q₀.2.1 U) := by
  intro q hq q₀ hq₀
  obtain ⟨V'', τ, hτ, hq'⟩ := enc_relabel E X i (compat_leftUnitor_inv (𝒮 := 𝒮) (P := P) U) q hq
  have h := passSuffix_mem ch X i .empty U _ hq' q₀ hq₀
  have hA : IsUnitary d ((rem R i ◁ (λ_ (real D U)).inv) ▷ real (gl R D) X) :=
    LetterPassages.isUnitary_whiskerRight (LetterPassages.isUnitary_whiskerLeft _
      (LetterPassages.isUnitary_leftUnitor_inv _)) _
  have e : d.adjoint q.2.2 ≫ passPlain P i U X ≫ q₀.2.2 ▷ real D U ≫ (α_ _ _ _).hom =
      rem R q.1 ◁ τ ≫ (d.adjoint (d.adjoint ((rem R i ◁ (λ_ (real D U)).inv) ▷ real (gl R D) X) ≫
        q.2.2 ≫ rem R q.1 ◁ τ) ≫ passSuffix P i .empty U X ≫ q₀.2.2 ▷ real D U ≫
          (α_ _ _ _).hom) := by
    simp only [passPlain, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerLeft, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hτ.2.1.1, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  rw [e]
  exact comp_whiskerLeft_mem hτ.1 h

variable (E) in
/-- **The remainders that encodings reach**: `R₀` and the targets of the blocks of the decompositions
(Lemma 43.2: the encodings from the unit only pass through these remainders). -/
def Reached (i : Option κ) : Prop :=
  i = none ∨ ∃ (j : Option κ) (l : κ), ∃ x ∈ E.blocks j l, x.1 = i

/-- **Encodings stay at reached remainders**: reading any word from a reached remainder ends at a
reached remainder. -/
theorem enc_reached : ∀ (Y : Word (Λ ⊕ κ)) (i : Option κ) (U : Word Λ), Reached E i →
    ∀ q ∈ enc P E Y i U, Reached E q.1
  | .empty, i, U, hi, q, hq => by
    simp only [enc, List.mem_singleton] at hq
    subst hq; exact hi
  | .letter (.inl a), i, U, hi, q, hq => by
    simp only [enc, List.mem_singleton] at hq
    subst hq; exact hi
  | .letter (.inr l), i, U, _, q, hq => by
    simp only [enc, List.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact Or.inr ⟨i, l, x, hx, rfl⟩
  | .tensor Y₁ Y₂, i, U, hi, q, hq => by
    simp only [enc, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨p, hp, q', hq', rfl⟩ := hq
    exact enc_reached Y₂ p.1 p.2.1 (enc_reached Y₁ i U hi p hp) q' hq'

/-- The second equation of the context tests at the empty suffix for a generator `g`, at every remainder that
encodings reach (Lemma 43.2). -/
def ContextTest (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D) (P : LetterPassages κ Λ R D)
    (E : Decompositions κ Λ R D) {X Y : Word (Λ ⊕ κ)} (g : real (gl R D) X ⟶ real (gl R D) Y) : Prop :=
  ∀ (i : Option κ), Reached E i → ∀ q₀ ∈ enc P E X i .empty, ∀ q₀' ∈ enc P E Y i .empty,
    d.adjoint q₀.2.2 ≫ normal R D i .empty ◁ g ≫ q₀'.2.2 ∈ H 𝒮 bs q₀.1 q₀.2.1 q₀'.1 q₀'.2.1

/-- The plain passage is natural for maps through which the letters slide. -/
theorem passPlain_natural {X Y : Word (Λ ⊕ κ)} {g : real (gl R D) X ⟶ real (gl R D) Y}
    (hs : ∀ a, SlideWord P (.letter a) g) (i : Option κ) (U : Word Λ) :
    normal R D i U ◁ g ≫ passPlain P i U Y = passPlain P i U X ≫ (normal R D i .empty ◁ g) ▷ real D U := by
  have h := slideWord_of_letters hs U
  simp only [SlideWord] at h
  calc normal R D i U ◁ g ≫ passPlain P i U Y
      = 𝟙 ((rem R i ⊗ real D U) ⊗ real (gl R D) X) ⊗≫ (rem R i ◁ (λ_ (real D U)).inv ▷ real (gl R D) X) ⊗≫
          (rem R i ◁ 𝟙_ C ◁ (real D U ◁ g ≫ P.pass U Y)) ⊗≫
            𝟙 (((rem R i ⊗ 𝟙_ C) ⊗ real (gl R D) Y) ⊗ real D U) := by
        simp only [passPlain, passSuffix]
        monoidal
    _ = _ := by
        rw [h]
        simp only [passPlain, passSuffix]
        monoidal

/-- **Contextual maps of a generator** (Lemma 43.2):
encoding `1_{iU} g` at both ends gives maps of `H`, at every remainder `R_i` that encodings reach. -/
theorem context_mem (ch : AppendChecks 𝒮 bs P E gens) {X Y : Word (Λ ⊕ κ)}
    {g : real (gl R D) X ⟶ real (gl R D) Y} (hs : ∀ a, SlideWord P (.letter a) g)
    (ht : ContextTest 𝒮 bs P E g) (i : Option κ) (hi : Reached E i) (U : Word Λ) :
    ∀ q ∈ enc P E X i U, ∀ q' ∈ enc P E Y i U,
      d.adjoint q.2.2 ≫ normal R D i U ◁ g ≫ q'.2.2 ∈ H 𝒮 bs q.1 q.2.1 q'.1 q'.2.1 := by
  intro q hq q' hq'
  have hX := enc_isometry ch.unitary ch.isometric X i .empty
  have hY := enc_isometry ch.unitary ch.isometric Y i .empty
  simp only [IsIsometryList] at hX hY
  have hCY := (passPlain_unitary ch.unitary i U Y).1
  have e0 : d.adjoint q.2.2 ≫ normal R D i U ◁ g ≫ q'.2.2 =
      d.adjoint q.2.2 ≫ passPlain P i U X ≫ (normal R D i .empty ◁ g) ▷ real D U ≫
        d.adjoint (passPlain P i U Y) ≫ q'.2.2 := by
    rw [← reassoc_of% (passPlain_natural hs i U), reassoc_of% hCY]
  have eg : (normal R D i .empty ◁ g) ▷ real D U =
      ((enc P E X i .empty).map fun p => p.2.2 ≫ d.adjoint p.2.2).sum ▷ real D U ≫
        (normal R D i .empty ◁ g) ▷ real D U ≫
          ((enc P E Y i .empty).map fun p => p.2.2 ≫ d.adjoint p.2.2).sum ▷ real D U := by
    rw [hX, hY]; simp
  rw [e0, eg]
  simp only [list_sum_whiskerRight, list_sum_comp, comp_list_sum, Category.assoc]
  refine list_sum_mem _ _ _ fun q₀' hq₀' => ?_
  refine list_sum_mem _ _ _ fun q₀ hq₀ => ?_
  have f₁ := passPlain_mem ch X i U q hq q₀ hq₀
  have f₂ := extend_mem (U := .tensor q₀.2.1 U) (V' := U) (ht i hi q₀ hq₀ q₀' hq₀') (𝒮.id_mem _)
  have f₃ := Words.adjoint_mem ch.adjoints (passPlain_mem ch Y i U q' hq' q₀' hq₀')
  have := Words.comp_mem ch.pairs (Words.comp_mem ch.pairs f₁ f₂) f₃
  convert this using 1
  simp only [extend, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_associator, d.adjoint_adjoint,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.assoc, Iso.hom_inv_id_assoc]

end SymPlGH.Decision.Spaces.Words
