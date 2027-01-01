module

public import SymPlGH.Decision.Spaces.Words.Append

/-!
# Appending a remainder letter

See Lemma 43.2 and the step of its proof that appends a letter. For a remainder
letter `R_l` the transitions are `T_{iU,l} = (e_{il} 1_U)(1_i c_{U,l})`. This
file proves that appending `R_l` keeps a listed map `b 1_V` in `H` when the
test for `b` passes (`appendGood_b`): the passage of the suffix `V`
cancels, leaving the test for `b` tensored by `1_V`.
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

/-- Two maps on disjoint factors, one of them followed by a second map on its factor. -/
theorem exch3 {X Y Z W X' : C} (f : X ⟶ X') (g : Y ⟶ Z) (f' : X' ⟶ W) :
    Y ◁ f ≫ g ▷ X' ≫ Z ◁ f' = g ▷ X ≫ Z ◁ (f ≫ f') := by
  rw [← Category.assoc, whisker_exchange, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]

variable (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D)

/-- The transition block `T^x_{iU,l}` for a block `x` of `e_{il}`. -/
def trans {i : Option κ} {l : κ} (U : Word Λ) (x : Block R D (rem R i ⊗ gl R D (.inr l))) :
    normal R D i U ⊗ gl R D (.inr l) ⟶ normal R D x.1 (.tensor x.2.1 U) :=
  (α_ _ _ _).hom ≫ rem R i ◁ P.passLetter U (.inr l) ≫ (α_ _ _ _).inv ≫ x.2.2 ▷ real D U ≫
    (α_ _ _ _).hom

/-- Every encoding of a remainder letter is a block of the decompositions. -/
theorem mem_enc_rem {i : Option κ} {l : κ} {U : Word Λ}
    {p : Block R D (normal R D i U ⊗ real (gl R D) (.letter (.inr l)))}
    (hp : p ∈ enc P E (.letter (.inr l)) i U) :
    ∃ x ∈ E.blocks i l, p = ⟨x.1, .tensor x.2.1 U, trans P U x⟩ := by
  simp only [enc, List.mem_map] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  exact ⟨x, hx, rfl⟩

/-- The listed map `b` as a map of normal words `R_i B → R_j 1`. -/
def bHat {i j : Option κ} {B : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j) :
    normal R D i B ⟶ normal R D j .empty :=
  b ≫ (ρ_ _).inv

/-- The test for a listed map at a remainder letter: the block of
`T_{j1,l} (b 1_l) T_{iB,l}^*` at blocks `x, y` of `e_{il}, e_{jl}`. -/
def bTest {i j : Option κ} {l : κ} {B : Word Λ} (b : rem R i ⊗ real D B ⟶ rem R j)
    (x : Block R D (rem R i ⊗ gl R D (.inr l))) (y : Block R D (rem R j ⊗ gl R D (.inr l))) :
    normal R D x.1 (.tensor x.2.1 B) ⟶ normal R D y.1 (.tensor y.2.1 .empty) :=
  d.adjoint (trans P B x) ≫ bHat b ▷ gl R D (.inr l) ≫ trans P .empty y

/-- **The remainder test for `b 1_V`** (Lemma 43.2: the passage of `V` cancels,
leaving the test for `b` tensored by `1_V`). -/
theorem bTest_extend (hP : P.Unitary d) {i j : Option κ} {l : κ} {B V : Word Λ}
    (b : rem R i ⊗ real D B ⟶ rem R j) (x : Block R D (rem R i ⊗ gl R D (.inr l)))
    (y : Block R D (rem R j ⊗ gl R D (.inr l))) :
    d.adjoint (trans P (.tensor B V) x) ≫ ((α_ _ _ _).inv ≫ b ▷ real D V) ▷ gl R D (.inr l) ≫
        trans P V y =
      extend (V' := V) (bTest (d := d) P b x y) (α_ _ _ _).inv ≫
        rem R y.1 ◁ ((ρ_ (real D y.2.1)).hom ▷ real D V) := by
  have hV := (LetterPassages.passLetter_unitary hP V (.inr l)).2
  set cV := P.passLetter V (.inr l)
  set cB := P.passLetter B (.inr l)
  have hc : P.passLetter (.tensor B V) (.inr l) =
      (α_ _ _ _).hom ≫ real D B ◁ cV ≫ (α_ _ _ _).inv ≫ cB ▷ real D V ≫ (α_ _ _ _).hom := rfl
  have e1 : d.adjoint (trans P (.tensor B V) x) ≫ ((α_ _ _ _).inv ≫ b ▷ real D V) ▷ gl R D (.inr l) ≫
        trans P V y =
      𝟙 (normal R D x.1 (.tensor x.2.1 (.tensor B V))) ⊗≫ (d.adjoint x.2.2 ▷ (real D B ⊗ real D V)) ⊗≫
        (rem R i ◁ (d.adjoint cB ▷ real D V)) ⊗≫
          ((rem R i ⊗ real D B) ◁ d.adjoint cV ≫ b ▷ (real D V ⊗ gl R D (.inr l)) ≫
            rem R j ◁ cV) ⊗≫ (y.2.2 ▷ real D V) ⊗≫ 𝟙 (normal R D y.1 (.tensor y.2.1 V)) := by
    simp only [trans, hc, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
      d.adjoint_associator, adjoint_associator_inv', MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal
  rw [e1, exch3, hV, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  simp only [extend, bTest, trans, bHat, LetterPassages.passLetter, LetterPassages.cable,
    d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv', MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  monoidal


variable (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D)

/-- The tests of Lemma 43.2 for the listed maps at every remainder letter. -/
def RemainderTests : Prop :=
  ∀ {i j : Option κ} (b : bs.idx i j) (l : κ), ∀ x ∈ E.blocks i l, ∀ y ∈ E.blocks j l,
    bTest (d := d) P (bs.map b) x y ∈ H 𝒮 bs x.1 (.tensor x.2.1 (bs.word b)) y.1 (.tensor y.2.1 .empty)

variable {P E 𝒮 bs}

/-- **Appending a remainder letter to `b 1_V`.** -/
theorem appendGood_b (hP : P.Unitary d) (tests : RemainderTests P E 𝒮 bs) {i j : Option κ}
    (b : bs.idx i j) (l : κ) (V : Word Λ) :
    AppendGood 𝒮 bs P E (.letter (.inr l)) (i := i) (j := j) (U := .tensor (bs.word b) V) (V := V)
      ((α_ (rem R i) (real D (bs.word b)) (real D V)).inv ≫ bs.map b ▷ real D V) := by
  intro p hp q hq
  obtain ⟨x, hx, rfl⟩ := mem_enc_rem P E hp
  obtain ⟨y, hy, rfl⟩ := mem_enc_rem P E hq
  simp only
  rw [bTest_extend P hP]
  exact whiskerLeft_comp_mem (𝒮.whiskerRight_mem (𝒮.rightUnitor_mem _) _)
    (extend_mem (tests b l x hx y hy) (𝒮.assoc_inv_mem _ _ _))

end SymPlGH.Decision.Spaces.Words
