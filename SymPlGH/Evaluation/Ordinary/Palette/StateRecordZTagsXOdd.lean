module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZTagsX
public import SymPlGH.Evaluation.Ordinary.Palette.StateXOddPoints

/-!
# The pins of the controlled projector of an odd strand commute with actions from any object

Lemma 17.27 (the components of the controlled projectors commute with the matrix units),
Lemma 17.16 and Theorem 17.23. An action `W ⊗ X → X` of an
object on an odd strand commutes with the component of the blocks (`compX`) when it commutes with the total grade
reader and with the left and right actions of the blocks (`compX_commW`). Moved into the range of the strand in the
reading of the record (`rangeConjXW`), it commutes with the moved endomorphisms it commutes with
(`rangeConjX_commW`). So it commutes with the pins of the controlled projector at the product points
(`recordZReadX_pinned_commW`). The proof is the one for states (`recordZReadX_pinned_comm`), with the action whiskered
by `W`. The same holds for right actions `X ⊗ W → X` (`compX_commWR`, `rangeConjXWR`, `rangeConjX_commWR`,
`recordZReadX_pinned_commWR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {Wd : Type} {words : Wd → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

section Components

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {D m : ℕ}
  (O : OpenedPoints d (R.w (Word.letter (none : PLetter L.period))) D)
  (z : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))) {W : Q}

/-- **An action from an object commuting with the total grade reader and the actions of the blocks commutes with the
component of the blocks.** -/
theorem compX_commW (hstarL : ∀ i, starState P words R (z i) = z i) (hstar : ∀ i, starStateR P words R (z i) = z i)
    (c a : ℂ) (o : Bool) (k : Fin D) (i j : Fin m)
    (A : W ⊗ R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))))
    (hE : (W ◁ R.pinned O (stateReadX P words o) k) ≫ A = A ≫ R.pinned O (stateReadX P words o) k)
    (hzL : (W ◁ leftActX P words R o (z i)) ≫ A = A ≫ leftActX P words R o (z i))
    (hzS : (W ◁ splitActX P words R o (z j)) ≫ A = A ≫ splitActX P words R o (z j)) :
    (W ◁ compX P words R z O c a o k i j) ≫ A = A ≫ compX P words R z O c a o k i j := by
  rw [compX_eq P words R z O hstarL hstar, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  congr 1
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hzS, reassoc_of% hzL, reassoc_of% hE]

/-- **A right action of an object commuting with the total grade reader and the actions of the blocks commutes with
the component of the blocks.** -/
theorem compX_commWR (hstarL : ∀ i, starState P words R (z i) = z i) (hstar : ∀ i, starStateR P words R (z i) = z i)
    (c a : ℂ) (o : Bool) (k : Fin D) (i j : Fin m)
    (A : R.w (.letter (some (CompiledLetter.odd o))) ⊗ W ⟶ R.w (.letter (some (CompiledLetter.odd o))))
    (hE : (R.pinned O (stateReadX P words o) k ▷ W) ≫ A = A ≫ R.pinned O (stateReadX P words o) k)
    (hzL : (leftActX P words R o (z i) ▷ W) ≫ A = A ≫ leftActX P words R o (z i))
    (hzS : (splitActX P words R o (z j) ▷ W) ≫ A = A ≫ splitActX P words R o (z j)) :
    (compX P words R z O c a o k i j ▷ W) ≫ A = A ≫ compX P words R z O c a o k i j := by
  rw [compX_eq P words R z O hstarL hstar, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  congr 1
  simp only [comp_whiskerRight, Category.assoc]
  rw [hzS, reassoc_of% hzL, reassoc_of% hE]

end Components

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  (Z : ZChart P words) (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words))
  {W : DaggerKaroubi d.toComplexDagger}

/-- **An action of an object on an odd strand moved into its range** in the reading of the record. -/
def rangeConjXW (o : Bool)
    (A : W ⊗ R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o)))) :
    W ⊗ (recordZReading Z R).w (.letter (some (CompiledLetter.odd o))) ⟶
      (recordZReading Z R).w (.letter (some (CompiledLetter.odd o))) :=
  (W ◁ rangeInclX Z R o) ≫ A ≫ rangeOutX Z R o

/-- **Moved into the range, an action commutes with the endomorphisms it commutes with.** -/
theorem rangeConjX_commW (o : Bool)
    (f : R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))))
    (A : W ⊗ R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))))
    (h : (W ◁ f) ≫ A = A ≫ f) :
    (W ◁ rangeConjX Z R o f) ≫ rangeConjXW Z R o A = rangeConjXW Z R o A ≫ rangeConjX Z R o f := by
  unfold rangeConjX rangeConjXW
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have e : (W ◁ rangeOutX Z R o) ≫ (W ◁ rangeInclX Z R o) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, rangeOutX_inclX, MonoidalCategory.whiskerLeft_id]
  rw [reassoc_of% e, reassoc_of% h, reassoc_of% (rangeOutX_inclX Z R o)]

/-- **A right action of an object on an odd strand moved into its range** in the reading of the record. -/
def rangeConjXWR (o : Bool)
    (A : R.w (.letter (some (CompiledLetter.odd o))) ⊗ W ⟶ R.w (.letter (some (CompiledLetter.odd o)))) :
    (recordZReading Z R).w (.letter (some (CompiledLetter.odd o))) ⊗ W ⟶
      (recordZReading Z R).w (.letter (some (CompiledLetter.odd o))) :=
  (rangeInclX Z R o ▷ W) ≫ A ≫ rangeOutX Z R o

/-- **Moved into the range, a right action commutes with the endomorphisms it commutes with.** -/
theorem rangeConjX_commWR (o : Bool)
    (f : R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))))
    (A : R.w (.letter (some (CompiledLetter.odd o))) ⊗ W ⟶ R.w (.letter (some (CompiledLetter.odd o))))
    (h : (f ▷ W) ≫ A = A ≫ f) :
    (rangeConjX Z R o f ▷ W) ≫ rangeConjXWR Z R o A = rangeConjXWR Z R o A ≫ rangeConjX Z R o f := by
  unfold rangeConjX rangeConjXWR
  simp only [comp_whiskerRight, Category.assoc]
  have e : (rangeOutX Z R o ▷ W) ≫ (rangeInclX Z R o ▷ W) = 𝟙 _ := by
    rw [← comp_whiskerRight, rangeOutX_inclX, id_whiskerRight]
  rw [reassoc_of% e, reassoc_of% h, reassoc_of% (rangeOutX_inclX Z R o)]

variable {D m : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D)
  (z : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))

include Z in
/-- **The pins of the controlled projector of an odd strand commute with every action from an object commuting with
the total grade readers and the two actions of the blocks**, moved into the range. -/
theorem recordZReadX_pinned_commW (o : Bool) (zr : ∀ i, z i ≫ R.G Z.proj = z i)
    (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
    (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G Z.proj)
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
    (hbstar : ∀ i, starStateR P words R (bs i) = bs i)
    (hbstarL : ∀ i, starState P words R (bs i) = bs i) (c a : ℂ)
    (A : W ⊗ R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))))
    (hE : ∀ k, (W ◁ R.pinned O (stateReadX P words o) k) ≫ A = A ≫ R.pinned O (stateReadX P words o) k)
    (hzL : ∀ i, (W ◁ leftActX P words R o (bs i)) ≫ A = A ≫ leftActX P words R o (bs i))
    (hzS : ∀ i, (W ◁ splitActX P words R o (bs i)) ≫ A = A ≫ splitActX P words R o (bs i))
    (w : Fin (D * (m * m))) :
    (W ◁ (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs) (recordZReadXH P words Z o (readXNorm c a σ))
        w) ≫ rangeConjXW Z R o A =
      rangeConjXW Z R o A ≫
        (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs)
          (recordZReadXH P words Z o (readXNorm c a σ)) w := by
  rw [recordZReadX_pinned_compX Z R o O z zr zo zs hpass hσ bs hbs c a]
  exact rangeConjX_commW Z R o _ A (compX_commW R O bs hbstarL hbstar c a o _ _ _ A (hE _) (hzL _) (hzS _))

include Z in
/-- **The pins of the controlled projector of an odd strand commute with every right action from an object commuting
with the total grade readers and the two actions of the blocks**, moved into the range. -/
theorem recordZReadX_pinned_commWR (o : Bool) (zr : ∀ i, z i ≫ R.G Z.proj = z i)
    (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
    (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G Z.proj)
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w αA)) (hbs : ∀ i, bs i = σ • z i)
    (hbstar : ∀ i, starStateR P words R (bs i) = bs i)
    (hbstarL : ∀ i, starState P words R (bs i) = bs i) (c a : ℂ)
    (A : R.w (.letter (some (CompiledLetter.odd o))) ⊗ W ⟶ R.w (.letter (some (CompiledLetter.odd o))))
    (hE : ∀ k, (R.pinned O (stateReadX P words o) k ▷ W) ≫ A = A ≫ R.pinned O (stateReadX P words o) k)
    (hzL : ∀ i, (leftActX P words R o (bs i) ▷ W) ≫ A = A ≫ leftActX P words R o (bs i))
    (hzS : ∀ i, (splitActX P words R o (bs i) ▷ W) ≫ A = A ≫ splitActX P words R o (bs i))
    (w : Fin (D * (m * m))) :
    ((recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs) (recordZReadXH P words Z o (readXNorm c a σ))
        w ▷ W) ≫ rangeConjXWR Z R o A =
      rangeConjXWR Z R o A ≫
        (recordZReading Z R).pinned (recordZPointsOf Z R O z zr zo zs)
          (recordZReadXH P words Z o (readXNorm c a σ)) w := by
  rw [recordZReadX_pinned_compX Z R o O z zr zo zs hpass hσ bs hbs c a]
  exact rangeConjX_commWR Z R o _ A (compX_commWR R O bs hbstarL hbstar c a o _ _ _ A (hE _) (hzL _) (hzS _))

end SymPlGH.Evaluation.Ordinary.Palette
