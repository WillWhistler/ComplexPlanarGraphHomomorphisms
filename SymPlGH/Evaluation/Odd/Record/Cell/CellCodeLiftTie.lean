module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOldCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetters
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedFlips
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The mutual passages of a vacuum lift and a code of the cell (Section 15)

Lemma 15.17 (the bundles have half-passages through `V` and `Vᵛ` and mutual symmetries, also with the old codes),
Lemma 15.16 (the braid identity), Lemma 15.17 (the embedding of `A` respects the passage of `X^c`).

For chain data on words in the letters `W`, `Wᵛ`, an object `A` with passages through the letters and an object `B`
realized in a word by an isometric inclusion `i`:

* `wordCross p i`: **the passage of `A` through `B`**, the passage of `A` through the word, compressed by `i`;
* `WordCrossTie`: the passages of `A` through `B` and of `B` through `A` are inverse to each other (the symmetry of
  Lemma 15.16 for two realized objects); `wordCross_tensor`, `wordCross_tensorLeft`: the passages through and of a
  tensor product, factor by factor (the second when the range projection passes the first factor);
  `wordCrossTie_tensor`: an object tied with two realized objects is tied with their tensor product.

At the cell of a support pair (`RNatCell`):

* `CodeLiftTie x Pw`: the tie of the vacuum lift `x` and the word of a code with its passages `Pw` through the
  letters, on the range of the projection of the code (`codeLiftTie_of_wordCrossTie`: from the tie on the word);
* `liftLift_tie`: the two vacuum lifts are tied (`RNatCell.symm`); `lift_rule_lift`: the passages of a lift pass the
  range projection of the realization of a lift;
* `codeLiftTie_centre`: **the vacuum lifts and the code of the centre are tied**: the word of the centre is the host,
  whose passages are the cable of those of the two lifts (`cellHost_wire_lifts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger

section WordCross

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **The passage of an object through a realized object** (Section 15): the passage of `A` through the word of the
realization of `B`, compressed by the inclusion `i` of `B` into the word. -/
def wordCross {A B : C} (p : ∀ b, Passage d A (D.letter b)) {w : List Bool} (i : B ⟶ D.wordObj w) :
    A ⊗ B ⟶ B ⊗ A :=
  (A ◁ i) ≫ (D.cablePassage p w).map ≫ (d.adjoint i ▷ A)

/-- **The mutual passages of two realized objects are inverse** (Section 15): `A` through `B` followed by
`B` through `A` is the identity, in both orders. -/
def WordCrossTie {A B : C} (p : ∀ b, Passage d A (D.letter b)) {wA : List Bool} (iA : A ⟶ D.wordObj wA)
    (q : ∀ b, Passage d B (D.letter b)) {wB : List Bool} (iB : B ⟶ D.wordObj wB) : Prop :=
  wordCross D p iB ≫ wordCross D q iA = 𝟙 _ ∧ wordCross D q iA ≫ wordCross D p iB = 𝟙 _

/-- The coherence of two passages through a tensor product, compressed by the two inclusions. -/
theorem cross_tensor_coherence {A B B' W W' : C} (c : A ⊗ W ⟶ W ⊗ A) (c' : A ⊗ W' ⟶ W' ⊗ A)
    (i : B ⟶ W) (j : B' ⟶ W') (a : W ⟶ B) (b : W' ⟶ B') :
    A ◁ (i ⊗ₘ j) ≫ ((α_ A W W').inv ≫ (c ▷ W') ≫ (α_ W A W').hom ≫ (W ◁ c') ≫ (α_ W W' A).inv) ≫
        ((a ⊗ₘ b) ▷ A) =
      (α_ A B B').inv ≫ (((A ◁ i) ≫ c ≫ (a ▷ A)) ▷ B') ≫ (α_ B A B').hom ≫ (B ◁ ((A ◁ j) ≫ c' ≫ (b ▷ A))) ≫
        (α_ B B' A).inv := by
  have r1 : (α_ A B B').inv ≫ (((A ◁ i) ≫ c ≫ (a ▷ A)) ▷ B') ≫ (α_ B A B').hom ≫
      (B ◁ ((A ◁ j) ≫ c' ≫ (b ▷ A))) ≫ (α_ B B' A).inv =
      A ◁ B ◁ j ≫ (α_ A B W').inv ≫ (((A ◁ i) ≫ c ≫ (a ▷ A)) ▷ W') ≫ (α_ B A W').hom ≫ (B ◁ c') ≫
        (B ◁ (b ▷ A)) ≫ (α_ B B' A).inv := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]
  have l1 : (α_ W W' A).inv ≫ ((a ⊗ₘ b) ▷ A) = a ▷ (W' ⊗ A) ≫ (α_ B W' A).inv ≫ (B ◁ b) ▷ A := by
    rw [MonoidalCategory.tensorHom_def, comp_whiskerRight, ← associator_inv_naturality_left_assoc]
  rw [r1, MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [l1, whisker_exchange_assoc]
  monoidal

/-- The coherence of a tensor product passing a realized object, compressed once or after each factor, when the
range projection passes the first factor. -/
theorem tensorLeft_cross_coherence {B B' X W : C} (c : B ⊗ W ⟶ W ⊗ B) (c' : B' ⊗ W ⟶ W ⊗ B')
    (i : X ⟶ W) (a : W ⟶ X) (hia : i ≫ a = 𝟙 X) (hP : (B ◁ (a ≫ i)) ≫ c = c ≫ ((a ≫ i) ▷ B)) :
    (B ⊗ B') ◁ i ≫ ((α_ B B' W).hom ≫ (B ◁ c') ≫ (α_ B W B').inv ≫ (c ▷ B') ≫ (α_ W B B').hom) ≫
        (a ▷ (B ⊗ B')) =
      (α_ B B' X).hom ≫ (B ◁ ((B' ◁ i) ≫ c' ≫ (a ▷ B'))) ≫ (α_ B X B').inv ≫
        (((B ◁ i) ≫ c ≫ (a ▷ B)) ▷ B') ≫ (α_ X B B').hom := by
  have hP' : (B ◁ a) ≫ (B ◁ i) ≫ c ≫ (a ▷ B) = c ≫ (a ▷ B) := by
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hP, Category.assoc,
      ← comp_whiskerRight, Category.assoc, hia, Category.comp_id]
  calc _ = (α_ B B' X).hom ≫ B ◁ B' ◁ i ≫ B ◁ c' ≫ (α_ B W B').inv ≫ (c ≫ a ▷ B) ▷ B' ≫ (α_ X B B').hom := by
        monoidal
    _ = (α_ B B' X).hom ≫ B ◁ B' ◁ i ≫ B ◁ c' ≫ (α_ B W B').inv ≫
          ((B ◁ a) ≫ (B ◁ i) ≫ c ≫ a ▷ B) ▷ B' ≫ (α_ X B B').hom := by rw [hP']
    _ = _ := by monoidal

/-- The cabled passage through `T T'`, read through the comparison with the product of the words. -/
theorem cablePassage_append_map {A : C} (p : ∀ b, Passage d A (D.letter b)) (w w' : List Bool) :
    (D.cablePassage p (w ++ w')).map =
      (A ◁ (D.appendIso w w').hom) ≫ ((D.cablePassage p w).cable (D.cablePassage p w')).map ≫
        ((D.appendIso w w').inv ▷ A) := by
  have h := D.relates_append p w w'
  unfold Passage.Relates at h
  rw [← Category.assoc, h, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
    Category.comp_id]

/-- **The passage through a tensor product of realized objects** is the passage through the first, then through the
second. -/
theorem wordCross_tensor {A B B' : C} (p : ∀ b, Passage d A (D.letter b)) {w w' : List Bool}
    (i : B ⟶ D.wordObj w) (i' : B' ⟶ D.wordObj w') :
    wordCross D p ((i ⊗ₘ i') ≫ (D.appendIso w w').inv) =
      (α_ A B B').inv ≫ (wordCross D p i ▷ B') ≫ (α_ B A B').hom ≫ (B ◁ wordCross D p i') ≫
        (α_ B B' A).inv := by
  unfold wordCross
  rw [cablePassage_append_map, adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom']
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    MonoidalCategory.whiskerLeft_inv_hom_assoc, MonoidalCategory.inv_hom_whiskerRight_assoc]
  have h := cross_tensor_coherence (D.cablePassage p w).map (D.cablePassage p w').map i i' (d.adjoint i)
    (d.adjoint i')
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] at h
  simp only [Passage.cable, Category.assoc]
  exact h

/-- **A tensor product passing a realized object** passes it factor by factor, the second first, when the range
projection of the realization passes the passages of the first factor. -/
theorem wordCross_tensorLeft {B B' X : C} (q : ∀ b, Passage d B (D.letter b)) (q' : ∀ b, Passage d B' (D.letter b))
    {w : List Bool} (i : X ⟶ D.wordObj w) (hi : i ≫ d.adjoint i = 𝟙 X)
    (hq : (B ◁ (d.adjoint i ≫ i)) ≫ (D.cablePassage q w).map = (D.cablePassage q w).map ≫ ((d.adjoint i ≫ i) ▷ B)) :
    wordCross D (fun b => (q b).tensorLeft (q' b)) i =
      (α_ B B' X).hom ≫ (B ◁ wordCross D q' i) ≫ (α_ B X B').inv ≫ (wordCross D q i ▷ B') ≫ (α_ X B B').hom := by
  unfold wordCross
  rw [Detectors.Alpha.cablePassage_tensorLeft_map]
  exact tensorLeft_cross_coherence _ _ i (d.adjoint i) hi hq

/-- **The tie with a tensor product** (Lemma 15.16, cabled): an object tied with two realized objects is tied with
their tensor product, realized by the tensor product of the inclusions, when the range projection of its realization
passes the passages of the first factor. -/
theorem wordCrossTie_tensor {A B B' : C} {p : ∀ b, Passage d A (D.letter b)} {wA : List Bool}
    {iA : A ⟶ D.wordObj wA} {q : ∀ b, Passage d B (D.letter b)} {q' : ∀ b, Passage d B' (D.letter b)}
    {w w' : List Bool} {i : B ⟶ D.wordObj w} {i' : B' ⟶ D.wordObj w'} (hA : iA ≫ d.adjoint iA = 𝟙 A)
    (hq : (B ◁ (d.adjoint iA ≫ iA)) ≫ (D.cablePassage q wA).map =
      (D.cablePassage q wA).map ≫ ((d.adjoint iA ≫ iA) ▷ B))
    (h : WordCrossTie D p iA q i) (h' : WordCrossTie D p iA q' i') :
    WordCrossTie D p iA (fun b => (q b).tensorLeft (q' b)) ((i ⊗ₘ i') ≫ (D.appendIso w w').inv) := by
  unfold WordCrossTie
  rw [wordCross_tensor, wordCross_tensorLeft D q q' iA hA hq]
  constructor
  · simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h'.1, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h.1, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  · simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, h.2, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, h'.2, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id]

end WordCross

namespace RNatCell

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha
  SymPlGH.TwoSorted SymPlGH.CopyPartition

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.ExtCY_2 Notation.AlphY Notation.LiftsY_2 Notation.EDagY Notation.URealY_2
  Notation.FixY_2 Notation.HutY_2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
