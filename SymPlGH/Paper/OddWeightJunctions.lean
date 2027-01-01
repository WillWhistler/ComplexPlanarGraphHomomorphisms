module

public import SymPlGH.Evaluation.Odd.Detectors.ProbeFamily
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.ChainPass

/-!
# The places at the junctions of a string of legs (Section 15, Step 10, (10g))

The last clause of step (10g) of the proof of Section 15: the passage of the lift of a single wire through a string
of legs commutes with the action of every place at every junction of the string.

An endomorphism `z` of the unit acts on an object `Y` from the left (`leftAct z Y`); in the word
`T = b₀ b₁ … b_{n-1}` of legs it acts at the junction after the letter `bᵢ` (`junctionAct z T i`), on the part of the
word after that letter. The passage of an object through a word is cabled from its passages through the letters
(`ChainData.cablePassage`).

* `cable_junctionAct`: if `z` acts alike on the two sides of the object `A` that passes, the cabled passage of `A`
  through every word commutes with the action of `z` at every junction of the word;
* `probe_junctionAct`: for a lawful family of lifts of single wires, the passage of each lift through every word of
  legs commutes with the action of every place `zL i ≫ zR k` at every junction (step (10g)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddWeight

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The action of an endomorphism of the unit on an object, from the left. -/
def leftAct (z : 𝟙_ C ⟶ 𝟙_ C) (Y : C) : Y ⟶ Y := (λ_ Y).inv ≫ (z ▷ Y) ≫ (λ_ Y).hom

/-- The action of an endomorphism of the unit on an object, from the right. -/
def rightAct (z : 𝟙_ C ⟶ 𝟙_ C) (Y : C) : Y ⟶ Y := (ρ_ Y).inv ≫ (Y ◁ z) ≫ (ρ_ Y).hom

/-- The left action of an endomorphism of the unit is natural. -/
theorem leftAct_natural (z : 𝟙_ C ⟶ 𝟙_ C) {Y Y' : C} (f : Y ⟶ Y') :
    leftAct z Y ≫ f = f ≫ leftAct z Y' := by
  unfold leftAct
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- The left action on a product is the left action on its first factor. -/
theorem leftAct_tensor (z : 𝟙_ C ⟶ 𝟙_ C) (A Y : C) : leftAct z (A ⊗ Y) = leftAct z A ▷ Y := by
  unfold leftAct
  monoidal

/-- The left action on the second factor of a product is the right action on the first. -/
theorem whiskerLeft_leftAct (z : 𝟙_ C ⟶ 𝟙_ C) (A Y : C) : A ◁ leftAct z Y = rightAct z A ▷ Y := by
  unfold leftAct rightAct
  monoidal

end Generic

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  (D : ChainData d act)

/-- **The action of an endomorphism `z` of the unit at the junction after the letter `i` of a word of legs**: it acts
from the left on the part of the word after that letter. -/
def junctionAct (z : 𝟙_ C ⟶ 𝟙_ C) : ∀ (T : List Bool) (_ : ℕ), D.wordObj T ⟶ D.wordObj T
  | [], _ => 𝟙 _
  | b :: T, 0 => D.letter b ◁ leftAct z (D.wordObj T)
  | b :: T, i + 1 => D.letter b ◁ junctionAct z T i

/-- A cabled passage commutes with a map acting on its second carrier, when the passage through that carrier does. -/
theorem cable_whiskerLeft {A Z₁ Z₂ : C} (p : Passage d A Z₁) (q : Passage d A Z₂) (g : Z₂ ⟶ Z₂)
    (h : (A ◁ g) ≫ q.map = q.map ≫ (g ▷ A)) :
    (A ◁ (Z₁ ◁ g)) ≫ (p.cable q).map = (p.cable q).map ≫ ((Z₁ ◁ g) ▷ A) := by
  simp only [Passage.cable, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle]

/-- **A cabled passage commutes with the junctions**: if `z` acts alike on the two sides of `A`, the passage of `A`
through every word, cabled from passages through the letters, commutes with the action of `z` at every junction. -/
theorem cable_junctionAct {A : C} (p : ∀ b, Passage d A (D.letter b)) (z : 𝟙_ C ⟶ 𝟙_ C)
    (hA : UnitCommutes z A) :
    ∀ (T : List Bool) (i : ℕ), (A ◁ junctionAct D z T i) ≫ (D.cablePassage p T).map =
      (D.cablePassage p T).map ≫ (junctionAct D z T i ▷ A)
  | [], _ => by simp [junctionAct]
  | b :: T, 0 => by
    have hA' : rightAct z A = leftAct z A := by
      unfold UnitCommutes at hA
      exact hA.symm
    have key : (A ◁ leftAct z (D.wordObj T)) ≫ (D.cablePassage p T).map =
        (D.cablePassage p T).map ≫ (leftAct z (D.wordObj T) ▷ A) := by
      rw [whiskerLeft_leftAct, hA', ← leftAct_tensor, leftAct_natural, leftAct_tensor]
    exact cable_whiskerLeft (p b) (D.cablePassage p T) _ key
  | b :: T, i + 1 => cable_whiskerLeft (p b) (D.cablePassage p T) _ (cable_junctionAct p z hA T i)

variable {D} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]

/-- **Step (10g), the junctions**: the passage of the lift of every single wire of a lawful family through every word
of legs commutes with the action of every place `zL i ≫ zR k` at every junction of the word. -/
theorem probe_junctionAct (a : Pk) (i : Fin D.hL) (k : Fin D.hR) (T : List Bool) (j : ℕ) :
    ((S a).probe.obj ◁ junctionAct D (D.zL i ≫ D.zR k) T j) ≫ (D.probeWordPassage (S a) T).map =
      (D.probeWordPassage (S a) T).map ≫ (junctionAct D (D.zL i ≫ D.zR k) T j ▷ (S a).probe.obj) :=
  cable_junctionAct D _ _ (Alpha.unitCommutes_comp ((ChainData.FamilyLaws.positions a).1 i)
    ((ChainData.FamilyLaws.positions a).2 k)) T j

end Words

end SymPlGH.Paper.OddWeight
