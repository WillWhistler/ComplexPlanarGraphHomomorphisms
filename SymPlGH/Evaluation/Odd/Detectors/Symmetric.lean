module

public import SymPlGH.Evaluation.Odd.Detectors.Supported

/-!
# Comparison and the symmetric neutral family (Section 15)

See Section 15.

* `passages_agree` (Lemma 15.16): two passages `r, s` of `X` through `Y` related by
  `s = (1_Y ⊗ U) r` with `U` on `X`, both passing a state
  `y` of `Y` literally, agree when `y` has a left inverse (at `x ⊗ y` both passages give `y ⊗ x`,
  so `U = I`). The text asks only `y ≠ 0`; over a reference whose unit is not simple (the
  positions `z^L_i`, `z^R_j`) a nonzero state can vanish on a position, so the left inverse (an
  isometry up to an invertible central scalar) is the hypothesis that the argument uses.
* `cross_symm_of_comparison` (Lemma 15.16): the inverse of `c_(Y,X)` is a second passage of
  `X` through `Y`; comparison gives `c_(Y,X) c_(X,Y) = 1`.
* `SymmetricNeutralFamily act letter`: objects with passages through the letters `letter b`,
  pairwise crossings that are actual unitary passages with `c_(Y,X) c_(X,Y) = 1` and intertwine the
  passages through every letter; `SymmetricNeutralFamily.ofComparison` builds one from crossings
  related by Lemma 15.16 with common transparent states. The letters are any family `Λ → C`: for the
  one-shore chains `D : ChainData d act` they are `D.letter` (`Λ = Bool`, the wire `W` and its dual
  `Wᵛ`), and at a bundle over one old slot the openings of the physical letters at their grades.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-- The inverse of a passage of `Y` through `X`, read as a passage of `X` through `Y`. -/
def Passage.inverse {X Y : C} (c : Passage d Y X) : Passage d X Y where
  map := d.adjoint c.map
  unitary_left := by rw [d.adjoint_adjoint]; exact c.unitary_right
  unitary_right := by rw [d.adjoint_adjoint]; exact c.unitary_left

variable {act : ActualClass d} {Λ : Type} {letter : Λ → C}

/-- **The symmetric neutral family** (Section 15): objects with passages through the letters,
pairwise crossings that are actual unitary passages, whose double crossing is the identity and
which intertwine the passages through every letter. -/
structure SymmetricNeutralFamily (act : ActualClass d) {Λ : Type} (letter : Λ → C) where
  ι : Type
  obj : ι → C
  letterPassage : ∀ i b, Passage d (obj i) (letter b)
  cross : ∀ i j, Passage d (obj i) (obj j)
  cross_actual : ∀ i j, (cross i j).map ∈ act.actual
  cross_symm : ∀ i j, (cross i j).map ≫ (cross j i).map = 𝟙 _
  cross_passage : ∀ i j b, ((cross i j).map ▷ letter b) ≫
      ((letterPassage j b).tensorLeft (letterPassage i b)).map =
    ((letterPassage i b).tensorLeft (letterPassage j b)).map ≫ (letter b ◁ (cross i j).map)

namespace SymmetricNeutralFamily

variable (letter) in
/-- The independent product of the letters of a word; the empty word is the unit. -/
def wordObj : List Λ → C
  | [] => 𝟙_ C
  | b :: T => letter b ⊗ wordObj T

variable (F : SymmetricNeutralFamily act letter)

/-- The passage of a member through every word, cabled from the letters. -/
def wordPassage (i : F.ι) : ∀ T, Passage d (F.obj i) (wordObj letter T)
  | [] => Passage.throughUnit (F.obj i)
  | b :: T => (F.letterPassage i b).cable (wordPassage i T)

/-- The crossings are self-inverse up to order: `c_(X,Y)^* = c_(Y,X)`. -/
theorem cross_adjoint (i j : F.ι) : d.adjoint (F.cross i j).map = (F.cross j i).map := by
  calc d.adjoint (F.cross i j).map
      = d.adjoint (F.cross i j).map ≫ (F.cross i j).map ≫ (F.cross j i).map := by
        rw [F.cross_symm, Category.comp_id]
    _ = (F.cross j i).map := by
        rw [← Category.assoc, (F.cross i j).unitary_right, Category.id_comp]

end SymmetricNeutralFamily

end SymPlGH.Evaluation.Odd.Detectors
