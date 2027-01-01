module

public import SymPlGH.Evaluation.Odd.Codes.BlockFamily
public import SymPlGH.Evaluation.Odd.Codes.BlockLift
public import SymPlGH.Evaluation.Symmetric.SeparabilityOpposite

/-!
# The symmetric neutral family from the square of the symmetry at the cut (Lemma 15.16 and Section 15)

Lemma 15.16 (`c_(Y,X) c_(X,Y) = 1` for any two of its objects, and every crossing
intertwines the passages through `W` and `Wᵛ`; the identity `c_(Y,X) c_(X,Y) = 1` holds on the `p`
part. Both sides intertwine
the passage through `W`, so passing from `p` through `pW` and cancelling its faithful tensoring (Section 15) gives
the equation on the whole object), Section 15 (the super fibre functor: a symmetry sends
`v_i ⊗ w_j` to `(-1)^(ij) w_j ⊗ v_i`).

A family of neutral objects with passages through the letters and crossings that intertwine them is a symmetric
neutral family as soon as the square of the symmetry holds at the points of a cut from which a letter reaches every
point (`SymmetricNeutralFamily.ofCut`): the double crossing and the identity both intertwine the passages through
that letter, and they agree at the cut (`BlockReading.eq_of_cut`). At a point the square of the symmetry is the
product of the read crossings (`read_comp_of_crossAt`), and it holds when the read crossings are super flips of
parities in unitary coordinates (`crossAt_comp_superFlip`, the reading the super fibre functor): in
particular for literal exchanges
(`crossAt_comp_literal`, the codes on even points) and for the super flip of a graded block in its chart
(`crossAt_comp_chartFlip`, the vacuum blocks). With the cut at every point (all positions at once, Lemma 15.16) a letter
reaches every point trivially (`cutReaches_univ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Symmetric SymPlGH.CopyPartition SymPlGH.Algebra.SuperStar
open scoped Kronecker

section SuperFlip

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

end SuperFlip

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {Λ : Type}

/-- **The square of the symmetry read at a point** is the product of the read crossings. -/
theorem read_comp_of_crossAt (B : BlockReading d) {X Y : C} (hX : B.neutral X) (hY : B.neutral Y)
    (c : X ⊗ Y ⟶ Y ⊗ X) (c' : Y ⊗ X ⟶ X ⊗ Y) (α : B.Pt) (h : B.crossAt c' α * B.crossAt c α = 1) :
    B.read (c ≫ c') α α = 1 := by
  rw [B.read_comp, BlockReading.read_cross_eq hY hX c' α, BlockReading.read_cross_eq hX hY c α]
  calc B.cmpL X Y α α * B.crossAt c' α * (B.cmpL Y X α α)ᴴ *
        (B.cmpL Y X α α * B.crossAt c α * (B.cmpL X Y α α)ᴴ)
      = B.cmpL X Y α α * B.crossAt c' α * ((B.cmpL Y X α α)ᴴ * B.cmpL Y X α α) * B.crossAt c α *
          (B.cmpL X Y α α)ᴴ := by simp only [Matrix.mul_assoc]
    _ = B.cmpL X Y α α * (B.crossAt c' α * B.crossAt c α) * (B.cmpL X Y α α)ᴴ := by
        rw [B.cmpL_iso hY X α α, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h, Matrix.mul_one, B.cmpL_coiso hX Y α α]

/-- **The symmetric neutral family from the square of the symmetry at the cut** (Lemma 15.16 and Section 15):
neutral objects, their passages through the letters, crossings that are actual and intertwine the passages through
every letter, and the square of the symmetry read at the points of a cut from which a letter reaches every
point. -/
def SymmetricNeutralFamily.ofCut (B : BlockReading d) (letter : Λ → C) (ι : Type) (obj : ι → C)
    (neutral : ∀ i, B.neutral (obj i)) (letterPassage : ∀ i b, Passage d (obj i) (letter b))
    (cross : ∀ i j, Passage d (obj i) (obj j)) (cross_actual : ∀ i j, (cross i j).map ∈ act.actual)
    (cross_passage : ∀ i j b, ((cross i j).map ▷ letter b) ≫
      ((letterPassage j b).tensorLeft (letterPassage i b)).map =
      ((letterPassage i b).tensorLeft (letterPassage j b)).map ≫ (letter b ◁ (cross i j).map))
    (wire : Λ) (E : Set B.Pt) (reaches : B.CutReaches (letter wire) E)
    (cut_symm : ∀ i j, ∀ α ∈ E, B.crossAt (cross j i).map α * B.crossAt (cross i j).map α = 1) :
    SymmetricNeutralFamily act letter where
  ι := ι
  obj := obj
  letterPassage := letterPassage
  cross := cross
  cross_actual := cross_actual
  cross_symm i j := by
    have hc : ∀ i j, Intertwines ((letterPassage i wire).tensorLeft (letterPassage j wire))
        ((letterPassage j wire).tensorLeft (letterPassage i wire)) (cross i j).map := fun i j =>
      cross_passage i j wire
    have hij := B.neutral_tensor (neutral i) (neutral j)
    refine B.eq_of_cut hij hij ((hc i j).comp (hc j i)) (Intertwines.id _) reaches fun α hα => ?_
    rw [read_comp_of_crossAt B (neutral i) (neutral j) _ _ α (cut_symm i j α hα), B.read_id]
  cross_passage := cross_passage

end SymPlGH.Evaluation.Odd.Codes
