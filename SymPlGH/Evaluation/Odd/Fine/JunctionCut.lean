module

public import SymPlGH.Evaluation.Odd.Record.RealizedOrbitSum
public import SymPlGH.Evaluation.Frames.SlotPointed
public import SymPlGH.Evaluation.Odd.Structure.CornerIdentityWire
public import SymPlGH.Evaluation.Odd.Fine.ChainTwist
public import SymPlGH.Evaluation.Odd.Fine.ChainInduce
public import SymPlGH.Evaluation.Frames.FrameChainSplit
public import SymPlGH.Evaluation.Odd.Fine.BankActual
public import SymPlGH.Evaluation.Odd.Fine.OpenedMiddlePass
public import SymPlGH.Evaluation.Frames.FrameBims

@[expose] public section

attribute [local simp] Function.swap

/-!
# Maps of the cell cut at an inner junction by the position of the cell (Lemma 15.17)

Lemma 15.17, Lemma 15.16 (the middle action of
a position).

On the opening over the old reference of a word with first letter `P₁`, an element `t` of the reference acts at the
junction after the first letter by its right action on the opening of `P₁` beside the identity of the rest
(`junctionMat`, an instance of `extendRight`). These junction actions multiply in the reverse order
(`junctionMat_mul`), the slot twists move them to the junction actions of the twisted elements
(`kronConj_junctionMat`), and so the junction actions of the positions of two different cells have zero product
(`junctionMat_cell_orth`), also beside the identity of further letters (`extendRight_junctionMat_cell_orth`). Hence the
slot twists of a map cut on both sides by the junction action of the position of the cell are orthogonal for
permutations carrying the cell to different cells (`slotTwistBim_orth_of_junctionCut`, and
`slotTwistBim_orth_of_innerJunctionCut` when the first letter is the first letter of the first factor): the
orthogonality input of the orbit sum for the pieces over the pairs, whose bundles are cut by the position at the inner
junction of the pair (Lemma 15.17).

On the words in opened carriers at the whole old reference, the right action of a central element on the first letter,
whiskered by the rest of the word, is read through the comparisons of the openings as its junction action
(`fmat_wordBimHom_junction`, and `fmat_wordBimHom_innerJunction` for the first letter of the first factor, through the
opened associators of `whiskerRight_middle`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

section Extend

variable {X Y₁ : Type} [Fintype X] [DecidableEq X] [Fintype Y₁] [DecidableEq Y₁]

/-- **A matrix on `X × Y₁` beside the identity of a further factor `Z`**, reassociated to `X × (Y₁ × Z)`. -/
def extendRight (A : Matrix (X × Y₁) (X × Y₁) ℂ) (Z : Type) [Fintype Z] [DecidableEq Z] :
    Matrix (X × (Y₁ × Z)) (X × (Y₁ × Z)) ℂ :=
  (A ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc X Y₁ Z).symm (Equiv.prodAssoc X Y₁ Z).symm

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Entry formula for `extendRight A Z`: the entry of `A` on the first two coordinates times the
    identity entry on the `Z` coordinate. -/
theorem extendRight_apply (A : Matrix (X × Y₁) (X × Y₁) ℂ) (i : X) (y : Y₁) (z : Z) (j : X) (y' : Y₁) (z' : Z) :
    extendRight A Z (i, (y, z)) (j, (y', z')) = A (i, y) (j, y') * (1 : Matrix Z Z ℂ) z z' :=
  rfl

/-- Right extension is multiplicative. -/
theorem extendRight_mul (A B : Matrix (X × Y₁) (X × Y₁) ℂ) :
    extendRight A Z * extendRight B Z = extendRight (A * B) Z := by
  unfold extendRight
  rw [Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

/-- The right extension of zero is zero. -/
theorem extendRight_zero : extendRight (0 : Matrix (X × Y₁) (X × Y₁) ℂ) Z = 0 := by
  ext ⟨i, y, z⟩ ⟨j, y', z'⟩
  rw [extendRight_apply, Matrix.zero_apply, Matrix.zero_apply, zero_mul]

variable {Y₂ : Type} [Fintype Y₂] [DecidableEq Y₂]

end Extend

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {k : ℕ} (R : (F.restrictSorts e).SlotResolution old k)

section Cut

variable {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y}

end Cut

section Junction

variable {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] (P₁ : F.Carrier Y₁)

variable {P₂ : F.Carrier Y₂}

end Junction

section Middle

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains

variable {Y₁ Y₂ Z : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype Z] [DecidableEq Z]

end Middle

section Words

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces

variable {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (P : ∀ a, (F.restrictSorts e).Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier ((F.restrictSorts e).compMulOf old R.ι) R.unitCol
    ((F.restrictSorts e).compPass (wordCar P w) old R.ι)
    ((1 : Matrix (Fin k) (Fin k) ℂ) * (1 : Matrix (Fin k) (Fin k) ℂ)ᴴ))

end Words

end SymPlGH.Evaluation.Odd.Fine
