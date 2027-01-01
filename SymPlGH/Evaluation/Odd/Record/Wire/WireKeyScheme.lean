module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireKeyPairing

@[expose] public section

attribute [local simp] Function.swap

/-!
# Schemes of the join from splits of the keys

See Section 15.

A key `K` of a node `A ++ B` whose action on chain composites (read in the split coordinates
`A.map base ++ B.map base`, `splitKey`) is `∑_n (A_n X₁) ⋆ (B_n X₂)` satisfies the clause of `SchemeSplits` for the
terms `(i₁ n, s, s', i₂ n s s')`, `n` running over the window and `s, s' < |R|`, as soon as the keys of the first half
at `i₁ n` are `A_n` and those of the second half at `i₂ n s s'` are `(E_{s s'} ⊗ 1) B_n` (`schemeClause_of_split`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinProg
open scoped BigOperators

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The coordinates of the word of `A ++ B` read in `A.map base ++ B.map base`. -/
def splitEquiv (A B : List (Fin V.pieces)) :
    R.Reg × WordIdx R.letterDim ((A ++ B).map V.base) ≃ R.Reg × WordIdx R.letterDim (A.map V.base ++ B.map V.base) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) (V.mapAppend A B)))

/-- **A key of `A ++ B` read in the split coordinates.** -/
def splitKey (A B : List (Fin V.pieces))
    (K : Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim (A.map V.base ++ B.map V.base))
      (R.Reg × WordIdx R.letterDim (A.map V.base ++ B.map V.base)) L.K :=
  K.submatrix (splitEquiv A B).symm (splitEquiv A B).symm

/-- The chain on a split word is the reindexed chain composite. -/
theorem chainOn_eq_submatrix (A B : List (Fin V.pieces))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) :
    chainOn A B X₁ X₂ = (R.chainComp X₁ X₂).submatrix (splitEquiv A B) id := rfl

end VerShared

namespace VerificationData
open VerShared (chainOn_eq_submatrix splitEquiv splitKey)

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- **The pairing of chain composites under a key is that under the key in split coordinates.** -/
theorem linePair_chainOn (A B : List (Fin V.pieces))
    (K : Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K)
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) (t t' : ℕ) :
    linePair R (chainOn A B X₁' X₂') K (chainOn A B X₁ X₂) t t' =
      linePair R (R.chainComp X₁' X₂') (splitKey A B K) (R.chainComp X₁ X₂) t t' := by
  have h : R.adj (chainOn A B X₁' X₂') * K * chainOn A B X₁ X₂ =
      R.adj (R.chainComp X₁' X₂') * splitKey A B K * R.chainComp X₁ X₂ := by
    ext p q
    simp only [chainOn_eq_submatrix, splitKey, Matrix.mul_apply, Matrix.submatrix_apply, RecordDatum.adj,
      Matrix.transpose_apply, Matrix.map_apply, id]
    rw [← (splitEquiv A B).symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← (splitEquiv A B).symm.sum_comp]
    simp
  simp only [linePair, h]

end VerShared

namespace VerificationData
open VerShared (linePair_chainOn splitKey)

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- The sum of a flat map is the sum of the sums. -/
theorem list_sum_flatMap {α M : Type} [AddCommMonoid M] (l : List α) (g : α → List M) :
    (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
