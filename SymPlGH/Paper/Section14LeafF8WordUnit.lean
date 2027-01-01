module

public import SymPlGH.Paper.Section14LeafF8WordPassageEmb
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCoupon

/-!
# The blocks of a word into a basis vector sum to the identity

The passage of a word carries the unit of the reference beside a coordinate to the coordinate beside the unit (the
unit law). On a basis of points the unit is the sum of the basis, so the blocks of the word from all basis vectors into
one basis vector sum to the identity (`sum_wordBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8.Column

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → R.Reg → ℂ}

theorem embVec_mulVec {m p : Type} [Fintype p] (M : Matrix m p L.K) (v : p → L.K) :
    embVec (M *ᵥ v) = embMat M *ᵥ embVec v := by
  funext i
  simp [embVec, embMat, Matrix.mulVec, dotProduct]

/-- **The blocks of a word into a basis vector sum to the identity.** -/
theorem sum_wordBlocks (pb : PointBasis (embMat R.mul) (embVec R.unit) b)
    (Wl : H → ∀ a, ι → ι → Matrix (Fin (T.dim a)) (Fin (T.dim a)) ℂ)
    (hl : ∀ l a, BasisPassage b (embMat ((T.passage laws) l a).c) (Wl l a)) (w : List (Fin n)) (l : H) (q : ι) :
    ∑ s, wordBlocks T.σ Wl w l q s = 1 := by
  have hP := basisPassage_wordPassageAt (L := L) T.σ Wl (T.passage laws) hl w l
  ext y' y
  have hu := congrArg embVec (T.wordPassageAt_c_unit laws w l y)
  rw [embVec_mulVec] at hu
  have hleft : embVec (T.unitLeft w y) = ∑ s, ev (b s) y := by
    funext p
    simp only [embVec, LiftedLetters.unitLeft, ev, Finset.sum_apply]
    have hU := congrFun pb.unit p.1
    simp only [Finset.sum_apply] at hU
    by_cases hp : p.2 = y
    · simp only [hp, ite_true, mul_one]
      exact hU
    · simp [hp]
  rw [hleft, Matrix.mulVec_sum, Finset.sum_congr rfl fun s _ => hP s y] at hu
  -- read the coefficient on `b q` beside the coordinate `y'`
  have key := congrArg (fun F : WordIdx T.dim w × R.Reg → ℂ => coef b q (fun r => F (y', r))) hu
  try simp only at key
  have hl1 : coef b q (fun r => (∑ s, ∑ s', fun p : WordIdx T.dim w × R.Reg =>
      (wordBlocks T.σ Wl w l s' s *ᵥ Pi.single y 1) p.1 * b s' p.2) (y', r)) =
      ∑ s, (wordBlocks T.σ Wl w l q s *ᵥ Pi.single y 1) y' := by
    simp only [Finset.sum_apply]
    rw [show (fun r => ∑ s, ∑ s', (wordBlocks T.σ Wl w l s' s *ᵥ Pi.single y 1) y' * b s' r) =
      ∑ s, ∑ s', (wordBlocks T.σ Wl w l s' s *ᵥ Pi.single y 1) y' • b s' from by
        funext r; simp [Finset.sum_apply]]
    rw [coef_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [coef_sum, Finset.sum_eq_single q]
    · rw [coef_smul, coef_basis pb]; simp
    · intro s' _ hs'; rw [coef_smul, coef_basis pb]; simp [Ne.symm hs']
    · simp
  have hr1 : coef b q (fun r => embVec (T.unitRight w y) (y', r)) = if y' = y then 1 else 0 := by
    have : (fun r => embVec (T.unitRight w y) (y', r)) = (if y' = y then (1 : ℂ) else 0) • embVec R.unit := by
      funext r
      by_cases h : y' = y <;> simp [embVec, LiftedLetters.unitRight, h]
    rw [this, coef_smul, pb.unit, coef_sum]
    rw [Finset.sum_eq_single q (fun s' _ hs' => by rw [coef_basis pb]; simp [Ne.symm hs']) (by simp),
      coef_basis pb]
    simp
  rw [hl1, hr1] at key
  rw [Matrix.sum_apply, Matrix.one_apply]
  rw [← key]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mulVec_single_one]
  rfl

end SymPlGH.Paper.LeafF8.Column
