module

public import SymPlGH.Evaluation.Odd.Fine.DensityPassage

/-!
# The cable of `D D` through `C` as a successive passage (Lemma 15.16, Step 3)

The proof of Lemma 15.16 for (o) (cabling letter by letter, a word in `D` and `Dᵛ` of total opened
grade zero sends `x ⊗ p_t` to `p_t ⊗ x`), for the word `D D` of Section 44.

* `cableMat_eq_successive`: the cable of `D D` through `C` is the successive cable passage of the cable of `D` with
  itself. The pairs of total grade zero pass the density through it (`FineCodeData.pair_passes_of_plus_bank`,
  Fine/PairsPassPlus.lean).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Record (kron_one_mul_apply'')
open scoped Kronecker

/-- **The cable of `D D` through `C`** is the successive cable passage of `c` and `c`. -/
theorem cableMat_eq_successive {X' Y' : Type} [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']
    (g : Matrix (Y' × X') (X' × Y') ℂ) : cableMat g = successiveCablePassage g g := by
  ext ⟨y, u, s⟩ ⟨⟨u', s'⟩, y'⟩
  have rhs : successiveCablePassage g g (y, u, s) ((u', s'), y') = ∑ y1, g (y, u) (u', y1) * g (y1, s) (s', y') :=
    rfl
  have col : ∀ (x : X') (w : X' × Y'), (CodeFamily.Carrier.assocMat X' X' Y')ᴴ (x, w) ((u', s'), y') =
      if x = u' ∧ w = (s', y') then 1 else 0 := by
    intro x w
    rw [Matrix.conjTranspose_apply]
    by_cases hx : x = u'
    · by_cases hw : w = (s', y')
      · subst hx hw
        simp [CodeFamily.Carrier.assocMat]
      · have : ¬(s' = w.1 ∧ y' = w.2) := fun h => hw (Prod.ext h.1.symm h.2.symm)
        simp [CodeFamily.Carrier.assocMat, hw, this]
    · simp [CodeFamily.Carrier.assocMat, hx, Ne.symm hx]
  rw [rhs, cableMat, FineCodeData.assocMat_adj_mul_apply', kron_one_mul_apply'', Fintype.sum_prod_type]
  simp only [CodeFamily.Carrier.assocMat_mul_apply, CodeFamily.Carrier.one_kron_mul_apply', col]
  rw [Finset.sum_eq_single u']
  · refine Finset.sum_congr rfl fun y1 _ => ?_
    congr 1
    rw [Finset.sum_eq_single (s', y')]
    · simp
    · intro w _ hw
      simp [hw]
    · simp
  · intro x _ hx
    simp [hx]
  · simp

end SymPlGH.Evaluation.Odd.Fine
