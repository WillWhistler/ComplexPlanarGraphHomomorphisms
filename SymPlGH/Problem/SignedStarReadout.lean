module

public import SymPlGH.Problem.SignedStarGraph
public import SymPlGH.Problem.Odd.OddCharacterTable

/-!
# The actual universal star

Two conjugate bundles and the two central occurrences use only the
original block. The right centre has two full periods of degree and
the left ports keep their individual charges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix

/-- The bundles for the signed exponents `(-1, 2, -1)`. -/
def universalStarCopies (period : ℕ) : Fin 3 → ℕ := ![period - 1, 2, period - 1]

/-- The copy counts of the universal star sum to twice the period. -/
theorem universalStarCopies_sum (period : ℕ) (positive : 0 < period) :
    (∑ i, universalStarCopies period i) = 2 * period := by
  simp [universalStarCopies, Fin.sum_univ_succ]
  omega

/-- The normalized star uses this original-palette gadget. The
normalizing factor appears in the value theorem. -/
def universalStarResidueGadget {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)
    (period : ℕ) (positive : 0 < period) (rightPeriod : R.rightOrder ∣ period) :
    ResidueBoundaryGadget R (fun _ : Fin 3 => false) :=
  signedStarResidueGadget R (universalStarCopies period) (by
    rw [universalStarCopies_sum period positive]
    exact Dvd.dvd.mul_left rightPeriod 2)

/-- The table of the actual bundled star is exactly the universal
star times its order under the fixed field embedding. -/
theorem embed_universalStarResidueGadget_tensor {q : ℕ} {P : Presentation q q}
    (R : ResiduePalette P) (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ)
    (read : ∀ i j, embed (P.block i j) = H i j)
    (period : ℕ) (positive : 0 < period) (rightPeriod : R.rightOrder ∣ period)
    (torsion : ∀ i j, H i j ^ period = 1) (a b c : Fin q) :
    embed ((universalStarResidueGadget R period positive rightPeriod).tensor
      (fun i => Sum.inl ((![a, b, c] : Fin 3 → Fin q) i))) = (q : ℂ) * universalStar H a b c := by
  have qLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.isLt.pos.ne'
  unfold universalStarResidueGadget
  rw [signedStarResidueGadget_tensor, map_sum, universalStar, mul_inv_cancel_left₀ qLive]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.prod_univ_succ, universalStarCopies, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  simp only [map_mul, map_pow, read]
  rw [SymPlGH.complex_pow_pred_eq_star _ period positive (torsion a j),
    SymPlGH.complex_pow_pred_eq_star _ period positive (torsion c j)]
  ring

end SymPlGH.TwoSorted
