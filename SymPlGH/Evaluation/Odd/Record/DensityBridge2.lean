module

public import SymPlGH.Evaluation.Odd.Record.PhaseCollection

/-!
# The density vector of a spinor list and the graded density

See Section 15.

The density vector of Theorem 15.22 (`Overlap.densityVector`) and the graded density of the verification data
(`spinorDensity`, `gradedDensity`) carry the same sign: at the coordinate `(E_{s_1 s'_1}, …)` the
exponent `densityExponent` of the parity lists of `s` and `s'` is `spinorDensity.signExp`
(`densityExponent_eq_signExp`), and the row and column index lists are `wordIdxNats` of the row and
column tuples (`densityVector_left_eq`, `densityVector_right_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Odd.Overlap (WordSiteIdx densityVector densityExponent letterParities wordParity)

variable {p : ℕ} {spin : Fin p → ℕ} {parity : Fin p → ℕ → ZMod 2}

local notation "S" => pieceSites spin parity

/-- The left part of the density vector is the list of coordinates of the row index. -/
theorem densityVector_left_eq : ∀ {U : List (Fin p)} (y : WordSiteIdx S U),
    densityVector.left y = wordIdxNats (spinorDensity.rowOf (parity := parity) y)
  | [], _ => rfl
  | _ :: _, y => by
    simp only [densityVector.left, spinorDensity.rowOf, wordIdxNats]
    rw [densityVector_left_eq y.2]

/-- The right part of the density vector is the list of coordinates of the column index. -/
theorem densityVector_right_eq : ∀ {U : List (Fin p)} (y : WordSiteIdx S U),
    densityVector.right y = wordIdxNats (spinorDensity.colOf (parity := parity) y)
  | [], _ => rfl
  | _ :: _, y => by
    simp only [densityVector.right, spinorDensity.colOf, wordIdxNats]
    rw [densityVector_right_eq y.2]

/-- The sum of the letter parities. -/
theorem sum_letterParities (c : ZMod 2) : ∀ {U : List (Fin p)} (y : WordSiteIdx S U),
    (List.zipWith (fun r r' => c * (r + r')) (letterParities S U (densityVector.left y))
      (letterParities S U (densityVector.right y))).sum = c * wordParity S y
  | [], _ => by simp [letterParities, densityVector.left, densityVector.right, wordParity]
  | a :: U, y => by
    simp only [letterParities, densityVector.left, densityVector.right, List.zipWith_cons_cons,
      List.sum_cons, wordParity, Overlap.siteParity] at *
    have h := sum_letterParities c y.2
    simp only [letterParities] at h
    rw [h]
    ring

/-- **The two signs agree.** -/
theorem densityExponent_eq_signExp : ∀ {U : List (Fin p)} (y : WordSiteIdx S U),
    densityExponent (letterParities S U (densityVector.left y))
      (letterParities S U (densityVector.right y)) = spinorDensity.signExp y
  | [], _ => by simp [letterParities, densityVector.left, densityVector.right, densityExponent,
      spinorDensity.signExp]
  | a :: U, y => by
    have ih := densityExponent_eq_signExp (U := U) y.2
    simp only [letterParities, densityVector.left, densityVector.right, List.zipWith_cons_cons,
      densityExponent, spinorDensity.signExp] at *
    have h := sum_letterParities (parity a y.1.2.val) y.2
    simp only [letterParities] at h
    rw [h, ih]

end SymPlGH.Evaluation.Odd.Record
