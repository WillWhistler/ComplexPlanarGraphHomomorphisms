module

public import SymPlGH.Structure.Rectangular.Bridge

/-!
# The bridge: constant diagonal

A complement to Lemma 19.2 (the bridge is a Gram matrix). For a matrix `B` on rows `X` and
columns `Y` and a real weight `v` on the rows, put `A_v = B^* diag(v) B`, that is
`A_v(c, c') = Σ_z v(z) conj(B(z, c)) B(z, c')`. If every entry of `B` has absolute value one,
then the diagonal entry of the bridge at every row `x` is `Σ_{c,c'} |A_v(c, c')|²`; in
particular the diagonal of the bridge is constant.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Structure.Rectangular
open scoped BigOperators ComplexConjugate

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The matrix `A_v = B^* diag(v) B` of a matrix `B` and a real weight `v` on its rows. -/
def bridgeGramMatrix (B : X → Y → ℂ) (v : X → ℝ) (c c' : Y) : ℂ :=
  ∑ z, (v z : ℂ) * conj (B z c) * B z c'

omit [Fintype Y] in
theorem bridgeGramMatrix_eq_conj_bridgeWeight (B : X → Y → ℂ) (v : X → ℝ) (c c' : Y) :
    bridgeGramMatrix B v c c' = conj (bridgeWeight B v c c') := by
  simp only [bridgeGramMatrix, bridgeWeight, map_sum, map_mul, Complex.conj_ofReal,
    Complex.conj_conj]

/-- **The diagonal of the bridge, for entries of absolute value one.** If every entry of `B`
has absolute value one, the diagonal entry of the bridge at every row `x` is
`Σ_{c,c'} |A_v(c, c')|²`. -/
theorem bridge_self_eq_sum_normSq_of_norm_eq_one (B : X → Y → ℂ) (v : X → ℝ)
    (unit : ∀ x y, ‖B x y‖ = 1) (x : X) :
    bridge B v x x = ∑ c, ∑ c', Complex.normSq (bridgeGramMatrix B v c c') := by
  have h := bridge_self_eq B v x
  have term (p : Y × Y) : Complex.normSq (bridgeVec B v x p) =
      Complex.normSq (bridgeGramMatrix B v p.1 p.2) := by
    have n1 : Complex.normSq (B x p.1) = 1 := by
      rw [Complex.normSq_eq_norm_sq, unit]; norm_num
    have n2 : Complex.normSq (B x p.2) = 1 := by
      rw [Complex.normSq_eq_norm_sq, unit]; norm_num
    rw [bridgeGramMatrix_eq_conj_bridgeWeight, Complex.normSq_conj, bridgeVec,
      Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, n1, n2, one_mul, one_mul]
  rw [Finset.sum_congr rfl fun p _ => by rw [term p], Fintype.sum_prod_type] at h
  exact_mod_cast h

/-- **The diagonal of the bridge is constant** when every entry of `B` has absolute value
one. -/
theorem bridge_self_eq_of_norm_eq_one (B : X → Y → ℂ) (v : X → ℝ)
    (unit : ∀ x y, ‖B x y‖ = 1) (x x' : X) :
    bridge B v x x = bridge B v x' x' := by
  rw [bridge_self_eq_sum_normSq_of_norm_eq_one B v unit,
    bridge_self_eq_sum_normSq_of_norm_eq_one B v unit]

end SymPlGH.Paper
