module

public import SymPlGH.Hardness.Ordinary.Chart.FactorChart
public import SymPlGH.Hardness.Ordinary.Chart.HiddenLawOf
public import SymPlGH.Hardness.Ordinary.Chart.FactorAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# From the factor form to the hidden law

Theorem 34.5 and Lemma 35.5. The factor form
(W) of the saturated chart gives the middle matrices
`C_ij((p,x),(r,y)) = γ_ij(p,x) A_ij(p,r) B_ij(x,y) γ_ji(r,y)`, complex
Hadamard of order `s 2^e` with `C_ji = C_ijᵀ`, the hidden matrices
`U_{i,(p,x)}` with a row of ones, and the factored, graded diagonal blocks.
With Lemma 34.6 (`CommonActiveMatrix`) and the commuting triangle slices this is
the input of `hiddenLaw_of` (Lemma 35.5).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity SymPlGH.ProjectingSpider
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

namespace FactorForm

variable (F : FactorForm P L X)

/-- The middle matrix `C_ij = D_{γ_ij} (A_ij ⊗ B_ij) D_{γ_ji}`. -/
def middle (i j : Fin F.h) : Matrix (Fin F.s × Cube F.e) (Fin F.s × Cube F.e) ℂ :=
  fun X Y => F.γ i j X * F.A i j X.1 Y.1 * F.B i j X.2 Y.2 * F.γ j i Y

/-- A product of two unimodular complex numbers is unimodular. -/
alias unit_mul' := SymPlGH.Hardness.Ordinary.Chart.FactorAlgebra.unit_mul

/-- Every middle matrix entry has unit modulus. -/
theorem middle_unit (i j X Y) : star (F.middle i j X Y) * F.middle i j X Y = 1 :=
  unit_mul' (unit_mul' (unit_mul' (F.γ_unit _ _ _) (F.A_unit _ _ _ _)) (F.B_unit _ _ _ _))
    (F.γ_unit _ _ _)

/-- The middle matrix from `j` to `i` is the transpose of that from `i` to `j`. -/
theorem middle_transpose (i j) : F.middle j i = (F.middle i j)ᵀ := by
  ext X Y
  simp only [middle, Matrix.transpose_apply, F.A_transpose i j, F.B_transpose i j]
  ring

/-- If `M Mᴴ = c I`, the rows of `M` are orthogonal with squared norm `c`. -/
theorem rows_of_hadamard {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} {c : ℂ}
    (h : M * Mᴴ = c • 1) (a b : n) :
    ∑ k, M a k * star (M b k) = if a = b then c else 0 := by
  have := congrFun (congrFun h a) b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at this
  rw [this]; split_ifs <;> simp

/-- Each middle matrix satisfies `M Mᴴ = s 2 ^ e I`. -/
theorem middle_hadamard (i j) :
    F.middle i j * (F.middle i j)ᴴ = ((F.s * 2 ^ F.e : ℕ) : ℂ) • 1 := by
  ext X X'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have hterm : ∀ Y : Fin F.s × Cube F.e, F.middle i j X Y * star (F.middle i j X' Y) =
      F.γ i j X * star (F.γ i j X') *
        ((F.A i j X.1 Y.1 * star (F.A i j X'.1 Y.1)) * (F.B i j X.2 Y.2 * star (F.B i j X'.2 Y.2))) := by
    intro Y
    simp only [middle, star_mul]
    have := F.γ_unit j i Y
    linear_combination (F.γ i j X * star (F.γ i j X') *
        ((F.A i j X.1 Y.1 * star (F.A i j X'.1 Y.1)) * (F.B i j X.2 Y.2 * star (F.B i j X'.2 Y.2)))) *
      this
  rw [Finset.sum_congr rfl fun Y _ => hterm Y, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [rows_of_hadamard (F.A_hadamard i j), rows_of_hadamard (F.B_hadamard i j)]
  by_cases hX : X = X'
  · subst hX
    simp only [↓reduceIte]
    rw [mul_comm (F.γ i j X), F.γ_unit]
    push_cast; ring
  · simp only [hX, ↓reduceIte, mul_zero]
    by_cases hp : X.1 = X'.1
    · have hx : X.2 ≠ X'.2 := fun hx => hX (Prod.ext hp hx)
      simp [hx]
    · simp [hp]

end FactorForm

/-- The slopes of the block form given by Lemma 34.6. -/
def commonSlopes (F : FactorForm P L X) (hcom : CommonActiveMatrix X F.label) :
    Fin F.h → Fin F.e → ℝ :=
  Classical.choose (F.pumpForm_of_commonActive hcom)

/-- The common slopes are positive, below one and algebraic, and the common active matrix is
    `scale` times the product over cube coordinates of the slopes at the differing coordinates on
    each support component, and zero across components. -/
theorem commonSlopes_spec (F : FactorForm P L X) (hcom : CommonActiveMatrix X F.label) :
    (∀ i c, 0 < commonSlopes F hcom i c) ∧ (∀ i c, commonSlopes F hcom i c < 1) ∧
      (∀ i c, IsAlgebraic ℚ (commonSlopes F hcom i c)) ∧ ∀ u v, X u v = F.scale *
        (if (F.label u).1 = (F.label v).1 ∧ (F.label u).2.1 = (F.label v).2.1 then
          ∏ c, (if (F.label u).2.2.1 c = (F.label v).2.2.1 c then 1
            else commonSlopes F hcom (F.label u).1 c)
        else 0) :=
  Classical.choose_spec (F.pumpForm_of_commonActive hcom)

/-- **(for Theorem 35.1) from the factor form**: with Lemma 34.6 and the commuting
triangle slices, the hidden law whose middle matrices are those of the
factor form. -/
def hiddenLawOfFactorForm (hdiag : ∀ a, L.core a a = 1)
    (comm : ∀ c d, Commute ((triangleDataOfLift L hdiag).U c) ((triangleDataOfLift L hdiag).U d))
    (F : FactorForm P L X) (hcom : CommonActiveMatrix X F.label) : HiddenLaw P L X :=
  hiddenLawOf hdiag comm F.h F.s F.e F.two_le_h F.one_le_e F.s_pos F.order_eq F.label
    (commonSlopes F hcom) (commonSlopes_spec F hcom).1 (commonSlopes_spec F hcom).2.1
    F.scale F.scale_pos (commonSlopes_spec F hcom).2.2.2 F.middle F.middle_unit F.middle_hadamard
    F.middle_transpose F.U ⟨0, by have := F.two_le_h; omega⟩ F.U_unit F.U_row F.U_hadamard
    (fun v w => by rw [F.factor v w]; simp only [FactorForm.middle])
    (fun i => F.γ i i) (fun i => F.γ i i) (fun i => F.A i i) (fun i => F.B i i)
    (fun i X => F.γ_unit i i X) (fun i X => F.γ_unit i i X) (fun i p r => F.A_unit i i p r)
    (fun i x y => F.B_unit i i x y) (fun i => F.B_graded i i)
    (fun i X Y => by simp only [FactorForm.middle]; ring)

variable (hdiag : ∀ a, L.core a a = 1)
    (comm : ∀ c d, Commute ((triangleDataOfLift L hdiag).U c) ((triangleDataOfLift L hdiag).U d))
    (F : FactorForm P L X) (hcom : CommonActiveMatrix X F.label)

end SymPlGH.Hardness.Ordinary.Chart
