module

public import SymPlGH.Evaluation.Odd.Matching.Matching14b
public import SymPlGH.Algebra.Super.Sign

/-!
# Graded placements of a projection on two copies of a factor

Lemma 15.21 and its proof: take two copies of Y and form E_12 := E (x) I_Y and
E_13 := (I (x) c)(E (x) I)(I (x) c); the coefficients of the independent B_u (x) B_v in E_12 E_13
and E_13 E_12 are (-1)^(|u| |v|) A_u A_v and A_v A_u, so an odd coefficient A would satisfy
A A^* = -A^* A, the sum of two positive operators being zero, and A = 0. So every coefficient is
even, and the same argument with two copies of X gives the same on Y.

`E` is a matrix on `X × Y`, with parities `pX` on `X` and `pY` on `Y`.

* With two copies of `X` (coordinates `X × X × Y`): `legA E` is `E` on the last two legs, `legB pX E`
  is `E` on the first and the last legs, placed by the graded exchange of the two copies of `X`. If
  they commute and `E` is self-adjoint, every `Y`-coefficient between coordinates of different
  parities vanishes (`entry_zero_of_parity`), and the `Y`-coefficients commute
  (`yCoefficient_commute`); the partial trace of `legB * legA` over `Y` is the matching Gram
  (`ptrace_legB_legA`).
* With two copies of `Y` (coordinates `Y × X × Y`): `legD E` is `E` on the last two legs, `legC E` is
  `E` on the first two legs, moved past the first copy of `Y` with the Koszul signs. For an even `E`
  with no `Y`-coefficient between different parities, the `X`-coefficients commute when the two
  placements do (`coefficient_commute`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix
open scoped ComplexOrder
open Algebra.Super (sgn)

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- `E` on the second and third legs of `X ⊗ X ⊗ Y`. -/
def legA (E : Matrix (X × Y) (X × Y) ℂ) : Matrix (X × X × Y) (X × X × Y) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then E (a.2.1, a.2.2) (b.2.1, b.2.2) else 0

/-- `E` on the first and third legs of `X ⊗ X ⊗ Y`, by the graded exchange of the copies of `X`. -/
def legB (pX : X → ZMod 2) (E : Matrix (X × Y) (X × Y) ℂ) : Matrix (X × X × Y) (X × X × Y) ℂ :=
  Matrix.of fun a b => sgn (pX a.1 * pX a.2.1) * sgn (pX b.1 * pX b.2.1) *
    (if a.2.1 = b.2.1 then E (a.1, a.2.2) (b.1, b.2.2) else 0)

/-- Entry formula for the product of the first and second graded leg placements of `E`, with the
    parity signs. -/
theorem legA_mul_legB (pX : X → ZMod 2) (E : Matrix (X × Y) (X × Y) ℂ) (x1 x2 x1' x2' : X) (y y' : Y) :
    (legA E * legB pX E) (x1, x2, y) (x1', x2', y') = sgn (pX x1 * pX x2') * sgn (pX x1' * pX x2') *
      (yCoefficient E x2 x2' * yCoefficient E x1 x1') y y' := by
  simp only [Matrix.mul_apply, legA, legB, yCoefficient, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x1]
  · rw [Finset.sum_eq_single x2']
    · simp only [ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y'' _ => ?_
      ring
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- Entry formula for the product of the second and first graded leg placements of `E`, with the
    parity signs. -/
theorem legB_mul_legA (pX : X → ZMod 2) (E : Matrix (X × Y) (X × Y) ℂ) (x1 x2 x1' x2' : X) (y y' : Y) :
    (legB pX E * legA E) (x1, x2, y) (x1', x2', y') = sgn (pX x1 * pX x2) * sgn (pX x1' * pX x2) *
      (yCoefficient E x1 x1' * yCoefficient E x2 x2') y y' := by
  simp only [Matrix.mul_apply, legA, legB, yCoefficient, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x1']
  · rw [Finset.sum_eq_single x2]
    · simp only [ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y'' _ => ?_
      ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb; simp [hb]
  · simp

/-- For self-adjoint `E`, the adjoint of the `Y` coefficient at `(x, x')` is the coefficient at
    `(x', x)`. -/
theorem yCoefficient_conjTranspose {E : Matrix (X × Y) (X × Y) ℂ} (herm : Eᴴ = E) (x x' : X) :
    (yCoefficient E x x')ᴴ = yCoefficient E x' x := by
  ext y y'
  simp only [conjTranspose_apply, yCoefficient, Matrix.of_apply]
  have h := congrFun (congrFun herm (x', y)) (x, y')
  rw [conjTranspose_apply] at h
  exact h

/-- The sign of `e * e` is the sign of `e`. -/
theorem sgn_mul_self_par (e : ZMod 2) : sgn (e * e) = sgn e := by
  have : ∀ a : ZMod 2, a * a = a := by decide
  rw [this]

/-- The sign of an element of `ZMod 2` is nonzero. -/
theorem sgn_ne_zero (e : ZMod 2) : sgn e ≠ 0 := by
  unfold sgn; split_ifs <;> norm_num

/-- **The odd `Y`-coefficients vanish.** -/
theorem yCoefficient_odd (pX : X → ZMod 2) {E : Matrix (X × Y) (X × Y) ℂ} (herm : Eᴴ = E)
    (comm : legA E * legB pX E = legB pX E * legA E) {x x' : X} (h : pX x ≠ pX x') :
    yCoefficient E x x' = 0 := by
  set B := yCoefficient E x x'
  have hB : (yCoefficient E x' x) = Bᴴ := (yCoefficient_conjTranspose herm x x').symm
  have hx' : pX x' = pX x + 1 := by
    have key : ∀ a b : ZMod 2, a ≠ b → b = a + 1 := by decide
    exact key _ _ h
  have rel : ∀ y y', (Bᴴ * B) y y' = - (B * Bᴴ) y y' := by
    intro y y'
    have e1 := congrFun (congrFun comm (x, x', y)) (x', x, y')
    rw [legA_mul_legB, legB_mul_legA, hB] at e1
    rw [sgn_mul_self_par, sgn_mul_self_par, mul_comm (pX x') (pX x), hx',
      Algebra.Super.sgn_add (pX x) 1, Algebra.Super.sgn_one] at e1
    have hu : sgn (pX x * (pX x + 1)) * sgn (pX x) ≠ 0 :=
      mul_ne_zero (sgn_ne_zero _) (sgn_ne_zero _)
    have : sgn (pX x * (pX x + 1)) * sgn (pX x) * (Bᴴ * B) y y' =
        sgn (pX x * (pX x + 1)) * sgn (pX x) * (- (B * Bᴴ) y y') := by
      linear_combination e1
    exact mul_left_cancel₀ hu this
  have htr : (Bᴴ * B).trace = 0 := by
    have e : (Bᴴ * B).trace = - (B * Bᴴ).trace := by
      simp only [trace, diag, rel, Finset.sum_neg_distrib]
    rw [trace_mul_comm B] at e
    linear_combination e / 2
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 htr

/-- A self-adjoint projection whose two placements commute has no entries between points of
    different parity. -/
theorem entry_zero_of_parity (pX : X → ZMod 2) {E : Matrix (X × Y) (X × Y) ℂ} (herm : Eᴴ = E)
    (comm : legA E * legB pX E = legB pX E * legA E) {x x' : X} (h : pX x ≠ pX x') (y y' : Y) :
    E (x, y) (x', y') = 0 := by
  have := congrFun (congrFun (yCoefficient_odd pX herm comm h) y) y'
  simpa [yCoefficient] using this

/-- **The `Y`-coefficients commute.** -/
theorem yCoefficient_commute (pX : X → ZMod 2) {E : Matrix (X × Y) (X × Y) ℂ} (herm : Eᴴ = E)
    (comm : legA E * legB pX E = legB pX E * legA E) (x1 x1' x2 x2' : X) :
    yCoefficient E x1 x1' * yCoefficient E x2 x2' = yCoefficient E x2 x2' * yCoefficient E x1 x1' := by
  by_cases h1 : pX x1 = pX x1'
  · by_cases h2 : pX x2 = pX x2'
    · ext y y'
      have e1 := congrFun (congrFun comm (x1, x2, y)) (x1', x2', y')
      rw [legA_mul_legB, legB_mul_legA] at e1
      simp only [← h1, ← h2] at e1
      have hu : sgn (pX x1 * pX x2) * sgn (pX x1 * pX x2) ≠ 0 :=
        mul_ne_zero (sgn_ne_zero _) (sgn_ne_zero _)
      exact (mul_left_cancel₀ hu e1).symm
    · rw [yCoefficient_odd pX herm comm h2, Matrix.mul_zero, Matrix.zero_mul]
  · rw [yCoefficient_odd pX herm comm h1, Matrix.zero_mul, Matrix.mul_zero]

/-- **The partial trace of `legB * legA` is the matching Gram.** -/
theorem ptrace_legB_legA (pX : X → ZMod 2) {E : Matrix (X × Y) (X × Y) ℂ}
    (hpar : ∀ x x' y y', pX x ≠ pX x' → E (x, y) (x', y') = 0) (x1 x2 x1' x2' : X) :
    ∑ y, (legB pX E * legA E) (x1, x2, y) (x1', x2', y) = matchingGram E (x1, x2) (x1', x2') := by
  simp_rw [legB_mul_legA]
  simp only [matchingGram, yCoefficient, Matrix.mul_apply, Matrix.of_apply]
  by_cases h : pX x1 = pX x1'
  · rw [← h, Algebra.Super.sgn_mul_self]; simp only [one_mul]
  · simp [hpar x1 x1' _ _ h]

/-- `E` on the second and third legs of `Y ⊗ X ⊗ Y`. -/
def legD (E : Matrix (X × Y) (X × Y) ℂ) : Matrix (Y × X × Y) (Y × X × Y) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then E a.2 b.2 else 0

/-- `E` on the first two legs of `Y ⊗ X ⊗ Y`, moved past the first copy of `Y`. -/
def legC (pX : X → ZMod 2) (pY : Y → ZMod 2) (E : Matrix (X × Y) (X × Y) ℂ) :
    Matrix (Y × X × Y) (Y × X × Y) ℂ :=
  Matrix.of fun a b => sgn (pX a.2.1 * pY a.1) * sgn (pX b.2.1 * pY b.1) *
    (if a.2.2 = b.2.2 then E (a.2.1, a.1) (b.2.1, b.1) else 0)

/-- For `E` respecting the parity of `X` and of total parity, the third graded leg placement has
    the stated block form. -/
theorem legC_eq (pX : X → ZMod 2) (pY : Y → ZMod 2) {E : Matrix (X × Y) (X × Y) ℂ}
    (hpar : ∀ x x' y y', pX x ≠ pX x' → E (x, y) (x', y') = 0)
    (heven : ∀ x y x' y', E (x, y) (x', y') ≠ 0 → pX x + pY y = pX x' + pY y') :
    legC pX pY E = Matrix.of fun a b => if a.2.2 = b.2.2 then E (a.2.1, a.1) (b.2.1, b.1) else 0 := by
  ext a b
  simp only [legC, Matrix.of_apply]
  split_ifs with h
  · by_cases hE : E (a.2.1, a.1) (b.2.1, b.1) = 0
    · rw [hE, mul_zero]
    · have hx : pX a.2.1 = pX b.2.1 := by
        by_contra hx; exact hE (hpar _ _ _ _ hx)
      have hy : pY a.1 = pY b.1 := by
        have := heven _ _ _ _ hE
        rw [hx] at this
        exact add_left_cancel this
      rw [← hx, ← hy, Algebra.Super.sgn_mul_self, one_mul]
  · simp

/-- **The `X`-coefficients commute.** -/
theorem coefficient_commute (pX : X → ZMod 2) (pY : Y → ZMod 2) {E : Matrix (X × Y) (X × Y) ℂ}
    (hpar : ∀ x x' y y', pX x ≠ pX x' → E (x, y) (x', y') = 0)
    (heven : ∀ x y x' y', E (x, y) (x', y') ≠ 0 → pX x + pY y = pX x' + pY y')
    (comm : legC pX pY E * legD E = legD E * legC pX pY E) (y1 y1' y2 y2' : Y) :
    coefficient E y1 y1' * coefficient E y2 y2' = coefficient E y2 y2' * coefficient E y1 y1' := by
  rw [legC_eq pX pY hpar heven] at comm
  ext x x'
  have e1 := congrFun (congrFun comm (y1, x, y2)) (y1', x', y2')
  simp only [Matrix.mul_apply, legD, coefficient, Matrix.of_apply, Fintype.sum_prod_type] at e1 ⊢
  rw [Finset.sum_eq_single y1', Finset.sum_eq_single y1] at e1
  · simp only [ite_true] at e1
    rw [Finset.sum_congr rfl fun x'' _ => (Finset.sum_eq_single y2 (fun b _ hb => by simp [Ne.symm hb])
      (by simp))] at e1
    rw [Finset.sum_congr rfl fun x'' _ => (Finset.sum_eq_single y2' (fun b _ hb => by simp [hb])
      (by simp))] at e1
    simpa [mul_comm] using e1
  · intro b _ hb; simp [Ne.symm hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-! ### Projections and fixed vectors of the placements -/

/-- The sign of an element of `ZMod 2` is real. -/
alias sgn_star := SymPlGH.Algebra.Super.star_sgn

/-- The first placement of an idempotent is idempotent. -/
theorem legA_idem {E : Matrix (X × Y) (X × Y) ℂ} (idem : E * E = E) : legA E * legA E = legA E := by
  ext a c
  simp only [Matrix.mul_apply, legA, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  by_cases h1 : a.1 = c.1
  · simp only [h1, ↓reduceIte]
    have h := congrFun (congrFun idem a.2) c.2
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    exact h
  · simp [h1]

/-- The first placement of a self-adjoint matrix is self-adjoint. -/
theorem legA_herm {E : Matrix (X × Y) (X × Y) ℂ} (herm : Eᴴ = E) : (legA E)ᴴ = legA E := by
  ext a c
  have h := congrFun (congrFun herm a.2) c.2
  rw [conjTranspose_apply] at h
  simp only [conjTranspose_apply, legA, Matrix.of_apply]
  by_cases h1 : a.1 = c.1
  · simp only [h1, ↓reduceIte]; exact h
  · have h2 : ¬ c.1 = a.1 := fun e => h1 e.symm
    simp only [h1, h2, ↓reduceIte, star_zero]

/-- The graded exchange of the two copies of `X`. -/
def swapX (pX : X → ZMod 2) : Matrix (X × X × Y) (X × X × Y) ℂ :=
  Matrix.of fun a b => if a = (b.2.1, b.1, b.2.2) then sgn (pX b.1 * pX b.2.1) else 0

/-- Entry formula for multiplying by the graded swap of the two `X` factors. -/
theorem swapX_mul_apply {γ : Type} (pX : X → ZMod 2) (M : Matrix (X × X × Y) γ ℂ) (a : X × X × Y)
    (c : γ) : (swapX (Y := Y) pX * M) a c = sgn (pX a.1 * pX a.2.1) * M (a.2.1, a.1, a.2.2) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a.2.1, a.1, a.2.2)]
  · simp only [swapX, Matrix.of_apply, ↓reduceIte, mul_comm (pX a.2.1)]
  · intro b _ hb
    simp only [swapX, Matrix.of_apply]
    split_ifs with hh
    · exact absurd (by subst hh; rfl) hb
    · rw [zero_mul]
  · simp

/-- The graded swap of the two `X` factors applied to a vector swaps the coordinates with the
    parity sign. -/
theorem swapX_mulVec_apply (pX : X → ZMod 2) (v : X × X × Y → ℂ) (a : X × X × Y) :
    (swapX (Y := Y) pX *ᵥ v) a = sgn (pX a.1 * pX a.2.1) * v (a.2.1, a.1, a.2.2) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (a.2.1, a.1, a.2.2)]
  · simp only [swapX, Matrix.of_apply, ↓reduceIte, mul_comm (pX a.2.1)]
  · intro b _ hb
    simp only [swapX, Matrix.of_apply]
    split_ifs with hh
    · exact absurd (by subst hh; rfl) hb
    · rw [zero_mul]
  · simp

/-- The adjoint graded swap applied to a vector swaps the coordinates with the parity sign. -/
theorem conj_swapX_mulVec_apply (pX : X → ZMod 2) (v : X × X × Y → ℂ) (a : X × X × Y) :
    ((swapX (Y := Y) pX)ᴴ *ᵥ v) a = sgn (pX a.1 * pX a.2.1) * v (a.2.1, a.1, a.2.2) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (a.2.1, a.1, a.2.2)]
  · simp only [conjTranspose_apply, swapX, Matrix.of_apply, ↓reduceIte, sgn_star]
  · intro b _ hb
    simp only [conjTranspose_apply, swapX, Matrix.of_apply]
    split_ifs with hh
    · exact absurd (by rw [hh]) hb
    · rw [star_zero, zero_mul]
  · simp

/-- Entry formula for conjugating `M` by the graded swap of the two `X` factors. -/
theorem mul_swapX_conj_apply (pX : X → ZMod 2) (M : Matrix (X × X × Y) (X × X × Y) ℂ) (a c : X × X × Y) :
    (M * (swapX (Y := Y) pX)ᴴ) a c = M a (c.2.1, c.1, c.2.2) * sgn (pX c.1 * pX c.2.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (c.2.1, c.1, c.2.2)]
  · simp only [conjTranspose_apply, swapX, Matrix.of_apply, ↓reduceIte, sgn_star, mul_comm (pX c.2.1)]
  · intro b _ hb
    simp only [conjTranspose_apply, swapX, Matrix.of_apply]
    split_ifs with hh
    · exact absurd (by subst hh; rfl) hb
    · rw [star_zero, mul_zero]
  · simp

/-- The graded second placement is the first placement conjugated by the graded swap. -/
theorem legB_eq_conj (pX : X → ZMod 2) (E : Matrix (X × Y) (X × Y) ℂ) :
    legB pX E = swapX pX * legA E * (swapX pX)ᴴ := by
  ext a c
  rw [mul_swapX_conj_apply, swapX_mul_apply]
  simp only [legB, legA, Matrix.of_apply]
  ring

/-- The graded swap of the two `X` factors is unitary. -/
theorem swapX_unitary (pX : X → ZMod 2) : (swapX (Y := Y) pX)ᴴ * swapX pX = 1 := by
  ext a c
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (a.2.1, a.1, a.2.2)]
  · simp only [conjTranspose_apply, swapX, Matrix.of_apply, Matrix.one_apply]
    by_cases h : a = c
    · subst h; simp only [↓reduceIte, sgn_star]
      exact Algebra.Super.sgn_mul_self _
    · have : ¬ (a.2.1, a.1, a.2.2) = (c.2.1, c.1, c.2.2) := by
        intro e; apply h
        simp only [Prod.mk.injEq] at e
        exact Prod.ext e.2.1 (Prod.ext e.1 e.2.2)
      simp [h, this]
  · intro b _ hb
    simp only [conjTranspose_apply, swapX, Matrix.of_apply]
    split_ifs <;> simp_all
  · simp

/-- A conjugate of an idempotent by an isometry is idempotent. -/
theorem conj_idem {M U A : Matrix (X × X × Y) (X × X × Y) ℂ} (hU : Uᴴ * U = 1) (hA : A * A = A)
    (hM : M = U * A * Uᴴ) : M * M = M := by
  rw [hM]
  calc U * A * Uᴴ * (U * A * Uᴴ) = U * A * (Uᴴ * U) * A * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * A * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U A A, hA]

/-- A conjugate of a self-adjoint matrix is self-adjoint. -/
theorem conj_herm {M U A : Matrix (X × X × Y) (X × X × Y) ℂ} (hA : Aᴴ = A) (hM : M = U * A * Uᴴ) :
    Mᴴ = M := by
  rw [hM, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA, Matrix.mul_assoc]

/-- The tensor product of three coordinate vectors. -/
def vec3 {A B D : Type} (u : A → ℂ) (v : B → ℂ) (z : D → ℂ) : A × B × D → ℂ :=
  fun a => u a.1 * (v a.2.1 * z a.2.2)

/-- The first placement fixes the tripled product vector when `E` fixes the product vector. -/
theorem legA_fix {E : Matrix (X × Y) (X × Y) ℂ} {x0 : X → ℂ} {y0 : Y → ℂ}
    (fix : E *ᵥ (fun b => x0 b.1 * y0 b.2) = fun b => x0 b.1 * y0 b.2) :
    legA E *ᵥ vec3 x0 x0 y0 = vec3 x0 x0 y0 := by
  funext a
  have h := congrFun fix a.2
  simp only [mulVec, dotProduct, legA, Matrix.of_apply, vec3, Fintype.sum_prod_type] at h ⊢
  rw [Finset.sum_eq_single a.1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [↓reduceIte]
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The graded swap fixes `x0 ⊗ x0 ⊗ y0` when `x0` is supported on even elements. -/
theorem swapX_fix (pX : X → ZMod 2) {x0 : X → ℂ} (y0 : Y → ℂ) (hx0 : ∀ x, x0 x ≠ 0 → pX x = 0) :
    swapX pX *ᵥ vec3 x0 x0 y0 = vec3 x0 x0 y0 := by
  funext a
  rw [swapX_mulVec_apply]
  simp only [vec3]
  by_cases h : x0 a.1 = 0
  · simp [h]
  · rw [hx0 _ h, zero_mul, Algebra.Super.sgn_zero]; ring

/-- The adjoint graded swap fixes `x0 ⊗ x0 ⊗ y0` when `x0` is supported on even elements. -/
theorem conj_swapX_fix (pX : X → ZMod 2) {x0 : X → ℂ} (y0 : Y → ℂ) (hx0 : ∀ x, x0 x ≠ 0 → pX x = 0) :
    (swapX pX)ᴴ *ᵥ vec3 x0 x0 y0 = vec3 x0 x0 y0 := by
  funext a
  rw [conj_swapX_mulVec_apply]
  simp only [vec3]
  by_cases h : x0 a.1 = 0
  · simp [h]
  · rw [hx0 _ h, zero_mul, Algebra.Super.sgn_zero]; ring

/-- The graded second placement fixes the tripled product vector when the vector is even. -/
theorem legB_fix (pX : X → ZMod 2) {E : Matrix (X × Y) (X × Y) ℂ} {x0 : X → ℂ} {y0 : Y → ℂ}
    (hx0 : ∀ x, x0 x ≠ 0 → pX x = 0)
    (fix : E *ᵥ (fun b => x0 b.1 * y0 b.2) = fun b => x0 b.1 * y0 b.2) :
    legB pX E *ᵥ vec3 x0 x0 y0 = vec3 x0 x0 y0 := by
  rw [legB_eq_conj, ← mulVec_mulVec, ← mulVec_mulVec, conj_swapX_fix pX y0 hx0, legA_fix fix,
    swapX_fix pX y0 hx0]

/-- The graded second placement of an idempotent is idempotent. -/
theorem legB_idem (pX : X → ZMod 2) {E : Matrix (X × Y) (X × Y) ℂ} (idem : E * E = E) :
    legB pX E * legB pX E = legB pX E :=
  conj_idem (swapX_unitary pX) (legA_idem idem) (legB_eq_conj pX E)

/-- The graded second placement of a self-adjoint matrix is self-adjoint. -/
theorem legB_herm (pX : X → ZMod 2) {E : Matrix (X × Y) (X × Y) ℂ} (herm : Eᴴ = E) :
    (legB pX E)ᴴ = legB pX E :=
  conj_herm (legA_herm herm) (legB_eq_conj pX E)

/-! ### The placements on two copies of `Y` -/

/-- The move of `X` to the front of `Y ⊗ X ⊗ Y`, with the Koszul sign. -/
def moveYX (pX : X → ZMod 2) (pY : Y → ZMod 2) : Matrix (X × Y × Y) (Y × X × Y) ℂ :=
  Matrix.of fun b a => if b = (a.2.1, a.1, a.2.2) then sgn (pX a.2.1 * pY a.1) else 0

/-- Entry formula for multiplying by the graded move of `Y` past `X`. -/
theorem moveYX_mul_apply {γ : Type} (pX : X → ZMod 2) (pY : Y → ZMod 2) (M : Matrix (Y × X × Y) γ ℂ)
    (b : X × Y × Y) (c : γ) :
    (moveYX pX pY * M) b c = sgn (pX b.1 * pY b.2.1) * M (b.2.1, b.1, b.2.2) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b.2.1, b.1, b.2.2)]
  · simp only [moveYX, Matrix.of_apply, ↓reduceIte]
  · intro a _ ha
    simp only [moveYX, Matrix.of_apply]
    split_ifs with hh
    · exact absurd (by subst hh; rfl) ha
    · rw [zero_mul]
  · simp

/-- Entry formula for multiplying by the adjoint graded move of `Y` past `X`. -/
theorem conj_moveYX_mul_apply {γ : Type} (pX : X → ZMod 2) (pY : Y → ZMod 2) (M : Matrix (X × Y × Y) γ ℂ)
    (a : Y × X × Y) (c : γ) :
    ((moveYX pX pY)ᴴ * M) a c = sgn (pX a.2.1 * pY a.1) * M (a.2.1, a.1, a.2.2) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a.2.1, a.1, a.2.2)]
  · simp only [conjTranspose_apply, moveYX, Matrix.of_apply, ↓reduceIte, sgn_star]
  · intro b _ hb
    simp only [conjTranspose_apply, moveYX, Matrix.of_apply]
    split_ifs with hh
    · exact absurd hh hb
    · rw [star_zero, zero_mul]
  · simp

/-- The graded move of `Y` past `X` applied to a vector permutes the coordinates with the parity
    sign. -/
theorem moveYX_mulVec_apply (pX : X → ZMod 2) (pY : Y → ZMod 2) (v : Y × X × Y → ℂ) (b : X × Y × Y) :
    (moveYX pX pY *ᵥ v) b = sgn (pX b.1 * pY b.2.1) * v (b.2.1, b.1, b.2.2) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (b.2.1, b.1, b.2.2)]
  · simp only [moveYX, Matrix.of_apply, ↓reduceIte]
  · intro a _ ha
    simp only [moveYX, Matrix.of_apply]
    split_ifs with hh
    · exact absurd (by subst hh; rfl) ha
    · rw [zero_mul]
  · simp

/-- The adjoint graded move of `Y` past `X` applied to a vector permutes the coordinates with the
    parity sign. -/
theorem conj_moveYX_mulVec_apply (pX : X → ZMod 2) (pY : Y → ZMod 2) (v : X × Y × Y → ℂ) (a : Y × X × Y) :
    ((moveYX pX pY)ᴴ *ᵥ v) a = sgn (pX a.2.1 * pY a.1) * v (a.2.1, a.1, a.2.2) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (a.2.1, a.1, a.2.2)]
  · simp only [conjTranspose_apply, moveYX, Matrix.of_apply, ↓reduceIte, sgn_star]
  · intro b _ hb
    simp only [conjTranspose_apply, moveYX, Matrix.of_apply]
    split_ifs with hh
    · exact absurd hh hb
    · rw [star_zero, zero_mul]
  · simp

/-- The third graded leg placement is the first placement conjugated by the graded move of `Y` past
    `X`. -/
theorem legC_eq_conj (pX : X → ZMod 2) (pY : Y → ZMod 2) (E : Matrix (X × Y) (X × Y) ℂ) :
    legC pX pY E = (moveYX pX pY)ᴴ * placeFirst E * moveYX pX pY := by
  ext a c
  rw [Matrix.mul_assoc, conj_moveYX_mul_apply, Matrix.mul_apply, Finset.sum_eq_single (c.2.1, c.1, c.2.2)]
  · simp only [legC, placeFirst, moveYX, Matrix.of_apply, ↓reduceIte]
    split_ifs <;> ring
  · intro b _ hb
    simp only [moveYX, Matrix.of_apply]
    split_ifs with hh
    · exact absurd hh hb
    · rw [mul_zero]
  · simp

/-- The graded move of `Y` past `X` is unitary. -/
theorem moveYX_unitary (pX : X → ZMod 2) (pY : Y → ZMod 2) : moveYX pX pY * (moveYX pX pY)ᴴ = 1 := by
  ext b d
  rw [moveYX_mul_apply]
  simp only [conjTranspose_apply, moveYX, Matrix.of_apply, Matrix.one_apply]
  by_cases h : b = d
  · subst h; simp only [↓reduceIte, sgn_star]; exact Algebra.Super.sgn_mul_self _
  · have h' : ¬ d = (b.1, b.2.1, b.2.2) := fun e => h (by rw [e])
    simp [h, h']

/-- The placement `legD` of an idempotent is idempotent. -/
theorem legD_idem {E : Matrix (X × Y) (X × Y) ℂ} (idem : E * E = E) : legD E * legD E = legD E := by
  ext a c
  simp only [Matrix.mul_apply, legD, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  by_cases h1 : a.1 = c.1
  · simp only [h1, ↓reduceIte]
    have h := congrFun (congrFun idem a.2) c.2
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    exact h
  · simp [h1]

/-- The placement `legD` of a self-adjoint matrix is self-adjoint. -/
theorem legD_herm {E : Matrix (X × Y) (X × Y) ℂ} (herm : Eᴴ = E) : (legD E)ᴴ = legD E := by
  ext a c
  have h := congrFun (congrFun herm a.2) c.2
  rw [conjTranspose_apply] at h
  simp only [conjTranspose_apply, legD, Matrix.of_apply]
  by_cases h1 : a.1 = c.1
  · simp only [h1, ↓reduceIte]; exact h
  · have h2 : ¬ c.1 = a.1 := fun e => h1 e.symm
    simp only [h1, h2, ↓reduceIte, star_zero]

/-- Placing an idempotent in the first position gives an idempotent. -/
theorem placeFirst_idem {E : Matrix (X × Y) (X × Y) ℂ} (idem : E * E = E) :
    placeFirst E * placeFirst E = placeFirst E := by
  ext a c
  have h := congrFun (congrFun idem (a.1, a.2.1)) (c.1, c.2.1)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  simp only [Matrix.mul_apply, placeFirst, Fintype.sum_prod_type]
  have inner : ∀ (x : X) (y : Y), ∑ z : Y, E (a.1, a.2.1) (x, y) * (if a.2.2 = z then 1 else 0) *
      (E (x, y) (c.1, c.2.1) * (if z = c.2.2 then 1 else 0)) =
      E (a.1, a.2.1) (x, y) * E (x, y) (c.1, c.2.1) * (if a.2.2 = c.2.2 then 1 else 0) := by
    intro x y
    rw [Finset.sum_eq_single a.2.2 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [↓reduceIte, mul_one]; ring
  simp only [inner, ← Finset.sum_mul, h]

/-- Placing a self-adjoint matrix in the first position gives a self-adjoint matrix. -/
theorem placeFirst_herm {E : Matrix (X × Y) (X × Y) ℂ} (herm : Eᴴ = E) : (placeFirst E)ᴴ = placeFirst E := by
  ext a c
  have h := congrFun (congrFun herm (a.1, a.2.1)) (c.1, c.2.1)
  rw [conjTranspose_apply] at h
  simp only [conjTranspose_apply, placeFirst, star_mul', h]
  by_cases h1 : a.2.2 = c.2.2
  · simp [h1]
  · have h2 : ¬ c.2.2 = a.2.2 := fun e => h1 e.symm
    simp [h1, h2]

/-- The graded placement `legC` of an idempotent is idempotent. -/
theorem legC_idem (pX : X → ZMod 2) (pY : Y → ZMod 2) {E : Matrix (X × Y) (X × Y) ℂ} (idem : E * E = E) :
    legC pX pY E * legC pX pY E = legC pX pY E := by
  rw [legC_eq_conj]
  calc (moveYX pX pY)ᴴ * placeFirst E * moveYX pX pY * ((moveYX pX pY)ᴴ * placeFirst E * moveYX pX pY)
      = (moveYX pX pY)ᴴ * placeFirst E * (moveYX pX pY * (moveYX pX pY)ᴴ) * placeFirst E *
          moveYX pX pY := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [moveYX_unitary, Matrix.mul_one, Matrix.mul_assoc _ (placeFirst E) (placeFirst E),
          placeFirst_idem idem]

/-- The graded placement `legC` of a self-adjoint matrix is self-adjoint. -/
theorem legC_herm (pX : X → ZMod 2) (pY : Y → ZMod 2) {E : Matrix (X × Y) (X × Y) ℂ} (herm : Eᴴ = E) :
    (legC pX pY E)ᴴ = legC pX pY E := by
  rw [legC_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    placeFirst_herm herm, Matrix.mul_assoc]

/-- The placement `legD` fixes the corresponding tripled product vector. -/
theorem legD_fix {E : Matrix (X × Y) (X × Y) ℂ} {x0 : X → ℂ} {y0 : Y → ℂ}
    (fix : E *ᵥ (fun b => x0 b.1 * y0 b.2) = fun b => x0 b.1 * y0 b.2) :
    legD E *ᵥ vec3 y0 x0 y0 = vec3 y0 x0 y0 := by
  funext a
  have h := congrFun fix a.2
  simp only [mulVec, dotProduct, legD, Matrix.of_apply, vec3, Fintype.sum_prod_type] at h ⊢
  rw [Finset.sum_eq_single a.1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [↓reduceIte]
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The graded placement `legC` fixes the corresponding tripled product vector when the vector is
    even. -/
theorem legC_fix (pX : X → ZMod 2) (pY : Y → ZMod 2) {E : Matrix (X × Y) (X × Y) ℂ} {x0 : X → ℂ}
    {y0 : Y → ℂ} (hx0 : ∀ x, x0 x ≠ 0 → pX x = 0)
    (fix : E *ᵥ (fun b => x0 b.1 * y0 b.2) = fun b => x0 b.1 * y0 b.2) :
    legC pX pY E *ᵥ vec3 y0 x0 y0 = vec3 y0 x0 y0 := by
  have hm : moveYX pX pY *ᵥ vec3 y0 x0 y0 = vec3 x0 y0 y0 := by
    funext b
    rw [moveYX_mulVec_apply]
    simp only [vec3]
    by_cases h : x0 b.1 = 0
    · simp [h]
    · rw [hx0 _ h, zero_mul, Algebra.Super.sgn_zero]; ring
  have hp : placeFirst E *ᵥ vec3 x0 y0 y0 = vec3 x0 y0 y0 := by
    funext a
    have h := congrFun fix (a.1, a.2.1)
    simp only [mulVec, dotProduct, placeFirst, vec3, Fintype.sum_prod_type] at h ⊢
    rw [show x0 a.1 * (y0 a.2.1 * y0 a.2.2) = (x0 a.1 * y0 a.2.1) * y0 a.2.2 by ring, ← h,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single a.2.2 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [↓reduceIte]; ring
  have hmc : (moveYX pX pY)ᴴ *ᵥ vec3 x0 y0 y0 = vec3 y0 x0 y0 := by
    funext a
    rw [conj_moveYX_mulVec_apply]
    simp only [vec3]
    by_cases h : x0 a.2.1 = 0
    · simp [h]
    · rw [hx0 _ h, zero_mul, Algebra.Super.sgn_zero]; ring
  rw [legC_eq_conj, ← mulVec_mulVec, ← mulVec_mulVec, hm, hp, hmc]

end SymPlGH.Evaluation.Odd.Matching
