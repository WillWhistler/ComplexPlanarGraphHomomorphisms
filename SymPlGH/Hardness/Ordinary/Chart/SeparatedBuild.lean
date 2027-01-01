module

public import SymPlGH.Hardness.Ordinary.Chart.Residual

/-!
# The separated chart from the diagonal hidden law (Lemma 35.10)

See Section 35. From the
separated form of the middle blocks and endpoint fusion: for fixed
`(i, p, x)` the ratio `r(j) = α_{ij,p}(x) conj α_{ij,p₀}(x)` is a character of
`(O, *_i)`, hence a row `U_i(a₀, ·)`; relabelling the hidden labels of the
`E`-class `(i, p, x)` by the row product `a ↦ a'`,
`U_i(a', ·) = U_i(a, ·) U_i(a₀, ·)`, makes the endpoint phases `α_{ij} = α_{ij,p₀}`
independent of `p`, and the core takes the separated form of `SeparatedChart`
(`DiagonalHiddenLaw.residualShift`, `DiagonalHiddenLaw.core_shift`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

namespace DiagonalHiddenLaw

variable (D : DiagonalHiddenLaw P L X)

/-- The diagonal endpoint phase at `x` is `i ^ |x|`. -/
theorem endpoint_diag (i : Fin D.h) (p : Fin D.s) (x : Cube D.e) :
    D.endpoint i i p x = Complex.I ^ hamming x := by
  unfold endpoint
  rw [D.diag, D.diag]
  simp only [add_zero, hamming_zero, pow_zero, mul_one]
  have hV : D.V i p D.p₀ ≠ 0 := by
    intro h; have := D.V_unimodular i p D.p₀; rw [h] at this; simp at this
  field_simp

/-- The residual ratio `r(j) = α_{ij,p}(x) conj α_{ij,p₀}(x)`. -/
def resRatio (i : Fin D.h) (p : Fin D.s) (x : Cube D.e) (j : Fin D.h) : ℂ :=
  D.endpoint i j p x * star (D.endpoint i j D.p₀ x)

variable {perm : Fin D.h → Fin D.h → Equiv.Perm (Fin D.e)}
  (hres : ∀ i j (Z W : Fin D.s × Cube D.e), D.C i j Z W =
    D.C i j (Z.1, 0) (W.1, 0) * D.endpoint i j Z.1 Z.2 * D.endpoint j i W.1 W.2 *
      (-1 : ℂ) ^ (permPairing (perm i j) Z.2 W.2).val)
  (sc : ℂ) (hsc : sc ≠ 0)
  (comm : ∀ c d, Commute (SymPlGH.ProjectingSpider.triangleSlice L.core sc c)
    (SymPlGH.ProjectingSpider.triangleSlice L.core sc d))

include hres hsc comm in
/-- **The residual ratio is a character** of `(O, *_i)` Lemma 35.10. -/
theorem resRatio_mul (i : Fin D.h) (p : Fin D.s) (x : Cube D.e) (j k : Fin D.h) :
    D.resRatio i p x (D.mul i j k) = D.resRatio i p x j * D.resRatio i p x k := by
  have hf := (D.fusion_of_comm hres sc hsc comm i j k).1 p D.p₀ x
  unfold fv at hf
  unfold resRatio
  have u1 := D.endpoint_unimod i (D.mul i j k) D.p₀ x
  have u2 := D.endpoint_unimod' i k p x
  have u3 := D.endpoint_unimod' i j p x
  have u4 := D.endpoint_unimod i k D.p₀ x
  have u5 := D.endpoint_unimod i j D.p₀ x
  set A := D.endpoint i (D.mul i j k) p x
  set A0 := D.endpoint i (D.mul i j k) D.p₀ x
  set Bk := D.endpoint i k p x
  set Bk0 := D.endpoint i k D.p₀ x
  set Bj := D.endpoint i j p x
  set Bj0 := D.endpoint i j D.p₀ x
  linear_combination (-(A * star A0 * (Bj * star Bj))) * u2 - (A * star A0) * u3 +
    (star A0 * Bk * Bj) * hf + (star Bk0 * star Bj0 * Bk * Bj) * u1

/-- The residual ratio at the base outer class is one. -/
theorem resRatio_self (i : Fin D.h) (p : Fin D.s) (x : Cube D.e) : D.resRatio i p x i = 1 := by
  unfold resRatio
  rw [D.endpoint_diag, D.endpoint_diag, star_pow, ← mul_pow, Complex.star_def,
    Complex.mul_conj, Complex.normSq_I]
  simp

/-- Multiplicativity of the residual ratios (the content of endpoint fusion
used for the relabelling). -/
def ResCharacter : Prop :=
  ∀ i p x j k, D.resRatio i p x (D.mul i j k) = D.resRatio i p x j * D.resRatio i p x k

include hres hsc comm in
/-- The residual ratios of a diagonal hidden law are characters. -/
theorem res_character : D.ResCharacter := fun i p x j k => D.resRatio_mul hres sc hsc comm i p x j k

variable {D} (hchar : D.ResCharacter)

/-- The row `a₀` with `U_i(a₀, ·) = r` for the class `(i, Z)`. -/
def rowRes (i : Fin D.h) (Z : Fin D.s × Cube D.e) : Fin D.h :=
  Classical.choose (D.exists_row_of_character i (D.resRatio i Z.1 Z.2) (hchar i Z.1 Z.2)
    (D.resRatio_self i Z.1 Z.2))

/-- The residual row is the row of the character table equal to the residual ratio. -/
theorem rowRes_spec (i : Fin D.h) (Z : Fin D.s × Cube D.e) (t : Fin D.h) :
    D.U i (rowRes hchar i Z) t = D.resRatio i Z.1 Z.2 t :=
  Classical.choose_spec (D.exists_row_of_character i (D.resRatio i Z.1 Z.2) (hchar i Z.1 Z.2)
    (D.resRatio_self i Z.1 Z.2)) t

omit hchar in
/-- The product of two rows of a character table is a row. -/
theorem exists_row_mul (i a a₀ : Fin D.h) : ∃ a', ∀ t, D.U i a' t = D.U i a t * D.U i a₀ t :=
  D.exists_row_of_character i (fun t => D.U i a t * D.U i a₀ t)
    (fun j k => by simp only [D.U_mul]; ring) (by simp [D.U_one])

/-- The row product `a ↦ a'`, `U_i(a', ·) = U_i(a, ·) U_i(a₀, ·)`. -/
def shiftFun (i : Fin D.h) (Z : Fin D.s × Cube D.e) (a : Fin D.h) : Fin D.h :=
  Classical.choose (exists_row_mul i a (rowRes hchar i Z))

/-- The shifted row is the product of the original row and the residual row. -/
theorem shiftFun_spec (i Z a t) :
    D.U i (shiftFun hchar i Z a) t = D.U i a t * D.U i (rowRes hchar i Z) t :=
  Classical.choose_spec (exists_row_mul i a (rowRes hchar i Z)) t

/-- The shift of hidden labels is injective. -/
theorem shiftFun_injective (i Z) : Function.Injective (shiftFun hchar i Z) := by
  intro a a' h
  apply D.row_injective i
  intro t
  have h1 := shiftFun_spec hchar i Z a t
  have h2 := shiftFun_spec hchar i Z a' t
  rw [h] at h1
  exact mul_right_cancel₀ (D.U_ne_zero _ _ _) (h1.symm.trans h2)

/-- **The hidden relabelling** of Lemma 35.10, as a permutation of each
`E`-class. -/
def shiftPerm (i : Fin D.h) (Z : Fin D.s × Cube D.e) : Equiv.Perm (Fin D.h) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (shiftFun_injective hchar i Z))

/-- The relabelling on all labels: it fixes the outer, residual and active
labels. -/
def shiftLabel : (Fin D.h × Fin D.s × Cube D.e × Fin D.h) ≃ (Fin D.h × Fin D.s × Cube D.e × Fin D.h) where
  toFun t := (t.1, t.2.1, t.2.2.1, shiftPerm hchar t.1 (t.2.1, t.2.2.1) t.2.2.2)
  invFun t := (t.1, t.2.1, t.2.2.1, (shiftPerm hchar t.1 (t.2.1, t.2.2.1)).symm t.2.2.2)
  left_inv t := by simp
  right_inv t := by simp

end DiagonalHiddenLaw

end SymPlGH.Hardness.Ordinary.Chart
