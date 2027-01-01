module

public import SymPlGH.Hardness.Ordinary.Chart.HiddenSteps

/-!
# The hidden law: sign gauge and Step 3

See Section 35.

* `HiddenGrid`: the form of Lemma 32.3 on the colours `(i, X, a)`, with
  every `u_(iX)` complex Hadamard with the row `a₀` of ones, and diagonal
  one. `HiddenGrid.signGauge`: `g(i, X, a) := u_(iX)(a, i)` is a sign, and
  `g_A g_B H(A, B)` is a `GaugedGrid` with the same middle matrices; the
  triangle slices do not change (`gridSlice_gauge`).
* `GaugedGrid.hiddenGroupForm` (Step 3): from the two product identities of the hidden columns, the columns of
  every `u_(iX)` form one abelian group law `*_i` on `O` with identity `i`,
  independent of `X`, with `i *_j (j *_i k) = k`; every `u_(iX)` is the
  character table `U_i := u_(iX₀)` with its rows permuted by `σ_(iX)`, so
  `H((i, X, a), (j, Y, b)) = C_ij(X, Y) U_i(σ_(iX) a, j) U_j(σ_(jY) b, i)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open scoped BigOperators Matrix

variable {h : ℕ} {M : Type} [Fintype M] [DecidableEq M]

/-- **The hidden law** of Lemma 35.5 on the colours `(i, X, a)`: group laws
`*_i` with character tables `U_i`, hidden relabellings `σ_(iX)`, and the
middle matrices `C`. -/
structure HiddenGroupForm (H : Matrix (Fin h × M × Fin h) (Fin h × M × Fin h) ℂ)
    (C : Fin h → Fin h → Matrix M M ℂ) where
  mul : Fin h → Fin h → Fin h → Fin h
  mul_assoc : ∀ i j k l, mul i (mul i j k) l = mul i j (mul i k l)
  mul_comm : ∀ i j k, mul i j k = mul i k j
  mul_one : ∀ i j, mul i j i = j
  mul_inv : ∀ i j, ∃ k, mul i j k = i
  mul_inv_compat : ∀ i j k, mul j i (mul i j k) = k
  U : Fin h → Matrix (Fin h) (Fin h) ℂ
  U_one : ∀ i a, U i a i = 1
  U_mul : ∀ i a j k, U i a (mul i j k) = U i a j * U i a k
  U_orth : ∀ i, U i * (U i)ᴴ = (h : ℂ) • 1
  U_unit : ∀ i a j, star (U i a j) * U i a j = 1
  σ : Fin h → M → Equiv.Perm (Fin h)
  hidden : ∀ i X a j Y b, H (i, X, a) (j, Y, b) = C i j X Y * U i (σ i X a) j * U j (σ j Y b) i

namespace GaugedGrid

variable (G : GaugedGrid h M)

/-- The column realising a product in the hidden table is unique. -/
theorem col_eq_of_H2 {j : Fin h} {Y : M} {i k b b' : Fin h}
    (hb : ∀ a, G.u j Y a k = G.u j Y a i * G.u j Y a b)
    (hb' : ∀ a, G.u j Y a k = G.u j Y a i * G.u j Y a b') : b = b' := by
  refine col_injective (G.u_orth j Y) (Fin.pos i) fun a => ?_
  have e := (hb a).symm.trans (hb' a)
  have hne : G.u j Y a i ≠ 0 := fun h0 => by simpa [h0] using G.u_unit j Y a i
  exact mul_left_cancel₀ hne e

/-- **Lemma 35.5**: commuting scaled-unitary triangle slices give the
hidden law. -/
theorem hiddenGroupForm [Nonempty M]
    (comm : ∀ c d, Commute (gridSlice G.H c) (gridSlice G.H d))
    (unit : ∀ c, ∃ κ : ℂ, κ ≠ 0 ∧ gridSlice G.H c * (gridSlice G.H c)ᴴ = κ • 1) :
    Nonempty (HiddenGroupForm G.H G.C) := by
  classical
  obtain ⟨X₀⟩ := ‹Nonempty M›
  have cl := G.exists_hiddenClosure comm unit
  choose mul hmul1 hmul2 using fun i j k => cl i j k X₀ X₀
  -- the law holds at every middle label
  have law : ∀ i X a j k, G.u i X a (mul i j k) = G.u i X a j * G.u i X a k := by
    intro i X a j k
    obtain ⟨b, h1, h2⟩ := cl i j k X X₀
    have hb : b = mul i j k := G.col_eq_of_H2 h2 (hmul2 i j k)
    rw [← hb, h1]
  -- the group axioms from the character table at `X₀`
  have group : ∀ i, (∀ j k l, mul i (mul i j k) l = mul i j (mul i k l)) ∧
      (∀ j k, mul i j k = mul i k j) ∧ (∀ j, mul i j i = j) ∧ (∀ j, ∃ k, mul i j k = i) := by
    intro i
    obtain ⟨mul', a1, a2, a3, a4, a5⟩ := exists_groupLaw_of_closedColumns (G.u i X₀) i
      (G.u_unit i X₀) (G.u_col i X₀) (G.u_orth i X₀)
      (fun j k => ⟨mul i j k, fun a => (law i X₀ a j k).symm⟩)
    have he : ∀ j k, mul' j k = mul i j k := fun j k =>
      col_injective (G.u_orth i X₀) (Fin.pos i) fun a => by rw [a5, law]
    refine ⟨fun j k l => ?_, fun j k => ?_, fun j => ?_, fun j => ?_⟩
    · rw [← he, ← he, ← he, ← he, a1]
    · rw [← he, ← he, a2]
    · rw [← he, a3]
    · obtain ⟨k, hk⟩ := a4 j; exact ⟨k, by rw [← he, hk]⟩
  have inv_compat : ∀ i j k, mul j i (mul i j k) = k := by
    intro i j k
    refine col_injective (G.u_orth j X₀) (Fin.pos i) fun a => ?_
    rw [law, ← hmul2 i j k a]
  -- the row permutations
  have perm : ∀ i X, ∃ σ : Equiv.Perm (Fin h), ∀ a j, G.u i X a j = G.u i X₀ (σ a) j := by
    intro i X
    exact exists_rowPerm_of_sameLaw (mul i) i (group i).1 (group i).2.1 (group i).2.2.1
      (group i).2.2.2 (G.u i X₀) (G.u i X) (G.u_unit i X₀) (G.u_orth i X₀) (G.u_orth i X)
      (law i X₀) (law i X) (G.u_col i X)
  choose σ hσ using perm
  exact ⟨
    { mul := mul, mul_assoc := fun i => (group i).1, mul_comm := fun i => (group i).2.1,
      mul_one := fun i => (group i).2.2.1, mul_inv := fun i => (group i).2.2.2,
      mul_inv_compat := inv_compat, U := fun i => G.u i X₀, U_one := fun i => G.u_col i X₀,
      U_mul := fun i a j k => law i X₀ a j k, U_orth := fun i => G.u_orth i X₀,
      U_unit := fun i => G.u_unit i X₀, σ := σ,
      hidden := fun i X a j Y b => by rw [G.form, hσ i X a j, hσ j Y b i] }⟩

end GaugedGrid

/-- The form of Lemma 32.3 on the colours `(i, X, a)`, before the sign
gauge. -/
structure HiddenGrid (h : ℕ) (M : Type) [Fintype M] [DecidableEq M] where
  H : Matrix (Fin h × M × Fin h) (Fin h × M × Fin h) ℂ
  C : Fin h → Fin h → Matrix M M ℂ
  u : Fin h → M → Matrix (Fin h) (Fin h) ℂ
  a0 : Fin h
  form : ∀ i X a j Y b, H (i, X, a) (j, Y, b) = C i j X Y * u i X a j * u j Y b i
  diag : ∀ v, H v v = 1
  C_unit : ∀ i j X Y, star (C i j X Y) * C i j X Y = 1
  C_colOrth : ∀ i X Y, ∑ X', star (C i i X' X) * C i i X' Y =
    if X = Y then (Fintype.card M : ℂ) else 0
  u_unit : ∀ i X a j, star (u i X a j) * u i X a j = 1
  u_row : ∀ i X j, u i X a0 j = 1
  u_orth : ∀ i X, u i X * (u i X)ᴴ = (h : ℂ) • 1

namespace HiddenGrid

variable (G : HiddenGrid h M)

/-- The sign gauge `g(i, X, a) := u_(iX)(a, i)`. -/
def gauge (v : Fin h × M × Fin h) : ℂ := G.u v.1 v.2.1 v.2.2 v.1

/-- The diagonal middle matrices of a hidden grid have unit diagonal. -/
theorem C_diag (i : Fin h) (X : M) : G.C i i X X = 1 := by
  have := G.diag (i, X, G.a0)
  rwa [G.form, G.u_row, mul_one, mul_one] at this

/-- Every gauge sign squares to one. -/
theorem gauge_sq (v : Fin h × M × Fin h) : G.gauge v * G.gauge v = 1 := by
  obtain ⟨i, X, a⟩ := v
  have := G.diag (i, X, a)
  rw [G.form, G.C_diag, one_mul] at this
  exact this

/-- Every gauge entry is `1` or `-1`. -/
theorem gauge_sign (v : Fin h × M × Fin h) : G.gauge v = 1 ∨ G.gauge v = -1 := by
  have h2 := G.gauge_sq v
  have : (G.gauge v - 1) * (G.gauge v + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp this with h0 | h0
  · left; linear_combination h0
  · right; linear_combination h0

/-- Every gauge entry is real. -/
theorem star_gauge (v : Fin h × M × Fin h) : star (G.gauge v) = G.gauge v := by
  rcases G.gauge_sign v with h0 | h0 <;> rw [h0] <;> simp

/-- The gauged core `g_A g_B H(A, B)`. -/
def gaugedH : Matrix (Fin h × M × Fin h) (Fin h × M × Fin h) ℂ :=
  fun A B => G.gauge A * G.gauge B * G.H A B

/-- **The sign gauge** of Lemma 35.5. -/
def signGauge : GaugedGrid h M where
  H := G.gaugedH
  C := G.C
  u := fun i X => Matrix.of fun a j => G.u i X a i * G.u i X a j
  a0 := G.a0
  form := fun i X a j Y b => by
    simp only [gaugedH, gauge, G.form, Matrix.of_apply]; ring
  C_unit := G.C_unit
  C_colOrth := G.C_colOrth
  u_unit := fun i X a j => by
    rw [Matrix.of_apply, star_mul]
    calc star (G.u i X a j) * star (G.u i X a i) * (G.u i X a i * G.u i X a j)
        = (star (G.u i X a i) * G.u i X a i) * (star (G.u i X a j) * G.u i X a j) := by ring
      _ = 1 := by rw [G.u_unit, G.u_unit, one_mul]
  u_row := fun i X j => by simp only [Matrix.of_apply, G.u_row, mul_one]
  u_col := fun i X a => by rw [Matrix.of_apply]; exact G.gauge_sq (i, X, a)
  u_orth := fun i X => by
    ext a b
    have e := congrFun (congrFun (G.u_orth i X) a) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at e
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hs : ∑ x, G.u i X a i * G.u i X a x * star (G.u i X b i * G.u i X b x) =
        G.u i X a i * star (G.u i X b i) * ∑ x, G.u i X a x * star (G.u i X b x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [star_mul]; ring
    rw [hs, e]
    split_ifs with hab
    · subst hab
      have := G.gauge_sq (i, X, a)
      have hs' := G.star_gauge (i, X, a)
      simp only [gauge] at this hs'
      rw [hs', this]; ring
    · simp

/-- The triangle slices do not see the sign gauge. -/
theorem gridSlice_gauge (c : Fin h × M × Fin h) : gridSlice G.gaugedH c = gridSlice G.H c := by
  ext A B
  simp only [gridSlice, gaugedH, star_mul, G.star_gauge]
  have hc := G.gauge_sq c
  have hA := G.gauge_sq A
  have hB := G.gauge_sq B
  linear_combination (star (G.H c A) * star (G.H A B) * G.H c B) *
    (G.gauge c * G.gauge c * (G.gauge A * G.gauge A) * hB + G.gauge c * G.gauge c * hA + hc)

/-- **Lemma 35.5**: the hidden law of a grid whose triangle slices commute
and are unitary up to a scalar. -/
theorem hiddenGroupForm [Nonempty M]
    (comm : ∀ c d, Commute (gridSlice G.H c) (gridSlice G.H d))
    (unit : ∀ c, ∃ κ : ℂ, κ ≠ 0 ∧ gridSlice G.H c * (gridSlice G.H c)ᴴ = κ • 1) :
    Nonempty (HiddenGroupForm G.gaugedH G.C) :=
  G.signGauge.hiddenGroupForm (fun c d => by
      change Commute (gridSlice G.gaugedH c) (gridSlice G.gaugedH d)
      rw [gridSlice_gauge, gridSlice_gauge]; exact comm c d)
    (fun c => by
      change ∃ κ : ℂ, κ ≠ 0 ∧ gridSlice G.gaugedH c * (gridSlice G.gaugedH c)ᴴ = κ • 1
      rw [gridSlice_gauge]; exact unit c)

end HiddenGrid

end SymPlGH.Hardness.Ordinary.Chart
