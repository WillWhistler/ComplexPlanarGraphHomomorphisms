module

public import SymPlGH.Hardness.Ordinary.Chart.CharacterTable

/-!
# The hidden law from commuting triangle slices: Steps 1–2

Lemma 35.5. The colours
are `(i, X, a)` with outer label `i`, middle label `X` and hidden label
`a`, and after the sign gauge the core is
`H((i, X, a), (j, Y, b)) = C_ij(X, Y) u_(iX)(a, j) u_(jY)(b, i)` with every
`u_(iX)` complex Hadamard with the row `a₀` and the column `i` of ones, and
`C_ii` with orthogonal columns (`GaugedGrid`).

The triangle slices (unnormalized) are
`U_c(A, B) = \bar H(c, A) \bar H(A, B) H(c, B)`. If they commute and are
unitary up to the order, then:

* Step 1: the average `D` of the slices at the controls `(k, Z, d)`,
  `d` running, has `D^* D = h³ N Π_k`, where `Π_k` is the block diagonal
  projection with blocks `\bar u_(iX)(a, k) u_(iX)(b, k)` (`avgSlice_gram`);
  every slice commutes with it.
* Step 2: comparing the two products of a slice with `Π_b` at the hidden
  rows `a₀` gives, for all `i, j, k, X, Y`, one `b` with
  (H1) `u_(iX;j) ∘ u_(iX;k) = u_(iX;b)` and
  (H2) `u_(jY;k) = u_(jY;i) ∘ u_(jY;b)` (`exists_hiddenClosure`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open scoped BigOperators Matrix

variable {h : ℕ} {M : Type} [Fintype M] [DecidableEq M]

/-- The core in the coordinates of the hidden law after the sign gauge
(Lemma 35.5, form of Lemma 32.3 with the column `i` of ones). -/
structure GaugedGrid (h : ℕ) (M : Type) [Fintype M] [DecidableEq M] where
  H : Matrix (Fin h × M × Fin h) (Fin h × M × Fin h) ℂ
  C : Fin h → Fin h → Matrix M M ℂ
  u : Fin h → M → Matrix (Fin h) (Fin h) ℂ
  a0 : Fin h
  form : ∀ i X a j Y b, H (i, X, a) (j, Y, b) = C i j X Y * u i X a j * u j Y b i
  C_unit : ∀ i j X Y, star (C i j X Y) * C i j X Y = 1
  C_colOrth : ∀ i X Y, ∑ X', star (C i i X' X) * C i i X' Y =
    if X = Y then (Fintype.card M : ℂ) else 0
  u_unit : ∀ i X a j, star (u i X a j) * u i X a j = 1
  u_row : ∀ i X j, u i X a0 j = 1
  u_col : ∀ i X a, u i X a i = 1
  u_orth : ∀ i X, u i X * (u i X)ᴴ = (h : ℂ) • 1

/-- The unnormalized triangle slice `U_c(A, B) = \bar H(c, A) \bar H(A, B) H(c, B)`. -/
def gridSlice {V : Type} (H : Matrix V V ℂ) (c : V) : Matrix V V ℂ :=
  fun A B => star (H c A) * star (H A B) * H c B

namespace GaugedGrid

variable (G : GaugedGrid h M)

/-- The columns of each hidden table are orthogonal with squared norm `h`. -/
theorem u_colOrth (i : Fin h) (X : M) (j k : Fin h) :
    ∑ d, star (G.u i X d j) * G.u i X d k = if j = k then (h : ℂ) else 0 := by
  have hh : 0 < h := Fin.pos j
  have e := congrFun (congrFun (conjTranspose_mul_of_hadamard (G.u_orth i X) hh) j) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at e
  rw [e]; split_ifs <;> simp

/-- The phase of the averaged slice. -/
def avgPhase (k : Fin h) (Z : M) (i : Fin h) (X Y : M) : ℂ :=
  star (G.C k i Z X) * star (G.C i i X Y) * G.C k i Z Y

/-- The average of the slices at the controls `(k, Z, d)`. -/
def avgSlice (k : Fin h) (Z : M) : Matrix (Fin h × M × Fin h) (Fin h × M × Fin h) ℂ :=
  ∑ d, gridSlice G.H (k, Z, d)

/-- The grid slice at `(k, Z, d)`, `(i, X, a)`, `(j, Y, b)` is the product of three middle-matrix
    entries, `conj (C k i Z X) conj (C i j X Y) C k j Z Y`, and six hidden-table entries. -/
theorem gridSlice_apply (k : Fin h) (Z : M) (d i : Fin h) (X : M) (a j : Fin h) (Y : M)
    (b : Fin h) :
    gridSlice G.H (k, Z, d) (i, X, a) (j, Y, b) =
      (star (G.C k i Z X) * star (G.C i j X Y) * G.C k j Z Y) *
        (star (G.u k Z d i) * G.u k Z d j) *
        (star (G.u i X a k) * star (G.u i X a j)) * (G.u j Y b k * star (G.u j Y b i)) := by
  simp only [gridSlice, G.form, star_mul]
  ring

/-- The averaged slice at `(i, X, a)`, `(j, Y, b)` is `h · avgPhase k Z i X Y · conj (u i X a k) ·
    u i Y b k` when `i = j`, and zero otherwise. -/
theorem avgSlice_apply (k : Fin h) (Z : M) (i : Fin h) (X : M) (a j : Fin h) (Y : M)
    (b : Fin h) :
    G.avgSlice k Z (i, X, a) (j, Y, b) =
      if i = j then (h : ℂ) * G.avgPhase k Z i X Y * star (G.u i X a k) * G.u i Y b k else 0 := by
  simp only [avgSlice, Matrix.sum_apply, gridSlice_apply]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, G.u_colOrth]
  split_ifs with hij
  · subst hij
    simp only [G.u_col, star_one, mul_one, avgPhase]
    ring
  · simp

/-- **Step 1**: `D^* D` is `h³ N` times the block diagonal projection of the
hidden columns `k`. -/
theorem avgSlice_gram (k : Fin h) (Z : M) (i : Fin h) (X : M) (a j : Fin h) (Y : M) (b : Fin h) :
    ((G.avgSlice k Z)ᴴ * G.avgSlice k Z) (i, X, a) (j, Y, b) =
      if i = j then (if X = Y then
        (h : ℂ) ^ 3 * Fintype.card M * (star (G.u i X a k) * G.u i X b k) else 0) else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, avgSlice_apply]
  -- only the outer label `i` survives
  have hrow : ∀ i' : Fin h, (∑ X' : M, ∑ a' : Fin h,
      star (if i' = i then (h : ℂ) * G.avgPhase k Z i' X' X * star (G.u i' X' a' k) * G.u i' X a k
        else 0) *
      (if i' = j then (h : ℂ) * G.avgPhase k Z i' X' Y * star (G.u i' X' a' k) * G.u i' Y b k
        else 0)) = if i' = i then (if i' = j then
          (h : ℂ) ^ 3 * (∑ X', star (G.avgPhase k Z i X' X) * G.avgPhase k Z i X' Y) *
            (star (G.u i X a k) * G.u i Y b k) else 0) else 0 := by
    intro i'
    by_cases h1 : i' = i
    · by_cases h2 : i' = j
      · subst h1; subst h2
        simp only [ite_true]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun X' _ => ?_
        have hs : ∑ a' : Fin h, star ((h : ℂ) * G.avgPhase k Z i' X' X * star (G.u i' X' a' k) *
            G.u i' X a k) * ((h : ℂ) * G.avgPhase k Z i' X' Y * star (G.u i' X' a' k) *
            G.u i' Y b k) = ∑ a' : Fin h, (h : ℂ) ^ 2 * (star (G.avgPhase k Z i' X' X) *
            G.avgPhase k Z i' X' Y) * (star (G.u i' X a k) * G.u i' Y b k) *
            (star (G.u i' X' a' k) * G.u i' X' a' k) := by
          refine Finset.sum_congr rfl fun a' _ => ?_
          simp only [star_mul, star_star, star_natCast]
          ring
        rw [hs]
        simp only [G.u_unit, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      · simp [h2]
    · simp [h1]
  simp_rw [hrow]
  rw [Finset.sum_ite_eq' Finset.univ i]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    -- the sum over the middle labels
    have hsum : ∑ X', star (G.avgPhase k Z i X' X) * G.avgPhase k Z i X' Y =
        star (G.C k i Z X) * G.C k i Z Y * ∑ X', star (G.C i i X' Y) * G.C i i X' X := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun X' _ => ?_
      simp only [avgPhase, star_mul, star_star]
      have := G.C_unit k i Z X'
      linear_combination (G.C i i X' X * star (G.C i i X' Y) * star (G.C k i Z X) *
        G.C k i Z Y) * this
    rw [hsum, G.C_colOrth]
    by_cases hXY : X = Y
    · subst hXY
      simp only [ite_true]
      have := G.C_unit k i Z X
      rw [this]
      simp only [Finset.mem_univ, ite_true]
      ring
    · simp [Ne.symm hXY, hXY]
  · simp [hij]

end GaugedGrid

/-- A matrix commuting with a scaled unitary commutes with its adjoint's
partner: if `U D = D U` and `U U^* = κ I`, `κ ≠ 0`, then `U D^* = D^* U`. -/
theorem commute_conjTranspose_of_scaledUnitary {V : Type} [Fintype V] [DecidableEq V]
    {U D : Matrix V V ℂ} {κ : ℂ} (hκ : κ ≠ 0) (hU : U * Uᴴ = κ • 1) (hc : Commute U D) :
    Commute U Dᴴ := by
  have hU' : Uᴴ * U = κ • 1 := by
    have h1 : U * (κ⁻¹ • Uᴴ) = 1 := by
      rw [Matrix.mul_smul, hU, smul_smul, inv_mul_cancel₀ hκ, one_smul]
    have h2 := mul_eq_one_comm.mp h1
    rw [Matrix.smul_mul] at h2
    calc Uᴴ * U = κ • (κ⁻¹ • (Uᴴ * U)) := by rw [smul_smul, mul_inv_cancel₀ hκ, one_smul]
      _ = κ • 1 := by rw [h2]
  have hc' : Dᴴ * Uᴴ = Uᴴ * Dᴴ := by
    have := congrArg Matrix.conjTranspose hc.eq
    simpa only [Matrix.conjTranspose_mul] using this
  have key : κ • (U * Dᴴ) = κ • (Dᴴ * U) := by
    calc κ • (U * Dᴴ) = U * Dᴴ * (Uᴴ * U) := by rw [hU', Matrix.mul_smul, Matrix.mul_one]
      _ = U * (Dᴴ * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = U * (Uᴴ * Dᴴ) * U := by rw [hc']
      _ = (U * Uᴴ) * Dᴴ * U := by simp only [Matrix.mul_assoc]
      _ = κ • (Dᴴ * U) := by rw [hU, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  exact smul_right_injective _ hκ key

namespace GaugedGrid

variable (G : GaugedGrid h M)

/-- Left multiplication of `T` by the averaged Gram matrix has entry at `(i, X, a)`, `B` equal to
    the sum over `a''` of `h ^ 3 |M| conj (u i X a k) u i X a'' k · T (i, X, a'') B`. -/
theorem gram_mul_apply (k : Fin h) (Z : M) (i : Fin h) (X : M) (a : Fin h)
    (T : Matrix (Fin h × M × Fin h) (Fin h × M × Fin h) ℂ) (B : Fin h × M × Fin h) :
    (((G.avgSlice k Z)ᴴ * G.avgSlice k Z) * T) (i, X, a) B =
      ∑ a'', (h : ℂ) ^ 3 * Fintype.card M * (star (G.u i X a k) * G.u i X a'' k) *
        T (i, X, a'') B := by
  set P := (G.avgSlice k Z)ᴴ * G.avgSlice k Z with hPdef
  have hP := G.avgSlice_gram k Z
  rw [← hPdef] at hP
  clear_value P
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, hP, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single X (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

/-- Right multiplication of `T` by the averaged Gram matrix has entry at `A`, `(j, Y, b)` equal to
    the sum over `b''` of `T A (j, Y, b'') · h ^ 3 |M| conj (u j Y b'' k) u j Y b k`. -/
theorem mul_gram_apply (k : Fin h) (Z : M) (j : Fin h) (Y : M) (b : Fin h)
    (T : Matrix (Fin h × M × Fin h) (Fin h × M × Fin h) ℂ) (A : Fin h × M × Fin h) :
    (T * ((G.avgSlice k Z)ᴴ * G.avgSlice k Z)) A (j, Y, b) =
      ∑ b'', T A (j, Y, b'') *
        ((h : ℂ) ^ 3 * Fintype.card M * (star (G.u j Y b'' k) * G.u j Y b k)) := by
  set P := (G.avgSlice k Z)ᴴ * G.avgSlice k Z with hPdef
  have hP := G.avgSlice_gram k Z
  rw [← hPdef] at hP
  clear_value P
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, hP, mul_ite, mul_zero]
  rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single Y (fun x _ hx => by simp [hx]) (by simp)]
  simp

/-- **Lemma 35.5**: if the triangle slices commute and are
unitary up to a scalar, then for all `i, j, k, X, Y` one hidden column `b`
satisfies (H1) `u_(iX;j) ∘ u_(iX;k) = u_(iX;b)` and (H2)
`u_(jY;k) = u_(jY;i) ∘ u_(jY;b)`. -/
theorem exists_hiddenClosure (comm : ∀ c d, Commute (gridSlice G.H c) (gridSlice G.H d))
    (unit : ∀ c, ∃ κ : ℂ, κ ≠ 0 ∧ gridSlice G.H c * (gridSlice G.H c)ᴴ = κ • 1)
    (i j k : Fin h) (X Y : M) :
    ∃ b, (∀ a, G.u i X a j * G.u i X a k = G.u i X a b) ∧
      (∀ b', G.u j Y b' k = G.u j Y b' i * G.u j Y b' b) := by
  -- the slice at the control `(k, X, a₀)` and the projections `Π_b` at the middle `X`
  set c : Fin h × M × Fin h := (k, X, G.a0)
  have hP : ∀ b, Commute (gridSlice G.H c) ((G.avgSlice b X)ᴴ * G.avgSlice b X) := by
    intro b
    obtain ⟨κ, hκ, hU⟩ := unit c
    have hD : Commute (gridSlice G.H c) (G.avgSlice b X) :=
      Commute.sum_right _ _ _ fun d _ => comm c (b, X, d)
    exact (commute_conjTranspose_of_scaledUnitary hκ hU hD).mul_right hD
  -- the slice entries between the fibres `(i, X)` and `(j, Y)`
  set κ := (star (G.C k i X X) * star (G.C i j X Y) * G.C k j X Y) *
    (star (G.u k X G.a0 i) * G.u k X G.a0 j) with hκdef
  have hκ : κ ≠ 0 := by
    intro h0
    have hu1 : star (G.u k X G.a0 i) * G.u k X G.a0 j = 1 := by rw [G.u_row, G.u_row]; simp
    rw [hκdef, hu1, mul_one] at h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · have := G.C_unit k i X X; rw [h2, zero_mul] at this; exact zero_ne_one this
      · have := G.C_unit i j X Y; rw [h2, zero_mul] at this; exact zero_ne_one this
    · have := G.C_unit k j X Y; rw [h1, mul_zero] at this; exact zero_ne_one this
  set v : Fin h → ℂ := fun a => star (G.u i X a k) * star (G.u i X a j)
  set w : Fin h → ℂ := fun b => G.u j Y b k * star (G.u j Y b i)
  have hU : ∀ a b, gridSlice G.H c (i, X, a) (j, Y, b) = κ * v a * w b := by
    intro a b
    rw [gridSlice_apply]
  set K : ℂ := (h : ℂ) ^ 3 * Fintype.card M
  have hK : K ≠ 0 := by
    have hh : 0 < h := Fin.pos i
    have hM : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨X⟩
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hh.ne')) (by exact_mod_cast hM.ne')
  -- the commutation, entrywise
  have hcomm : ∀ b a b', star (G.u i X a b) * (∑ a'', G.u i X a'' b * v a'') * w b' =
      v a * (∑ b'', w b'' * star (G.u j Y b'' b)) * G.u j Y b' b := by
    intro b a b'
    have e := congrFun (congrFun (hP b).eq (i, X, a)) (j, Y, b')
    rw [mul_gram_apply, gram_mul_apply] at e
    simp only [hU] at e
    have e' : K * κ * (v a * (∑ b'', w b'' * star (G.u j Y b'' b)) * G.u j Y b' b) =
        K * κ * (star (G.u i X a b) * (∑ a'', G.u i X a'' b * v a'') * w b') := by
      calc K * κ * (v a * (∑ b'', w b'' * star (G.u j Y b'' b)) * G.u j Y b' b)
          = ∑ b'', κ * v a * w b'' * (K * (star (G.u j Y b'' b) * G.u j Y b' b)) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b'' _ => ?_
            ring
        _ = ∑ a'', K * (star (G.u i X a b) * G.u i X a'' b) * (κ * v a'' * w b') := e
        _ = _ := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a'' _ => ?_
            ring
    exact (mul_left_cancel₀ (mul_ne_zero hK hκ) e').symm
  -- a column `b` with a nonzero coefficient
  have hv0 : v G.a0 = 1 := by simp [v, G.u_row]
  have hw0 : w G.a0 = 1 := by simp [w, G.u_row]
  obtain ⟨b, hb⟩ : ∃ b, (∑ a'', G.u i X a'' b * v a'') ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum : ∑ b, (∑ a'', G.u i X a'' b * v a'') * star (G.u i X G.a0 b) = (h : ℂ) * v G.a0 := by
      have hrow : ∀ a'', ∑ b, G.u i X a'' b * star (G.u i X G.a0 b) =
          if a'' = G.a0 then (h : ℂ) else 0 := by
        intro a''
        have := congrFun (congrFun (G.u_orth i X) a'') G.a0
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul] at this
        rw [this]; split_ifs <;> simp
      calc ∑ b, (∑ a'', G.u i X a'' b * v a'') * star (G.u i X G.a0 b)
          = ∑ a'', v a'' * ∑ b, G.u i X a'' b * star (G.u i X G.a0 b) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun b _ => ?_
            ring
        _ = (h : ℂ) * v G.a0 := by
            simp only [hrow, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            ring
    simp only [hall, zero_mul, Finset.sum_const_zero] at hsum
    rw [hv0, mul_one] at hsum
    exact (by exact_mod_cast (Fin.pos i).ne' : (h : ℂ) ≠ 0) hsum.symm
  have hab : (∑ a'', G.u i X a'' b * v a'') = ∑ b'', w b'' * star (G.u j Y b'' b) := by
    have := hcomm b G.a0 G.a0
    rwa [G.u_row, star_one, one_mul, hw0, mul_one, hv0, one_mul, G.u_row, mul_one] at this
  refine ⟨b, fun a => ?_, fun b' => ?_⟩
  · have e := hcomm b a G.a0
    rw [hw0, mul_one, G.u_row, mul_one, ← hab] at e
    have e2 : star (G.u i X a b) = v a := mul_right_cancel₀ hb e
    have e3 := congrArg star e2
    simp only [star_star, v, star_mul] at e3
    rw [e3]
  · have e := hcomm b G.a0 b'
    rw [G.u_row, star_one, one_mul, hv0, one_mul, hab] at e
    have e2 : w b' = G.u j Y b' b := mul_left_cancel₀ (hab ▸ hb) e
    simp only [w] at e2
    have hu := G.u_unit j Y b' i
    calc G.u j Y b' k = G.u j Y b' k * (star (G.u j Y b' i) * G.u j Y b' i) := by rw [hu, mul_one]
      _ = (G.u j Y b' k * star (G.u j Y b' i)) * G.u j Y b' i := by ring
      _ = G.u j Y b' i * G.u j Y b' b := by rw [e2]; ring

end GaugedGrid

end SymPlGH.Hardness.Ordinary.Chart
