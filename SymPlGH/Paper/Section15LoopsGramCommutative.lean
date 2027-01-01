module

public import SymPlGH.Paper.Section15LoopsProjectionShore

@[expose] public section

/-!
# Section 15.12, Lemma 15.66: the Gram implication on matrices supported by a projection

Let `P` be an orthogonal projection on a finite-dimensional space, `m` a product on its range (`m (P ⊗ P) = m = P m`)
with a two-sided unit `u` (`m (u ⊗ 1) = P = m (1 ⊗ u)`), associative, and `m χ` a second product supported by `P`
with the same two-sided unit. Let `L = P L P` be a nonzero matrix that is central for `m`,
`L m = m (P ⊗ L) = m (L ⊗ P)`, and that does not see the passage, `L m χ = L m`. Put `A = m*`, the cup `w = A u`,
`B x = Σ w₁ ⊗ m χ (w₂ ⊗ x)`, `B₀ x = Σ w₁ ⊗ m (w₂ ⊗ x)`, `V = m B` and `H = (V ⊗ P) A`. If the Grams of `A`, `B`,
`B₀` and `H` have their positive powers on finitely many rays, then `m χ = m`.

The proof normalises `m m* = P`, then proves `B* B = B₀* B₀ = H* H = P` by the Gram rule (the scalars are fixed by
the unit and by `L`), then `L V = L V* = L`, `B = A V` from the vanishing Gram of `((B - A V) ⊗ P) A`, hence `V = P`,
`A = B = B₀`, and cancels the cup by the snake identity.

* `gramCup`, `gramBend`, `gramH`: the cup `w`, the maps `B`, `B₀` and the map `H`.
* `gram_commutative`: **Lemma 15.66, the Gram implication**.
* `gram_commutative_passage`: the same for `m χ`.
* `gram_commutative_bankMap`: the same on a string, with realisable Grams.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section GramCommutative

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The cup `w = m* u`. -/
def gramCup (m : Matrix n (n × n) ℂ) (u : n → ℂ) : n × n → ℂ := mᴴ *ᵥ u

/-- The bent product `x ↦ Σ w₁ ⊗ M (w₂ ⊗ x)`. -/
def gramBend (w : n × n → ℂ) (M : Matrix n (n × n) ℂ) : Matrix (n × n) n ℂ :=
  fun p y => ∑ a, w (p.1, a) * M p.2 (a, y)

/-- The map `H = (V ⊗ P) m*` with `V = m B`, `B` the bent product of `M`. -/
def gramH (P : Matrix n n ℂ) (m M : Matrix n (n × n) ℂ) (u : n → ℂ) : Matrix (n × n) n ℂ :=
  ((m * gramBend (gramCup m u) M) ⊗ₖ P) * mᴴ

/-- The unit row `u* ⊗ P`. -/
def gramRow (u : n → ℂ) (P : Matrix n n ℂ) : Matrix n (n × n) ℂ :=
  fun k p => star (u p.1) * P k p.2

theorem gramCup_apply (m : Matrix n (n × n) ℂ) (u : n → ℂ) (p : n × n) :
    gramCup m u p = ∑ o, star (m o p) * u o := by
  simp [gramCup, mulVec, dotProduct, conjTranspose_apply]

theorem gram_herm_apply {P : Matrix n n ℂ} (hP : Pᴴ = P) (i j : n) : star (P i j) = P j i := by
  rw [← conjTranspose_apply, hP]

theorem gram_one_kron_sum (Q : Matrix n n ℂ) (a k : n) (f : n → n → ℂ) :
    ∑ x, ∑ l, ((1 : Matrix n n ℂ) ⊗ₖ Q) (a, k) (x, l) * f x l = ∑ l, Q k l * f a l := by
  rw [Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun l _ => by
    rw [kronecker_apply, Matrix.one_apply_ne (Ne.symm hx), zero_mul, zero_mul]) (by simp)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [kronecker_apply, Matrix.one_apply_eq, one_mul]

theorem gram_mul_kron_one_apply {K : Type} (M : Matrix K (n × n) ℂ) (Q : Matrix n n ℂ) (o : K) (l y : n) :
    (M * (Q ⊗ₖ (1 : Matrix n n ℂ))) o (l, y) = ∑ k, M o (k, y) * Q k l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single y (fun b _ hb => by rw [kronecker_apply, Matrix.one_apply_ne hb, mul_zero, mul_zero])
    (by simp), kronecker_apply, Matrix.one_apply_eq, mul_one]

theorem gram_mul_one_kron_apply {K : Type} (M : Matrix K (n × n) ℂ) (Q : Matrix n n ℂ) (o : K) (x l : n) :
    (M * ((1 : Matrix n n ℂ) ⊗ₖ Q)) o (x, l) = ∑ k, M o (x, k) * Q k l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x (fun a _ ha => Finset.sum_eq_zero fun k _ => by
    rw [kronecker_apply, Matrix.one_apply_ne ha, zero_mul, mul_zero]) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [kronecker_apply, Matrix.one_apply_eq, one_mul]

theorem gram_supp_left {M : Matrix n (n × n) ℂ} {P : Matrix n n ℂ} (hP : P * P = P) (hM : M * (P ⊗ₖ P) = M) :
    M * (P ⊗ₖ (1 : Matrix n n ℂ)) = M := by
  conv_lhs => rw [← hM]
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, hP, Matrix.mul_one, hM]

theorem gram_supp_right {M : Matrix n (n × n) ℂ} {P : Matrix n n ℂ} (hP : P * P = P) (hM : M * (P ⊗ₖ P) = M) :
    M * ((1 : Matrix n n ℂ) ⊗ₖ P) = M := by
  conv_lhs => rw [← hM]
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, hP, Matrix.mul_one, hM]

theorem gram_supp_left_apply {M : Matrix n (n × n) ℂ} {P : Matrix n n ℂ} (hP : P * P = P)
    (hM : M * (P ⊗ₖ P) = M) (o l y : n) : ∑ k, M o (k, y) * P k l = M o (l, y) := by
  rw [← gram_mul_kron_one_apply, gram_supp_left hP hM]

theorem gram_supp_right_apply {M : Matrix n (n × n) ℂ} {P : Matrix n n ℂ} (hP : P * P = P)
    (hM : M * (P ⊗ₖ P) = M) (o x l : n) : ∑ k, M o (x, k) * P k l = M o (x, l) := by
  rw [← gram_mul_one_kron_apply, gram_supp_right hP hM]

theorem gram_sub_kron {K K' : Type} (X Y : Matrix K K' ℂ) (Z : Matrix n n ℂ) :
    (X - Y) ⊗ₖ Z = X ⊗ₖ Z - Y ⊗ₖ Z := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp [kronecker_apply, sub_mul]

/-- `Σ_i conj(u_i) w(i,a) = u_a`. -/
theorem gramCup_contract_left {P : Matrix n n ℂ} {m : Matrix n (n × n) ℂ} {u : n → ℂ} (hPh : Pᴴ = P)
    (hPu : P *ᵥ u = u) (hml : ∀ o y, ∑ k, m o (k, y) * u k = P o y) (a : n) :
    ∑ i, star (u i) * gramCup m u (i, a) = u a := by
  simp only [gramCup_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ o, ∑ i, star (u i) * (star (m o (i, a)) * u o) = ∑ o, star (∑ i, m o (i, a) * u i) * u o := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul']
        ring
    _ = ∑ o, P a o * u o := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [hml, gram_herm_apply hPh]
    _ = u a := by
        have := congrFun hPu a
        simpa [mulVec, dotProduct] using this

/-- `Σ_a w(i,a) P_{j a} = w(i,j)`. -/
theorem gramCup_proj_right {P : Matrix n n ℂ} {m : Matrix n (n × n) ℂ} {u : n → ℂ} (hP : IsOrthProjection P)
    (hmP : m * (P ⊗ₖ P) = m) (i j : n) : ∑ a, gramCup m u (i, a) * P j a = gramCup m u (i, j) := by
  simp only [gramCup_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  have e := gram_supp_right_apply hP.idempotent hmP o i j
  calc ∑ a, star (m o (i, a)) * u o * P j a = star (∑ a, m o (i, a) * P a j) * u o := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [star_mul', gram_herm_apply hP.hermitian]
        ring
    _ = _ := by rw [e]

/-- `(u* ⊗ P) m* = P`. -/
theorem gramRow_mul_adj {P : Matrix n n ℂ} {m : Matrix n (n × n) ℂ} {u : n → ℂ} (hP : IsOrthProjection P)
    (hml : ∀ o y, ∑ k, m o (k, y) * u k = P o y) : gramRow u P * mᴴ = P := by
  ext k l
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, gramRow, conjTranspose_apply]
  rw [Finset.sum_comm]
  calc ∑ j, ∑ i, star (u i) * P k j * star (m l (i, j)) = ∑ j, P k j * star (∑ i, m l (i, j) * u i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul']
        ring
    _ = ∑ j, P k j * P j l := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hml, gram_herm_apply hP.hermitian]
    _ = P k l := by
        rw [← Matrix.mul_apply, hP.idempotent]

/-- `(u* ⊗ P) B = P` for the bent product of a product with left unit `u`. -/
theorem gramRow_mul_bend {P : Matrix n n ℂ} {m M : Matrix n (n × n) ℂ} {u : n → ℂ} (hP : IsOrthProjection P)
    (hPu : P *ᵥ u = u) (hml : ∀ o y, ∑ k, m o (k, y) * u k = P o y)
    (hMl : ∀ o y, ∑ k, M o (k, y) * u k = P o y) : gramRow u P * gramBend (gramCup m u) M = P := by
  ext k y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, gramRow, gramBend]
  rw [Finset.sum_comm]
  calc ∑ j, ∑ i, star (u i) * P k j * ∑ a, gramCup m u (i, a) * M j (a, y)
      = ∑ j, P k j * ∑ a, (∑ i, star (u i) * gramCup m u (i, a)) * M j (a, y) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ j, P k j * P j y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [gramCup_contract_left hP.hermitian hPu hml]
        rw [← hMl j y]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ = P k y := by
        rw [← Matrix.mul_apply, hP.idempotent]

/-- `B P = B` for a product supported by `P`. -/
theorem gramBend_mul_proj {P : Matrix n n ℂ} {M : Matrix n (n × n) ℂ} (w : n × n → ℂ) (hP : P * P = P)
    (hM : M * (P ⊗ₖ P) = M) : gramBend w M * P = gramBend w M := by
  ext ⟨i, j⟩ y
  simp only [Matrix.mul_apply, gramBend, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← gram_supp_right_apply hP hM j a y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- `B u = w` for the bent product of a product with right unit `u`. -/
theorem gramBend_mulVec_unit {P : Matrix n n ℂ} {m M : Matrix n (n × n) ℂ} {u : n → ℂ} (hP : IsOrthProjection P)
    (hmP : m * (P ⊗ₖ P) = m) (hMr : ∀ o x, ∑ k, M o (x, k) * u k = P o x) :
    gramBend (gramCup m u) M *ᵥ u = gramCup m u := by
  funext ⟨i, j⟩
  simp only [mulVec, dotProduct, gramBend, Finset.sum_mul]
  rw [Finset.sum_comm, ← gramCup_proj_right (u := u) hP hmP i j]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hMr j a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- `m B₀ = P`: associativity and the cup. -/
theorem gram_mul_bend_self {P : Matrix n n ℂ} {m : Matrix n (n × n) ℂ} {u : n → ℂ}
    (hml : ∀ o y, ∑ k, m o (k, y) * u k = P o y)
    (hassoc : ∀ o x y z, ∑ k, m o (k, z) * m k (x, y) = ∑ k, m o (x, k) * m k (y, z))
    (hmw : m *ᵥ gramCup m u = u) : m * gramBend (gramCup m u) m = P := by
  ext o y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, gramBend]
  have hw : ∀ k, ∑ i, ∑ a, m k (i, a) * gramCup m u (i, a) = u k := fun k => by
    have := congrFun hmw k
    simpa [mulVec, dotProduct, Fintype.sum_prod_type] using this
  calc ∑ i, ∑ j, m o (i, j) * ∑ a, gramCup m u (i, a) * m j (a, y)
      = ∑ i, ∑ a, gramCup m u (i, a) * ∑ j, m o (i, j) * m j (a, y) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, ∑ a, gramCup m u (i, a) * ∑ k, m o (k, y) * m k (i, a) := by
        simp only [hassoc]
    _ = ∑ k, m o (k, y) * ∑ i, ∑ a, m k (i, a) * gramCup m u (i, a) := by
        simp only [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = P o y := by
        simp only [hw]
        exact hml o y

/-- `(1 ⊗ L) B = bend (L M)`. -/
theorem gram_one_kron_mul_bend (w : n × n → ℂ) (L : Matrix n n ℂ) (M : Matrix n (n × n) ℂ) :
    ((1 : Matrix n n ℂ) ⊗ₖ L) * gramBend w M = gramBend w (L * M) := by
  ext ⟨i, j⟩ y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, gram_one_kron_sum L i j (fun x l => gramBend w M (x, l) y)]
  simp only [gramBend, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `(u* ⊗ P)(X ⊗ P) = u* ⊗ P` when `X* u = u`. -/
theorem gramRow_mul_kron {P X : Matrix n n ℂ} {u : n → ℂ} (hP : P * P = P) (hXu : Xᴴ *ᵥ u = u) :
    gramRow u P * (X ⊗ₖ P) = gramRow u P := by
  ext k ⟨a, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, gramRow, kronecker_apply]
  have h1 : ∑ i, star (u i) * X i a = star (u a) := by
    have := congrArg star (congrFun hXu a)
    simpa [mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', mul_comm] using this
  have h2 : ∑ j, P k j * P j b = P k b := by rw [← Matrix.mul_apply, hP]
  calc ∑ i, ∑ j, star (u i) * P k j * (X i a * P j b) = (∑ i, star (u i) * X i a) * ∑ j, P k j * P j b := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = _ := by rw [h1, h2]

/-- Contracting the last output of `(D ⊗ P) m*` with `u*` gives `D P`. -/
theorem gram_contract_last {K : Type} [Fintype K] {P : Matrix n n ℂ} {m : Matrix n (n × n) ℂ} {u : n → ℂ}
    (hP : IsOrthProjection P) (hPu : P *ᵥ u = u) (hmr : ∀ o x, ∑ k, m o (x, k) * u k = P o x)
    (D : Matrix K n ℂ) (p : K) (y : n) :
    ∑ k, star (u k) * ((D ⊗ₖ P) * mᴴ) (p, k) y = (D * P) p y := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, conjTranspose_apply]
  have hu : ∀ b, ∑ k, star (u k) * P k b = star (u b) := fun b => by
    have := congrArg star (congrFun hPu b)
    simp only [mulVec, dotProduct, star_sum, star_mul'] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gram_herm_apply hP.hermitian, mul_comm]
  calc ∑ k, star (u k) * ∑ a, ∑ b, D p a * P k b * star (m y (a, b))
      = ∑ a, ∑ b, D p a * (∑ k, star (u k) * P k b) * star (m y (a, b)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ∑ a, D p a * star (∑ b, m y (a, b) * u b) := by
        simp only [hu, star_sum, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = ∑ a, D p a * P a y := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hmr, gram_herm_apply hP.hermitian]

/-- `B₀ = bend m` is cancelled: if the bent products of `M` and of `m` agree and `m* = bend m`, then `M = m`. -/
theorem gramBend_cancel {P : Matrix n n ℂ} {m M : Matrix n (n × n) ℂ} {u : n → ℂ} (hP : IsOrthProjection P)
    (hmP : m * (P ⊗ₖ P) = m) (hMP : M * (P ⊗ₖ P) = M) (hmr : ∀ o x, ∑ k, m o (x, k) * u k = P o x)
    (hA : mᴴ = gramBend (gramCup m u) m) (hB : gramBend (gramCup m u) M = gramBend (gramCup m u) m) : M = m := by
  set w := gramCup m u with hw
  -- the snake identity `W C = P`
  have hWC : ∀ i y, ∑ a, w (i, a) * star (w (a, y)) = P i y := by
    intro i y
    have e : ∀ j, star (m y (i, j)) = ∑ a, w (i, a) * m j (a, y) := fun j => by
      have := congrFun (congrFun hA (i, j)) y
      simpa [conjTranspose_apply, gramBend] using this
    have h1 : ∑ j, star (u j) * star (m y (i, j)) = P i y := by
      rw [← gram_herm_apply hP.hermitian, ← hmr y i, star_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', mul_comm]
    rw [← h1]
    simp only [e, Finset.mul_sum, hw, gramCup_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hCW : ∀ k a, ∑ i, star (w (k, i)) * w (i, a) = P a k := fun k a => by
    have := congrArg star (hWC k a)
    rw [gram_herm_apply hP.hermitian, star_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul', star_star, mul_comm]
  ext j ⟨k, x⟩
  have hz : ∀ i, ∑ a, w (i, a) * (M j (a, x) - m j (a, x)) = 0 := fun i => by
    have := congrFun (congrFun hB (i, j)) x
    simp only [gramBend] at this
    simp only [mul_sub, Finset.sum_sub_distrib, this, sub_self]
  have h0 : ∑ i, star (w (k, i)) * ∑ a, w (i, a) * (M j (a, x) - m j (a, x)) = 0 := by simp [hz]
  have h2 : ∑ i, star (w (k, i)) * ∑ a, w (i, a) * (M j (a, x) - m j (a, x)) =
      ∑ a, (M j (a, x) - m j (a, x)) * P a k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hCW k a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h2] at h0
  simp only [sub_mul, Finset.sum_sub_distrib, gram_supp_left_apply hP.idempotent hMP,
    gram_supp_left_apply hP.idempotent hmP] at h0
  exact sub_eq_zero.mp h0

/-- The Gram rule on matrices supported by `P`: `U A = P`, `A P = A`, `P ≠ 0` and a Gram of finite type give
`A* A = t P` with `t > 0`. -/
theorem gram_scalar_proj {K : Type} [Fintype K] [DecidableEq K] {A : Matrix K n ℂ} {U : Matrix n K ℂ}
    {P : Matrix n n ℂ} (hP : IsOrthProjection P) (hUA : U * A = P) (hAP : A * P = A) (hP0 : P ≠ 0)
    (fA : FinitePowerRays (Aᴴ * A)) : ∃ t : ℝ, 0 < t ∧ Aᴴ * A = (t : ℂ) • P := by
  have hA : A ≠ 0 := by
    rintro rfl
    rw [Matrix.mul_zero] at hUA
    exact hP0 hUA.symm
  obtain ⟨c, hc, -, -, -, -, -, -, triple⟩ := gram_rule hA fA
  refine ⟨c, hc, ?_⟩
  have hPA : P * Aᴴ = Aᴴ := by
    rw [← hP.hermitian, ← conjTranspose_mul, hAP]
  have e := congrArg (fun X => U * X) triple
  simp only [Matrix.mul_smul] at e
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUA, hPA] at e
  exact e

theorem gram_real_eq_one {K K' : Type} {X : Matrix K K' ℂ} {t : ℝ} (h : (t : ℂ) • X = X) (hX : X ≠ 0) :
    (t : ℂ) = 1 := by
  by_contra ht
  apply hX
  have e : ((t : ℂ) - 1) • X = 0 := by rw [sub_smul, h, one_smul, sub_self]
  exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ht)

theorem gram_scalar_one_of_vec {K : Type} [Fintype K] {A B : Matrix K n ℂ} {P : Matrix n n ℂ} {t : ℝ}
    {u : n → ℂ} (hA : Aᴴ * A = P) (hB : Bᴴ * B = (t : ℂ) • P) (hBu : B *ᵥ u = A *ᵥ u) (hPu : P *ᵥ u = u)
    (hu : u ≠ 0) : (t : ℂ) = 1 := by
  have key : ∀ C : Matrix K n ℂ, star (C *ᵥ u) ⬝ᵥ (C *ᵥ u) = star u ⬝ᵥ ((Cᴴ * C) *ᵥ u) := fun C => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have e := key B
  rw [hBu, key A, hA, hB, Matrix.smul_mulVec, hPu, dotProduct_smul, smul_eq_mul] at e
  have h0 : star u ⬝ᵥ u ≠ 0 := fun h => hu (dotProduct_star_self_eq_zero.mp h)
  exact mul_right_cancel₀ h0 (by rw [one_mul]; exact e.symm)

/-- **Lemma 15.66, normalised**: the Gram implication when `m m* = P` and `P u = u`. -/
theorem gram_commutative_normalized (P : Matrix n n ℂ) (m mc : Matrix n (n × n) ℂ) (u : n → ℂ)
    (L : Matrix n n ℂ) (hP : IsOrthProjection P)
    (hmP : m * (P ⊗ₖ P) = m) (hPm : P * m = m)
    (hml : ∀ o y, ∑ k, m o (k, y) * u k = P o y) (hmr : ∀ o x, ∑ k, m o (x, k) * u k = P o x)
    (hassoc : ∀ o x y z, ∑ k, m o (k, z) * m k (x, y) = ∑ k, m o (x, k) * m k (y, z))
    (hcP : mc * (P ⊗ₖ P) = mc)
    (hcl : ∀ o y, ∑ k, mc o (k, y) * u k = P o y) (hcr : ∀ o x, ∑ k, mc o (x, k) * u k = P o x)
    (hL0 : L ≠ 0) (hLP : L * P = L) (hPL : P * L = L)
    (hLl : L * m = m * (P ⊗ₖ L)) (hLr : L * m = m * (L ⊗ₖ P)) (hLc : L * mc = L * m)
    (hPu : P *ᵥ u = u) (hmm : m * mᴴ = P)
    (fB : FinitePowerRays ((gramBend (gramCup m u) mc)ᴴ * gramBend (gramCup m u) mc))
    (fB₀ : FinitePowerRays ((gramBend (gramCup m u) m)ᴴ * gramBend (gramCup m u) m))
    (fH : FinitePowerRays ((gramH P m mc u)ᴴ * gramH P m mc u)) :
    mc = m := by
  have hPP := hP.idempotent
  have hPh := hP.hermitian
  have hP0 : P ≠ 0 := fun h => hL0 (by rw [← hPL, h, Matrix.zero_mul])
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hP0
    ext o y
    rw [← hml o y]
    simp
  set w := gramCup m u with hw
  set B := gramBend w mc with hBdef
  set B₀ := gramBend w m with hB₀def
  set U := gramRow u P with hU
  have hAA : (mᴴ)ᴴ * mᴴ = P := by rw [conjTranspose_conjTranspose, hmm]
  have hAP : mᴴ * P = mᴴ := by
    calc mᴴ * P = mᴴ * Pᴴ := by rw [hPh]
      _ = (P * m)ᴴ := (conjTranspose_mul _ _).symm
      _ = mᴴ := by rw [hPm]
  have hUA : U * mᴴ = P := gramRow_mul_adj hP hml
  have hmw : m *ᵥ w = u := by rw [hw, gramCup, mulVec_mulVec, hmm, hPu]
  -- the maps `B` and `B₀` are isometries on `P`
  have hBP : B * P = B := gramBend_mul_proj w hPP hcP
  have hUB : U * B = P := gramRow_mul_bend hP hPu hml hcl
  have hBu : B *ᵥ u = w := gramBend_mulVec_unit hP hmP hcr
  have hB₀P : B₀ * P = B₀ := gramBend_mul_proj w hPP hmP
  have hUB₀ : U * B₀ = P := gramRow_mul_bend hP hPu hml hml
  have hB₀u : B₀ *ᵥ u = w := gramBend_mulVec_unit hP hmP hmr
  have hBB : Bᴴ * B = P := by
    obtain ⟨t, -, ht⟩ := gram_scalar_proj hP hUB hBP hP0 fB
    have h1 := gram_scalar_one_of_vec hAA ht (by rw [hBu, hw, gramCup]) hPu hu0
    rw [ht, h1, one_smul]
  have hB₀B₀ : B₀ᴴ * B₀ = P := by
    obtain ⟨t, -, ht⟩ := gram_scalar_proj hP hUB₀ hB₀P hP0 fB₀
    have h1 := gram_scalar_one_of_vec hAA ht (by rw [hB₀u, hw, gramCup]) hPu hu0
    rw [ht, h1, one_smul]
  -- `A = B₀`
  have hmB₀ : m * B₀ = P := gram_mul_bend_self hml hassoc hmw
  have hAB₀ : mᴴ = B₀ := by
    rw [← sub_eq_zero, ← conjTranspose_mul_self_eq_zero]
    have e : (mᴴ - B₀)ᴴ * (mᴴ - B₀) = m * mᴴ - m * B₀ - (m * B₀)ᴴ + B₀ᴴ * B₀ := by
      rw [conjTranspose_sub, conjTranspose_conjTranspose, conjTranspose_mul]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [e, hmm, hmB₀, hB₀B₀, hPh]
    abel
  -- the map `V = m B`
  set V := m * B with hV
  have hPV : P * V = V := by rw [hV, ← Matrix.mul_assoc, hPm]
  have hVP : V * P = V := by rw [hV, Matrix.mul_assoc, hBP]
  have hVh : Vᴴ = Bᴴ * mᴴ := by rw [hV, conjTranspose_mul]
  have hVhu : Vᴴ *ᵥ u = u := by
    rw [hVh, ← mulVec_mulVec, ← gramCup, ← hw, ← hBu, mulVec_mulVec, hBB, hPu]
  -- `L V = L`
  have hLl' : L * m = m * ((1 : Matrix n n ℂ) ⊗ₖ L) := by
    rw [hLl]
    conv_rhs => rw [← hmP]
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, hPL]
  have hLV : L * V = L := by
    calc L * V = m * (((1 : Matrix n n ℂ) ⊗ₖ L) * B) := by rw [hV, ← Matrix.mul_assoc, hLl', Matrix.mul_assoc]
      _ = m * gramBend w (L * m) := by rw [hBdef, gram_one_kron_mul_bend, hLc]
      _ = L * (m * B₀) := by rw [← gram_one_kron_mul_bend, ← Matrix.mul_assoc, ← hLl', Matrix.mul_assoc]
      _ = L := by rw [hmB₀, hLP]
  -- `L V* = L`
  have hLVL : L * Vᴴ * Lᴴ = L * Lᴴ := by
    have e := congrArg conjTranspose (show L * V * Lᴴ = L * Lᴴ by rw [hLV])
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using e
  have hLVh : L * Vᴴ = L := by
    have hZ : (mᴴ - B) * Lᴴ = 0 := by
      rw [← conjTranspose_mul_self_eq_zero]
      have e : ((mᴴ - B) * Lᴴ)ᴴ * ((mᴴ - B) * Lᴴ) =
          L * (m * mᴴ) * Lᴴ - L * V * Lᴴ - L * Vᴴ * Lᴴ + L * (Bᴴ * B) * Lᴴ := by
        rw [hVh, hV, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_conjTranspose]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      rw [e, hmm, hBB, hLP, hLV, hLVL]
      abel
    have e : mᴴ * Lᴴ = B * Lᴴ := by rw [← sub_eq_zero, ← Matrix.sub_mul, hZ]
    have e1 : P * Lᴴ = V * Lᴴ := by
      have := congrArg (fun X => m * X) e
      simpa only [← Matrix.mul_assoc, hmm, ← hV] using this
    have e2 : Lᴴ = V * Lᴴ := by
      rw [← e1]
      conv_lhs => rw [← hLP]
      rw [conjTranspose_mul, hPh]
    have := congrArg conjTranspose e2
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using this.symm
  -- the map `H = (V ⊗ P) A`
  have hHdef : gramH P m mc u = (V ⊗ₖ P) * mᴴ := rfl
  set H := (V ⊗ₖ P) * mᴴ with hH
  have hHP : H * P = H := by rw [hH, Matrix.mul_assoc, hAP]
  have hUH : U * H = P := by rw [hH, ← Matrix.mul_assoc, hU, gramRow_mul_kron hPP hVhu, ← hU, hUA]
  have hHH' : Hᴴ * H = m * ((Vᴴ * V) ⊗ₖ P) * mᴴ := by
    rw [hH, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, hPh]
    rw [show m * (Vᴴ ⊗ₖ P) * ((V ⊗ₖ P) * mᴴ) = m * ((Vᴴ ⊗ₖ P) * (V ⊗ₖ P)) * mᴴ by
      simp only [Matrix.mul_assoc], ← mul_kronecker_mul, hPP]
  have hHH : Hᴴ * H = P := by
    obtain ⟨t, -, ht⟩ := gram_scalar_proj hP hUH hHP hP0 (hHdef ▸ fH)
    have hLH : L * (Hᴴ * H) = L := by
      rw [hHH', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLr, Matrix.mul_assoc m, ← mul_kronecker_mul,
        ← Matrix.mul_assoc, hLVh, hLV, hPP, ← hLr, Matrix.mul_assoc, hmm, hLP]
    have h1 : (t : ℂ) • L = L := by
      calc (t : ℂ) • L = L * (Hᴴ * H) := by rw [ht, Matrix.mul_smul, hLP]
        _ = L := hLH
    rw [ht, gram_real_eq_one h1 hL0, one_smul]
  -- `B = A V`
  set D := B - mᴴ * V with hD
  have hDP : D * P = D := by rw [hD, Matrix.sub_mul, hBP, Matrix.mul_assoc, hVP]
  have hDD : Dᴴ * D = P - Vᴴ * V := by
    have e : Dᴴ * D = Bᴴ * B - (Bᴴ * mᴴ) * V - Vᴴ * (m * B) + Vᴴ * (m * mᴴ) * V := by
      rw [hD, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [e, ← hVh, ← hV, hBB, hmm, Matrix.mul_assoc, hPV]
    abel
  have hK : (D ⊗ₖ P) * mᴴ = 0 := by
    rw [← conjTranspose_mul_self_eq_zero, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_kronecker, hPh]
    rw [show m * (Dᴴ ⊗ₖ P) * ((D ⊗ₖ P) * mᴴ) = m * ((Dᴴ ⊗ₖ P) * (D ⊗ₖ P)) * mᴴ by
      simp only [Matrix.mul_assoc], ← mul_kronecker_mul, hPP, hDD, gram_sub_kron, Matrix.mul_sub, Matrix.sub_mul,
      ← hHH', hHH, hmP, hmm, sub_self]
  have hD0 : D = 0 := by
    rw [← hDP]
    ext p y
    rw [← gram_contract_last hP hPu hmr D p y, hK]
    simp
  have hBAV : B = mᴴ * V := sub_eq_zero.mp hD0
  have hVeq : V = P := by
    have : U * B = U * (mᴴ * V) := by rw [hBAV]
    rw [hUB, ← Matrix.mul_assoc, hUA, hPV] at this
    exact this.symm
  have hBA : B = mᴴ := by rw [hBAV, hVeq, hAP]
  exact gramBend_cancel hP hmP hcP hmr (hAB₀.trans rfl) (hBA.trans hAB₀)

theorem gram_unit_proj_left {P : Matrix n n ℂ} {M : Matrix n (n × n) ℂ} {u : n → ℂ} (hPP : P * P = P)
    (hM : M * (P ⊗ₖ P) = M) (hMl : ∀ o y, ∑ k, M o (k, y) * u k = P o y) (o y : n) :
    ∑ k, M o (k, y) * (P *ᵥ u) k = P o y := by
  rw [← hMl o y]
  simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← gram_supp_left_apply hPP hM o l y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem gram_unit_proj_right {P : Matrix n n ℂ} {M : Matrix n (n × n) ℂ} {u : n → ℂ} (hPP : P * P = P)
    (hM : M * (P ⊗ₖ P) = M) (hMr : ∀ o x, ∑ k, M o (x, k) * u k = P o x) (o x : n) :
    ∑ k, M o (x, k) * (P *ᵥ u) k = P o x := by
  rw [← hMr o x]
  simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← gram_supp_right_apply hPP hM o x l, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem gram_unit_scale {s : ℂ} (hs : s ≠ 0) (a b : n → ℂ) :
    ∑ k, (s * a k) * (s⁻¹ * b k) = ∑ k, a k * b k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hs, one_mul]

theorem gram_finite_smul {K : Type} [Fintype K] {X : Matrix K n ℂ} (c : ℂ) (f : FinitePowerRays (Xᴴ * X)) :
    FinitePowerRays ((c • X)ᴴ * (c • X)) := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  exact SymPlGH.Evaluation.Odd.finitePowerRays_smul _ f

theorem gramBend_smul (w : n × n → ℂ) (s : ℂ) (M : Matrix n (n × n) ℂ) :
    gramBend w (s • M) = s • gramBend w M := by
  ext p y
  simp only [gramBend, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Lemma 15.66, the Gram implication.** Let `P` be an orthogonal projection, `m` an associative product
supported by `P` (`m (P ⊗ P) = m = P m`) with two-sided unit `u` (`m (u ⊗ 1) = P = m (1 ⊗ u)`), and `mc` a second
product supported by `P` with the same two-sided unit. Let `L = P L P` be nonzero with `L m = m (P ⊗ L) = m (L ⊗ P)`
and `L mc = L m`. If the Grams of `m*`, of the bent products `B x = Σ w₁ ⊗ mc (w₂ ⊗ x)` and
`B₀ x = Σ w₁ ⊗ m (w₂ ⊗ x)` (`w = m* u`) and of `H = (m B ⊗ P) m*` have their positive powers on finitely many
rays, then `mc = m`. -/
theorem gram_commutative (P : Matrix n n ℂ) (m mc : Matrix n (n × n) ℂ) (u : n → ℂ) (L : Matrix n n ℂ)
    (hP : IsOrthProjection P)
    (hmP : m * (P ⊗ₖ P) = m) (hPm : P * m = m)
    (hml : ∀ o y, ∑ k, m o (k, y) * u k = P o y) (hmr : ∀ o x, ∑ k, m o (x, k) * u k = P o x)
    (hassoc : ∀ o x y z, ∑ k, m o (k, z) * m k (x, y) = ∑ k, m o (x, k) * m k (y, z))
    (hcP : mc * (P ⊗ₖ P) = mc)
    (hcl : ∀ o y, ∑ k, mc o (k, y) * u k = P o y) (hcr : ∀ o x, ∑ k, mc o (x, k) * u k = P o x)
    (hL0 : L ≠ 0) (hLP : L * P = L) (hPL : P * L = L)
    (hLl : L * m = m * (P ⊗ₖ L)) (hLr : L * m = m * (L ⊗ₖ P)) (hLc : L * mc = L * m)
    (fA : FinitePowerRays (m * mᴴ))
    (fB : FinitePowerRays ((gramBend (gramCup m u) mc)ᴴ * gramBend (gramCup m u) mc))
    (fB₀ : FinitePowerRays ((gramBend (gramCup m u) m)ᴴ * gramBend (gramCup m u) m))
    (fH : FinitePowerRays ((gramH P m mc u)ᴴ * gramH P m mc u)) :
    mc = m := by
  have hPP := hP.idempotent
  have hP0 : P ≠ 0 := fun h => hL0 (by rw [← hPL, h, Matrix.zero_mul])
  have hAP : mᴴ * P = mᴴ := by
    calc mᴴ * P = mᴴ * Pᴴ := by rw [hP.hermitian]
      _ = (P * m)ᴴ := (conjTranspose_mul _ _).symm
      _ = mᴴ := by rw [hPm]
  obtain ⟨t, ht, hmm⟩ := gram_scalar_proj hP (gramRow_mul_adj hP hml) hAP hP0
    (by rw [conjTranspose_conjTranspose]; exact fA)
  rw [conjTranspose_conjTranspose] at hmm
  -- normalise: `s = t^(-1/2)`, `m' = s m`, `mc' = s mc`, `v = s⁻¹ P u`
  set s : ℂ := (((Real.sqrt t)⁻¹ : ℝ) : ℂ) with hsdef
  have hs : s ≠ 0 := by
    rw [hsdef, Complex.ofReal_ne_zero]
    exact inv_ne_zero (Real.sqrt_pos.mpr ht).ne'
  have hss : star s = s := by rw [hsdef, Complex.star_def, Complex.conj_ofReal]
  have hsst : star s * s * (t : ℂ) = 1 := by
    rw [hsdef, twoMaps_real_sq_inv t ht, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne')]
  set v : n → ℂ := s⁻¹ • (P *ᵥ u) with hv
  have hcup : gramCup (s • m) v = gramCup m u := by
    rw [gramCup, hv, conjTranspose_smul, Matrix.smul_mulVec, mulVec_smul, smul_smul, hss, mul_inv_cancel₀ hs,
      one_smul, mulVec_mulVec, hAP, gramCup]
  have hulaw : ∀ M : Matrix n (n × n) ℂ, M * (P ⊗ₖ P) = M → (∀ o y, ∑ k, M o (k, y) * u k = P o y) →
      ∀ o y, ∑ k, (s • M) o (k, y) * v k = P o y := fun M hM hMl o y => by
    rw [← gram_unit_proj_left hPP hM hMl o y]
    simp only [Matrix.smul_apply, smul_eq_mul, hv, Pi.smul_apply]
    exact gram_unit_scale hs (fun k => M o (k, y)) (fun k => (P *ᵥ u) k)
  have hurlaw : ∀ M : Matrix n (n × n) ℂ, M * (P ⊗ₖ P) = M → (∀ o x, ∑ k, M o (x, k) * u k = P o x) →
      ∀ o x, ∑ k, (s • M) o (x, k) * v k = P o x := fun M hM hMr o x => by
    rw [← gram_unit_proj_right hPP hM hMr o x]
    simp only [Matrix.smul_apply, smul_eq_mul, hv, Pi.smul_apply]
    exact gram_unit_scale hs (fun k => M o (x, k)) (fun k => (P *ᵥ u) k)
  have key := gram_commutative_normalized P (s • m) (s • mc) v L hP
    (by rw [Matrix.smul_mul, hmP]) (by rw [Matrix.mul_smul, hPm])
    (hulaw m hmP hml) (hurlaw m hmP hmr)
    (fun o x y z => by
      simp only [Matrix.smul_apply, smul_eq_mul]
      have e : ∀ f g : n → ℂ, ∑ k, s * f k * (s * g k) = s * s * ∑ k, f k * g k := fun f g => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e (fun k => m o (k, z)) (fun k => m k (x, y)), e (fun k => m o (x, k)) (fun k => m k (y, z)),
        hassoc])
    (by rw [Matrix.smul_mul, hcP]) (hulaw mc hcP hcl) (hurlaw mc hcP hcr)
    hL0 hLP hPL (by rw [Matrix.mul_smul, hLl, Matrix.smul_mul]) (by rw [Matrix.mul_smul, hLr, Matrix.smul_mul])
    (by rw [Matrix.mul_smul, Matrix.mul_smul, hLc])
    (by rw [hv, mulVec_smul, mulVec_mulVec, hPP])
    (by rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmm, smul_smul, mul_comm s, hsst,
      one_smul])
    (by rw [hcup, gramBend_smul]; exact gram_finite_smul s fB)
    (by rw [hcup, gramBend_smul]; exact gram_finite_smul s fB₀)
    (by
      have e : gramH P (s • m) (s • mc) v = (s * s * star s) • gramH P m mc u := by
        rw [gramH, gramH, hcup, gramBend_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_kronecker,
          conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [e]
      exact gram_finite_smul _ fH)
  exact smul_right_injective _ hs key

/-- **Lemma 15.66 for the passed product** `m χ`. -/
theorem gram_commutative_passage (P : Matrix n n ℂ) (m : Matrix n (n × n) ℂ) (χ : Matrix (n × n) (n × n) ℂ)
    (u : n → ℂ) (L : Matrix n n ℂ) (hP : IsOrthProjection P)
    (hmP : m * (P ⊗ₖ P) = m) (hPm : P * m = m)
    (hml : ∀ o y, ∑ k, m o (k, y) * u k = P o y) (hmr : ∀ o x, ∑ k, m o (x, k) * u k = P o x)
    (hassoc : ∀ o x y z, ∑ k, m o (k, z) * m k (x, y) = ∑ k, m o (x, k) * m k (y, z))
    (hcP : m * χ * (P ⊗ₖ P) = m * χ)
    (hcl : ∀ o y, ∑ k, (m * χ) o (k, y) * u k = P o y) (hcr : ∀ o x, ∑ k, (m * χ) o (x, k) * u k = P o x)
    (hL0 : L ≠ 0) (hLP : L * P = L) (hPL : P * L = L)
    (hLl : L * m = m * (P ⊗ₖ L)) (hLr : L * m = m * (L ⊗ₖ P)) (hLc : L * (m * χ) = L * m)
    (fA : FinitePowerRays (m * mᴴ))
    (fB : FinitePowerRays ((gramBend (gramCup m u) (m * χ))ᴴ * gramBend (gramCup m u) (m * χ)))
    (fB₀ : FinitePowerRays ((gramBend (gramCup m u) m)ᴴ * gramBend (gramCup m u) m))
    (fH : FinitePowerRays ((gramH P m (m * χ) u)ᴴ * gramH P m (m * χ) u)) :
    m * χ = m :=
  gram_commutative P m (m * χ) u L hP hmP hPm hml hmr hassoc hcP hcl hcr hL0 hLP hPL hLl hLr hLc fA fB fB₀ fH

end GramCommutative

section GramCommutativeBank

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **Lemma 15.66 on a string, with realisable Grams.** The Gram implication on the wire of the string `W`, when
the Grams of `m*`, `B`, `B₀` and `H` are realisable up to nonzero scalars. -/
theorem gram_commutative_bankMap {W : List FineLetter} (P : Matrix (stringWire d W) (stringWire d W) ℂ)
    (m mc : Matrix (stringWire d W) (stringWire d W × stringWire d W) ℂ) (u : stringWire d W → ℂ)
    (L : Matrix (stringWire d W) (stringWire d W) ℂ) (hP : IsOrthProjection P)
    (hmP : m * (P ⊗ₖ P) = m) (hPm : P * m = m)
    (hml : ∀ o y, ∑ k, m o (k, y) * u k = P o y) (hmr : ∀ o x, ∑ k, m o (x, k) * u k = P o x)
    (hassoc : ∀ o x y z, ∑ k, m o (k, z) * m k (x, y) = ∑ k, m o (x, k) * m k (y, z))
    (hcP : mc * (P ⊗ₖ P) = mc)
    (hcl : ∀ o y, ∑ k, mc o (k, y) * u k = P o y) (hcr : ∀ o x, ∑ k, mc o (x, k) * u k = P o x)
    (hL0 : L ≠ 0) (hLP : L * P = L) (hPL : P * L = L)
    (hLl : L * m = m * (P ⊗ₖ L)) (hLr : L * m = m * (L ⊗ₖ P)) (hLc : L * mc = L * m)
    (bA : BankMap (BankWire.string d W) (BankWire.string d W) (m * mᴴ))
    (bB : BankMap (BankWire.string d W) (BankWire.string d W)
      ((gramBend (gramCup m u) mc)ᴴ * gramBend (gramCup m u) mc))
    (bB₀ : BankMap (BankWire.string d W) (BankWire.string d W)
      ((gramBend (gramCup m u) m)ᴴ * gramBend (gramCup m u) m))
    (bH : BankMap (BankWire.string d W) (BankWire.string d W) ((gramH P m mc u)ᴴ * gramH P m mc u)) :
    mc = m :=
  gram_commutative P m mc u L hP hmP hPm hml hmr hassoc hcP hcl hcr hL0 hLP hPL hLl hLr hLc
    (finitePowerRays_of_bankMap d bA) (finitePowerRays_of_bankMap d bB) (finitePowerRays_of_bankMap d bB₀)
    (finitePowerRays_of_bankMap d bH)

end GramCommutativeBank

end SymPlGH.Paper.Section15Steps
