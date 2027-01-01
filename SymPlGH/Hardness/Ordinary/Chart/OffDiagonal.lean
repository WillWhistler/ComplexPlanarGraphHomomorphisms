module

public import SymPlGH.Hardness.Ordinary.Chart.DiagonalChart
public import SymPlGH.Hardness.Ordinary.Chart.SignGauge

@[expose] public section

attribute [local simp] Function.swap

/-!
# Real dephasing of the off-diagonal middle blocks

Lemma 35.9–6. A middle block
`C = D_β (A ⊗ B) D_β'` with unit phases, `B` graded, whose squared entries
have rank-one ratios (Lemma 35.8: `C((p,x),(r,y))² = κ(p,r) u_p(x) u'_r(y)`)
has dephased sign matrix `R(x, y) = (-1)^{xᵀ P y}` for a coordinate
permutation `P` (`offDiagonal_sign`).

Route as in the text: `R` takes values `±1` (Step 1); the products
`R(x,·) R(x',·)` are homogeneous of degree `|x + x'|` (Step 2); a `±1`
function of degree one with value one at `0` is a character `χ_{e_c}`
(Step 3); so every row is a character `χ_{S(x)}` (Step 4), `S` is a Hamming
isometry fixing `0` (Step 5) and hence a coordinate permutation (Step 6).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {e : ℕ}

/-! ### Functions of degree one -/

/-- The coefficient of `χ_{e_c}`. -/
def oneCoef (f : Cube e → ℂ) (c : Fin e) : ℂ := ((2 : ℂ) ^ e)⁻¹ * wcoef f (unitVec c)

/-- A homogeneous function of degree one is a combination of degree-one characters. -/
theorem expand_one {f : Cube e → ℂ} (hf : IsHom 1 f) (y : Cube e) :
    f y = ∑ c, oneCoef f c * walsh (unitVec c) y := by
  rw [walsh_inversion f y, Finset.mul_sum, sum_eq_sum_unitVec]
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [oneCoef]; ring
  · intro v hv
    rw [hf v hv, zero_mul, mul_zero]

/-- For a unimodular homogeneous function of degree one, the products of two distinct coefficients
    cancel in pairs. -/
theorem one_pair {f : Cube e → ℂ} (hf : IsHom 1 f) (hu : ∀ y, f y * star (f y) = 1) {c d : Fin e}
    (hcd : c ≠ d) : oneCoef f c * star (oneCoef f d) + oneCoef f d * star (oneCoef f c) = 0 := by
  have hwc : unitVec c + unitVec d ≠ (0 : Cube e) := by
    intro h
    have := congrFun h c
    simp [unitVec_apply, hcd] at this
  have h0 : ∑ y, f y * star (f y) * walsh (unitVec c + unitVec d) y = 0 := by
    simp_rw [hu, one_mul, sum_walsh, ite_eq_right hwc]
  have hs : ∀ y, star (f y) = ∑ k, star (oneCoef f k) * walsh (unitVec k) y := by
    intro y
    rw [expand_one hf, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul', star_walsh]
  simp_rw [hs, expand_one hf] at h0
  rw [DephasedCube.sum_pair_walsh] at h0
  simp_rw [DephasedCube.pair_char hcd] at h0
  have expand2 : ∀ k, ∑ k', oneCoef f k * star (oneCoef f k') *
      (if (k = c ∧ k' = d) ∨ (k = d ∧ k' = c) then (1 : ℂ) else 0) =
      (if k = c then oneCoef f c * star (oneCoef f d) else 0) +
      (if k = d then oneCoef f d * star (oneCoef f c) else 0) := by
    intro k
    by_cases hkc : k = c
    · subst hkc
      rw [ite_eq_left rfl, ite_eq_right hcd, add_zero, Finset.sum_eq_single d]
      · simp
      · intro b _ hb; simp [hb, hcd]
      · simp
    · by_cases hkd : k = d
      · subst hkd
        rw [ite_eq_right hkc, ite_eq_left rfl, zero_add, Finset.sum_eq_single c]
        · simp
        · intro b _ hb; simp [hb, hkc]
        · simp
      · rw [ite_eq_right hkc, ite_eq_right hkd, add_zero]
        refine Finset.sum_eq_zero fun k' _ => ?_
        simp [hkc, hkd]
  simp_rw [expand2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
  exact (mul_eq_zero.mp h0).resolve_left two_pow_ne_zero

/-- **Step 3**: a `±1` function of Walsh degree one with value one at `0` is a
character `χ_{e_c}`. -/
theorem eq_walsh_unit_of_sign {f : Cube e → ℂ} (hf : IsHom 1 f) (hs : ∀ y, f y = 1 ∨ f y = -1)
    (h0 : f 0 = 1) : ∃ c, ∀ y, f y = walsh (unitVec c) y := by
  have hstar : ∀ y, star (f y) = f y := fun y => by rcases hs y with h | h <;> rw [h] <;> simp
  have hu : ∀ y, f y * star (f y) = 1 := fun y => by
    rw [hstar]; rcases hs y with h | h <;> rw [h] <;> norm_num
  have hreal : ∀ c, star (oneCoef f c) = oneCoef f c := by
    intro c
    simp only [oneCoef, wcoef, star_mul', star_sum, hstar, star_walsh, star_inv₀, star_pow, star_ofNat]
  obtain ⟨c, hc⟩ : ∃ c, oneCoef f c ≠ 0 := by
    by_contra hno
    push Not at hno
    have := expand_one hf 0
    rw [h0] at this
    simp [hno] at this
  have hd : ∀ d, d ≠ c → oneCoef f d = 0 := by
    intro d hd
    have h := one_pair hf hu hd
    rw [hreal, hreal] at h
    have : oneCoef f d * oneCoef f c = 0 := by linear_combination h / 2
    exact (mul_eq_zero.mp this).resolve_right hc
  have hval : ∀ y, f y = oneCoef f c * walsh (unitVec c) y := by
    intro y
    rw [expand_one hf, Finset.sum_eq_single c]
    · intro d _ hdc; rw [hd d hdc, zero_mul]
    · simp
  have hc1 : oneCoef f c = 1 := by
    have := hval 0
    rwa [h0, walsh_zero_right, mul_one, eq_comm] at this
  exact ⟨c, fun y => by rw [hval, hc1, one_mul]⟩

/-! ### Sign matrices with graded row products -/

/-- A point of the cube of Hamming weight zero is the origin. -/
theorem eq_zero_of_hamming_eq_zero {x : Cube e} (h : hamming x = 0) : x = 0 := by
  funext c
  by_contra hc
  have : c ∈ Finset.univ.filter (fun d => x d ≠ 0) := by simpa using hc
  unfold hamming at h
  rw [Finset.card_eq_zero] at h
  rw [h] at this
  simp at this

/-- Two points with the same Walsh character are equal. -/
theorem walsh_eq_iff {S T : Cube e} (h : ∀ y, walsh S y = walsh T y) : S = T := by
  have h1 := wcoef_walsh' S T
  have h2 := wcoef_walsh' T T
  have : wcoef (walsh S) T = wcoef (walsh T) T := by
    unfold wcoef; exact Finset.sum_congr rfl fun y _ => by rw [h]
  rw [h1, h2, ite_eq_left rfl] at this
  by_contra hST
  rw [ite_eq_right (Ne.symm hST)] at this
  exact two_pow_ne_zero this.symm

/-- **Steps 4–6**: a `±1` matrix on the cube with trivial row and column at
`0` whose row products `R(x,·) R(x',·)` are homogeneous of degree `|x + x'|`
is `(-1)^{xᵀ P y}` for a coordinate permutation `P`. -/
theorem sign_matrix_perm {R : Matrix (Cube e) (Cube e) ℂ} (hs : ∀ x y, R x y = 1 ∨ R x y = -1)
    (h0 : ∀ y, R 0 y = 1) (hx0 : ∀ x, R x 0 = 1)
    (hg : ∀ x x', IsHom (hamming (x + x')) fun y => R x y * R x' y) :
    ∃ π : Equiv.Perm (Fin e), ∀ x y, R x y = (-1 : ℂ) ^ (permPairing π x y).val := by
  have hsq : ∀ x y, R x y * R x y = 1 := fun x y => by
    rcases hs x y with h | h <;> rw [h] <;> norm_num
  -- Step 4
  have row : ∀ n, ∀ x : Cube e, hamming x = n → ∃ S : Cube e, ∀ y, R x y = walsh S y := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [eq_zero_of_hamming_eq_zero hx]
      exact ⟨0, fun y => by rw [h0, walsh_zero_left]⟩
    | succ n ih =>
      intro x hx
      obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
        by_contra hno
        push Not at hno
        have : x = 0 := funext hno
        rw [this, hamming_zero] at hx
        exact absurd hx (Nat.succ_ne_zero n).symm
      have hl1 := zmod2_eq_one_of_ne_zero hl
      have hx' : hamming (x + unitVec l) = n := by
        have := hamming_add_unitVec_of_one hl1
        omega
      set x' := x + unitVec l
      obtain ⟨S', hS'⟩ := ih x' hx'
      have hsum : x' + x = unitVec l := by
        simp only [x']
        rw [add_comm x, add_assoc, cube_add_self, add_zero]
      have hf : IsHom 1 (fun y => R x' y * R x y) := by
        have := hg x' x
        rwa [hsum, hamming_unitVec] at this
      obtain ⟨c, hc⟩ := eq_walsh_unit_of_sign hf
        (fun y => by
          rcases hs x' y with h | h <;> rcases hs x y with h' | h' <;> rw [h, h'] <;> norm_num)
        (by simp only [hx0, mul_one])
      refine ⟨S' + unitVec c, fun y => ?_⟩
      have := hc y
      rw [walsh_add_left, ← hS', ← this]
      linear_combination (-(R x y)) * hsq x' y
  choose S hS using fun x => row (hamming x) x rfl
  have hS0 : S 0 = 0 := walsh_eq_iff fun y => by rw [← hS, h0, walsh_zero_left]
  -- Step 5
  have iso : ∀ x x', hamming (S x + S x') = hamming (x + x') := by
    intro x x'
    by_contra hne
    have := hg x x' (S x + S x') (fun h => hne h)
    have hf : (fun y => R x y * R x' y) = walsh (S x + S x') := by
      funext y; rw [hS, hS, walsh_add_left]
    rw [hf, wcoef_walsh', ite_eq_left rfl] at this
    exact two_pow_ne_zero this
  have norm : ∀ x, hamming (S x) = hamming x := fun x => by
    have := iso x 0; rwa [hS0, add_zero, add_zero] at this
  -- Step 6
  have hunit : ∀ l, ∃ c, S (unitVec l) = unitVec c := fun l =>
    eq_unitVec_of_hamming_eq_one (by rw [norm, hamming_unitVec])
  choose σ' hσ' using hunit
  have hinj : Function.Injective σ' := by
    intro l l' h
    have h1 := iso (unitVec l) (unitVec l')
    rw [hσ', hσ', h, cube_add_self, hamming_zero] at h1
    have := eq_zero_of_hamming_eq_zero h1.symm
    rw [cube_add_eq_zero_iff] at this
    exact unitVec_injective this
  set σ := Equiv.ofBijective σ' (Finite.injective_iff_bijective.mp hinj)
  have coord : ∀ x l, S x (σ' l) = x l := by
    intro x l
    have h := iso x (unitVec l)
    rw [hσ'] at h
    rcases zmod2_cases (x l) with hxl | hxl <;> rcases zmod2_cases (S x (σ' l)) with hsl | hsl
    · rw [hxl, hsl]
    · have a := hamming_add_unitVec_of_one hsl
      have b := hamming_add_unitVec_of_zero hxl
      rw [norm] at a; omega
    · have a := hamming_add_unitVec_of_zero hsl
      have b := hamming_add_unitVec_of_one hxl
      rw [norm] at a; omega
    · rw [hxl, hsl]
  refine ⟨σ, fun x y => ?_⟩
  rw [hS, neg_one_pow_val]
  unfold walsh permPairing
  congr 1
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [σ, Equiv.ofBijective_apply, coord]

/-! ### The middle block -/

/-- **(Lemma 35.9)–6.** -/
theorem offDiagonal_sign {s : ℕ} (p₀ : Fin s) (C : Matrix (Fin s × Cube e) (Fin s × Cube e) ℂ)
    (β β' : Fin s × Cube e → ℂ) (A : Matrix (Fin s) (Fin s) ℂ) (B : Matrix (Cube e) (Cube e) ℂ)
    (hβ : ∀ X, star (β X) * β X = 1) (hβ' : ∀ X, star (β' X) * β' X = 1)
    (hA : ∀ p r, star (A p r) * A p r = 1) (hB : ∀ x y, star (B x y) * B x y = 1)
    (graded : IsGraded B) (factor : ∀ X Y, C X Y = β X * β' Y * A X.1 Y.1 * B X.2 Y.2)
    (sep : ∀ x y, (C (p₀, x) (p₀, y) * C (p₀, 0) (p₀, 0)) ^ 2 =
      (C (p₀, x) (p₀, 0) * C (p₀, 0) (p₀, y)) ^ 2) :
    ∃ π : Equiv.Perm (Fin e), ∀ X Y, C X Y * C (X.1, 0) (Y.1, 0) =
      C X (Y.1, 0) * C (X.1, 0) Y * (-1 : ℂ) ^ (permPairing π X.2 Y.2).val := by
  have nz : ∀ {z : ℂ}, star z * z = 1 → z ≠ 0 := fun h h0 => by rw [h0] at h; simp at h
  set R : Matrix (Cube e) (Cube e) ℂ := fun x y => B x y * B 0 0 * star (B x 0) * star (B 0 y)
  have hCR : ∀ X Y, C X Y * C (X.1, 0) (Y.1, 0) = C X (Y.1, 0) * C (X.1, 0) Y * R X.2 Y.2 := by
    intro X Y
    simp only [factor, R]
    set Lt := β X * β' Y * A X.1 Y.1 * B X.2 Y.2 * (β (X.1, 0) * β' (Y.1, 0) * A X.1 Y.1 * B 0 0)
    linear_combination (-Lt * (star (B 0 Y.2) * B 0 Y.2)) * hB X.2 0 - Lt * hB 0 Y.2
  -- Step 1
  have hR2 : ∀ x y, R x y * R x y = 1 := by
    intro x y
    have h := sep x y
    have h1 := hCR (p₀, x) (p₀, y)
    simp only at h1
    rw [h1] at h
    have hM : C (p₀, x) (p₀, 0) * C (p₀, 0) (p₀, y) ≠ 0 := by
      rw [factor, factor]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz (hβ _)) (nz (hβ' _)))
        (nz (hA _ _))) (nz (hB _ _))) (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz (hβ _))
        (nz (hβ' _))) (nz (hA _ _))) (nz (hB _ _)))
    have h2 : (C (p₀, x) (p₀, 0) * C (p₀, 0) (p₀, y)) ^ 2 * (R x y * R x y - 1) = 0 := by
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hM))
  have hs : ∀ x y, R x y = 1 ∨ R x y = -1 := by
    intro x y
    have : (R x y - 1) * (R x y + 1) = 0 := by linear_combination hR2 x y
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hRs : ∀ x y, star (R x y) = R x y := fun x y => by
    rcases hs x y with h | h <;> rw [h] <;> simp
  have h0 : ∀ y, R 0 y = 1 := by
    intro y; simp only [R]
    linear_combination (star (B 0 y) * B 0 y) * hB 0 0 + hB 0 y
  have hx0 : ∀ x, R x 0 = 1 := by
    intro x; simp only [R]
    linear_combination (B x 0 * star (B x 0)) * hB 0 0 + hB x 0
  -- Step 2
  have hg : ∀ x x', IsHom (hamming (x + x')) fun y => R x y * R x' y := by
    intro x x' v hv
    have hf : (fun y => R x y * R x' y) =
        fun y => (star (B x 0) * B x' 0) * (B x y * star (B x' y)) := by
      funext y
      rw [← hRs x' y]
      simp only [R, star_mul', star_star]
      set Q := star (B x 0) * B x' 0 * (B x y * star (B x' y))
      linear_combination (Q * (star (B 0 y) * B 0 y)) * hB 0 0 + Q * hB 0 y
    rw [hf, wcoef_smul, graded x x' v hv, mul_zero]
  obtain ⟨π, hπ⟩ := sign_matrix_perm hs h0 hx0 hg
  exact ⟨π, fun X Y => by rw [hCR, hπ]⟩

/-! ### Step 7: the separated form of every block -/

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **(Lemma 35.8)**: within each residual column, the squared entries of every
middle block have rank-one ratios,
`C_ij((p,x),(r,y))² = κ_ij(p,r) u_{ij,p}(x) u_{ji,r}(y)`. -/
def ColumnSeparation (D : DiagonalHiddenLaw P L X) : Prop :=
  ∀ i j (Z Z' : Fin D.s × Cube D.e) (r : Fin D.s) (y y' : Cube D.e),
    (D.C i j Z (r, y) * D.C i j Z' (r, y')) ^ 2 = (D.C i j Z (r, y') * D.C i j Z' (r, y)) ^ 2

/-- The endpoint phase `α_{ij,p}(x) = C_ij((p,x),(p₀,0)) / C_ij((p,0),(p₀,0))`. -/
def DiagonalHiddenLaw.endpoint (D : DiagonalHiddenLaw P L X) (i j : Fin D.h) (p : Fin D.s)
    (x : Cube D.e) : ℂ :=
  D.C i j (p, x) (D.p₀, 0) / D.C i j (p, 0) (D.p₀, 0)

/-- Every entry of the middle matrices of a diagonal hidden law is nonzero. -/
theorem DiagonalHiddenLaw.C_ne_zero (D : DiagonalHiddenLaw P L X) (i j Z W) : D.C i j Z W ≠ 0 := by
  intro h; have := D.C_unimodular i j Z W; rw [h] at this; simp at this

/-- **(for Theorem 35.1)**: every middle block is
`C_ij((p,x),(r,y)) = A_ij(p,r) α_{ij,p}(x) α_{ji,r}(y) (-1)^{xᵀ P_ij y}` with
`A_ij(p,r) = C_ij((p,0),(r,0))`, `P_ii = I`. -/
theorem DiagonalHiddenLaw.residualForm (D : DiagonalHiddenLaw P L X)
    (hF : OffDiagonalFactor D.toHiddenLaw) (sep : ColumnSeparation D) :
    ∃ perm : Fin D.h → Fin D.h → Equiv.Perm (Fin D.e), (∀ i, perm i i = 1) ∧
      ∀ i j (Z W : Fin D.s × Cube D.e), D.C i j Z W =
        D.C i j (Z.1, 0) (W.1, 0) * D.endpoint i j Z.1 Z.2 * D.endpoint j i W.1 W.2 *
          (-1 : ℂ) ^ (permPairing (perm i j) Z.2 W.2).val := by
  have hsign : ∀ i j, ∃ π : Equiv.Perm (Fin D.e), (i = j → π = 1) ∧
      ∀ Z W, D.C i j Z W * D.C i j (Z.1, 0) (W.1, 0) =
        D.C i j Z (W.1, 0) * D.C i j (Z.1, 0) W * (-1 : ℂ) ^ (permPairing π Z.2 W.2).val := by
    intro i j
    by_cases hij : i = j
    · subst hij
      refine ⟨1, fun _ => rfl, fun Z W => ?_⟩
      simp only [D.diag, add_zero, zero_add]
      rw [i_pow_hamming_add Z.2 W.2]
      have h0 : hamming (0 : Cube D.e) = 0 := hamming_zero
      simp only [h0, pow_zero, mul_one]
      ring
    · obtain ⟨β, β', A, B, hβ, hβ', hA, hB, hg, hf⟩ := hF i j
      obtain ⟨π, hπ⟩ := offDiagonal_sign D.p₀ (D.C i j) β β' A B hβ hβ' hA hB hg hf
        (fun x y => sep i j (D.p₀, x) (D.p₀, 0) D.p₀ y 0)
      exact ⟨π, fun h => absurd h hij, hπ⟩
  choose perm hperm1 hperm using hsign
  refine ⟨perm, fun i => hperm1 i i rfl, fun i j Z W => ?_⟩
  -- independence of the residual base points, from the factor form
  obtain ⟨β, β', A, B, hβ, hβ', hA, hB, -, hf⟩ := hF i j
  have nz : ∀ {z : ℂ}, star z * z = 1 → z ≠ 0 := fun h h0 => by rw [h0] at h; simp at h
  have hrow : D.C i j Z (W.1, 0) * D.C i j (Z.1, 0) (D.p₀, 0) =
      D.C i j Z (D.p₀, 0) * D.C i j (Z.1, 0) (W.1, 0) := by
    simp only [hf]; ring
  have hcol : D.C i j (Z.1, 0) W * D.C j i (W.1, 0) (D.p₀, 0) =
      D.C j i W (D.p₀, 0) * D.C i j (Z.1, 0) (W.1, 0) := by
    have t1 : D.C j i (W.1, 0) (D.p₀, 0) = D.C i j (D.p₀, 0) (W.1, 0) := by
      rw [D.C_transpose i j]; rfl
    have t2 : D.C j i W (D.p₀, 0) = D.C i j (D.p₀, 0) W := by
      rw [D.C_transpose i j]; rfl
    rw [t1, t2]
    simp only [hf]; ring
  have key := hperm i j Z W
  unfold DiagonalHiddenLaw.endpoint
  have n1 := D.C_ne_zero i j (Z.1, 0) (W.1, 0)
  have n2 := D.C_ne_zero i j (Z.1, 0) (D.p₀, 0)
  have n3 := D.C_ne_zero j i (W.1, 0) (D.p₀, 0)
  set A0 := D.C i j (Z.1, 0) (W.1, 0)
  set c1 := D.C i j (Z.1, 0) (D.p₀, 0)
  set c2 := D.C j i (W.1, 0) (D.p₀, 0)
  set sg := (-1 : ℂ) ^ (permPairing (perm i j) Z.2 W.2).val
  rw [show A0 * (D.C i j (Z.1, Z.2) (D.p₀, 0) / c1) * (D.C j i (W.1, W.2) (D.p₀, 0) / c2) * sg =
      (A0 * D.C i j Z (D.p₀, 0) * D.C j i W (D.p₀, 0) * sg) / (c1 * c2) by field_simp,
    eq_div_iff (mul_ne_zero n2 n3)]
  have h : (D.C i j Z W * (c1 * c2) - A0 * D.C i j Z (D.p₀, 0) * D.C j i W (D.p₀, 0) * sg) * A0 = 0 := by
    linear_combination (c1 * c2) * key + (sg * (D.C i j (Z.1, 0) W * c2)) * hrow +
      (sg * (D.C i j Z (D.p₀, 0) * A0)) * hcol
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right n1)

end SymPlGH.Hardness.Ordinary.Chart
