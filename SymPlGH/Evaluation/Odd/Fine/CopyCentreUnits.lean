module

public import SymPlGH.Evaluation.Odd.Fine.HostFlatClosure
public import SymPlGH.Evaluation.Odd.Fine.HostLoopReading

/-!
# The copy of the centre projection is the sum of its units (Lemma 15.17)

See Lemma 15.17.

* `proj_eq_sum_of_orthogonal`: an orthogonal projection `P` whose range is spanned by pairwise orthogonal nonzero
  vectors `v_a` fixed by `P` is `∑ v_a v_aᴴ / ‖v_a‖²`, so `∑ u_a u_aᴴ` for the unit vectors `u_a = v_a / ‖v_a‖`
  (`proj_eq_sum_unit`).
* The copy `Q X` of a Frobenius algebra at a copy `p` (`Q = l(p) r(p) = W Wᴴ`) is an ordinary unital algebra in the
  coordinates `W`, with the product `N = Wᴴ m (W ⊗ W)` and the unit `Wᴴ η`; its left multiplications are the
  compressions `L_N(y) = Wᴴ L(W y) W` (`copyLeft_eq`), multiplicative (`copyLeft_leftAction`) and closed under
  adjoints, since the point adjoint keeps the copy (`copy_pointAdjoint`).
* For a self-adjoint idempotent `Z` commuting with `Q` that fixes the unit and whose fixed vectors are closed under
  the product and the point adjoint, the copy `Wᴴ Z W` is an orthogonal projection (`copyZProj_herm`,
  `copyZProj_idem`), and its fixed vectors are the coordinates of the fixed vectors of `Z` in the copy
  (`mem_copyFixed`). When these commute in the copy (Lemma 15.17; the values of `Z` at the copy commute), their left
  multiplications form a commutative star algebra of matrices (`copyFixedAlgebra`); its minimal projections give
  orthogonal idempotent units `v_a`, orthogonal as vectors, summing to the unit and spanning the fixed vectors
  (`exists_copyUnits`), and `Wᴴ Z W = ∑ u_a u_aᴴ` with `u_a = v_a / ‖v_a‖` (`copyProj_eq_sum_units`).
* At a standard host of the balanced word category, with the closure of `Z` equal to `r` and `Z` neutral at `p`, the
  number of units is `r ⟨1, p 1⟩` (`hostFlat_copy_count_units`, with `copy_count`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Projection

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The squared norm of a column, as a real number. -/
def colNormSq (v : Matrix Y Unit ℂ) : ℝ := ∑ i, ‖v i ()‖ ^ 2

theorem colNormSq_eq (v : Matrix Y Unit ℂ) : (vᴴ * v) () () = (colNormSq v : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colNormSq, Complex.ofReal_sum,
    Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem colNormSq_nonneg (v : Matrix Y Unit ℂ) : 0 ≤ colNormSq v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem colNormSq_pos {v : Matrix Y Unit ℂ} (hv : v ≠ 0) : 0 < colNormSq v := by
  obtain ⟨i, hi⟩ : ∃ i, v i () ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Matrix.ext fun i u => by cases u; simpa using h i)
  have hle : ‖v i ()‖ ^ 2 ≤ colNormSq v :=
    Finset.single_le_sum (f := fun j => ‖v j ()‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  have : 0 < ‖v i ()‖ ^ 2 := by positivity
  linarith

/-- **An orthogonal projection with an orthogonal spanning family of fixed vectors** is the sum of the rank-one
projections onto them. -/
theorem proj_eq_sum_of_orthogonal {P : Matrix Y Y ℂ} (hPh : Pᴴ = P) (hP2 : P * P = P) {n : ℕ}
    (v : Fin n → Matrix Y Unit ℂ) (hfix : ∀ a, P * v a = v a)
    (horth : ∀ a b, a ≠ b → (v a)ᴴ * v b = 0) (hne : ∀ a, v a ≠ 0)
    (hspan : ∀ y : Matrix Y Unit ℂ, P * y = y → ∃ t : Fin n → ℂ, y = ∑ a, t a • v a) :
    P = ∑ a, ((colNormSq (v a) : ℂ))⁻¹ • (v a * (v a)ᴴ) := by
  set P' := ∑ a, ((colNormSq (v a) : ℂ))⁻¹ • (v a * (v a)ᴴ) with hP'
  have hn (a : Fin n) : (colNormSq (v a) : ℂ) ≠ 0 := by exact_mod_cast (colNormSq_pos (hne a)).ne'
  have hvv (a b : Fin n) : (v a)ᴴ * v b = if a = b then (colNormSq (v a) : ℂ) • 1 else 0 := by
    split_ifs with h
    · subst h
      ext i j; cases i; cases j
      rw [colNormSq_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    · exact horth a b h
  have hP'v (b : Fin n) : P' * v b = v b := by
    rw [hP', Matrix.sum_mul]
    simp only [Matrix.smul_mul, Matrix.mul_assoc, hvv]
    rw [Finset.sum_eq_single b]
    · rw [if_pos rfl, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ (hn b), one_smul]
    · intro a _ hab; rw [if_neg hab, Matrix.mul_zero, smul_zero]
    · simp
  have hP'fix : ∀ y : Matrix Y Unit ℂ, P * y = y → P' * y = y := by
    intro y hy
    obtain ⟨t, rfl⟩ := hspan y hy
    rw [Matrix.mul_sum]
    simp only [Matrix.mul_smul, hP'v]
  have h1 : P' * P = P := by
    ext i j
    have hy : P * (P * Matrix.single j () (1 : ℂ)) = P * Matrix.single j () (1 : ℂ) := by
      rw [← Matrix.mul_assoc, hP2]
    have e := congrArg (fun M : Matrix Y Unit ℂ => M i ()) (hP'fix _ hy)
    simpa only [← Matrix.mul_assoc, Matrix.mul_single_apply_same, mul_one] using e
  have h2 : P' * (1 - P) = 0 := by
    rw [hP', Matrix.sum_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    have e : (v a)ᴴ * (1 - P) = 0 := by
      have := congrArg conjTranspose (show (1 - P) * v a = 0 by rw [Matrix.sub_mul, Matrix.one_mul, hfix, sub_self])
      rwa [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hPh, conjTranspose_zero] at this
    rw [Matrix.smul_mul, Matrix.mul_assoc, e, Matrix.mul_zero, smul_zero]
  calc P = P' * P := h1.symm
    _ = P' * P + P' * (1 - P) := by rw [h2, add_zero]
    _ = P' := by rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]

/-- The unit vector of a nonzero column. -/
def colUnit (v : Matrix Y Unit ℂ) : Matrix Y Unit ℂ := ((Real.sqrt (colNormSq v) : ℂ))⁻¹ • v

theorem colUnit_norm {v : Matrix Y Unit ℂ} (hv : v ≠ 0) : (colUnit v)ᴴ * colUnit v = 1 := by
  have hpos := colNormSq_pos hv
  have hs : (Real.sqrt (colNormSq v) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hst : star ((Real.sqrt (colNormSq v) : ℂ))⁻¹ = ((Real.sqrt (colNormSq v) : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt (colNormSq v) : ℂ) * (Real.sqrt (colNormSq v) : ℂ) = (colNormSq v : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
  ext i j; cases i; cases j
  rw [colUnit, conjTranspose_smul, hst, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply,
    colNormSq_eq, smul_eq_mul, Matrix.one_apply_eq, ← mul_inv, hsq, inv_mul_cancel₀ (by exact_mod_cast hpos.ne')]

theorem colUnit_mul (v : Matrix Y Unit ℂ) :
    colUnit v * (colUnit v)ᴴ = ((colNormSq v : ℂ))⁻¹ • (v * vᴴ) := by
  have hst : star ((Real.sqrt (colNormSq v) : ℂ))⁻¹ = ((Real.sqrt (colNormSq v) : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt (colNormSq v) : ℂ) * (Real.sqrt (colNormSq v) : ℂ) = (colNormSq v : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (colNormSq_nonneg v)]
  rw [colUnit, conjTranspose_smul, hst, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, hsq]

/-- **The projection as a sum over unit vectors**: `P = ∑ u_a u_aᴴ`, `u_aᴴ u_a = 1`. -/
theorem proj_eq_sum_unit {P : Matrix Y Y ℂ} (hPh : Pᴴ = P) (hP2 : P * P = P) {n : ℕ}
    (v : Fin n → Matrix Y Unit ℂ) (hfix : ∀ a, P * v a = v a)
    (horth : ∀ a b, a ≠ b → (v a)ᴴ * v b = 0) (hne : ∀ a, v a ≠ 0)
    (hspan : ∀ y : Matrix Y Unit ℂ, P * y = y → ∃ t : Fin n → ℂ, y = ∑ a, t a • v a) :
    P = ∑ a, colUnit (v a) * (colUnit (v a))ᴴ := by
  rw [proj_eq_sum_of_orthogonal hPh hP2 v hfix horth hne hspan]
  simp only [colUnit_mul]

end Projection

section UnitalAlgebra

variable {Y : Type} [Fintype Y] [DecidableEq Y] {N : Matrix Y (Y × Y) ℂ} {u : Matrix Y Unit ℂ}

/-- The left multiplication evaluated at the unit of an algebra with a right unit. -/
theorem leftAction_unit_of (rightUnit : N * insertRightUnit u = 1) (x : Matrix Y Unit ℂ) :
    frobeniusLeftAction N x * u = x := by
  rw [frobeniusLeftAction_at_unit N x u 1 rightUnit, Matrix.one_mul]

/-- **The left multiplication by a product** in a unital associative algebra: `L_(L_a x) = L_a L_x`. -/
theorem leftAction_leftAction_of (leftUnit : N * insertLeftUnit u = 1)
    (rightUnit : N * insertRightUnit u = 1) (assoc : N * multiplyFirstPair N = N * ((1 : Matrix Y Y ℂ) ⊗ₖ N))
    (a x : Matrix Y Unit ℂ) :
    frobeniusLeftAction N (frobeniusLeftAction N a * x) =
      frobeniusLeftAction N a * frobeniusLeftAction N x := by
  have ia := frobeniusLeftAction_intertwines N a assoc
  have ix := frobeniusLeftAction_intertwines N x assoc
  have i2 : IntertwinesRightProduct N (frobeniusLeftAction N a * frobeniusLeftAction N x) := by
    change frobeniusLeftAction N a * frobeniusLeftAction N x * N =
      N * ((frobeniusLeftAction N a * frobeniusLeftAction N x) ⊗ₖ (1 : Matrix Y Y ℂ))
    change frobeniusLeftAction N a * N = N * (frobeniusLeftAction N a ⊗ₖ (1 : Matrix Y Y ℂ)) at ia
    change frobeniusLeftAction N x * N = N * (frobeniusLeftAction N x ⊗ₖ (1 : Matrix Y Y ℂ)) at ix
    rw [Matrix.mul_assoc, ix, ← Matrix.mul_assoc, ia, Matrix.mul_assoc, ← mul_kronecker_mul,
      Matrix.one_mul]
  have e := i2.eq_leftAction leftUnit (Matrix.mul_one _)
  rw [Matrix.mul_assoc, leftAction_unit_of rightUnit] at e
  exact e.symm

end UnitalAlgebra

section Copy

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} {L R : Matrix X X ℂ} {W : Matrix X Y ℂ}
  (iso : Wᴴ * W = 1) (hQ : W * Wᴴ = L * R) (hLh : Lᴴ = L) (hRh : Rᴴ = R)
  (hL2 : L * L = L) (hR2 : R * R = R) (hLR : L * R = R * L)
  (hl : m * (L ⊗ₖ (1 : Matrix X X ℂ)) = L * m) (hr : m * ((1 : Matrix X X ℂ) ⊗ₖ R) = R * m)
  (hbal : m * (R ⊗ₖ (1 : Matrix X X ℂ)) = m * ((1 : Matrix X X ℂ) ⊗ₖ L))
  (laws : SpecialDaggerFrobeniusMatrix m η 1)

/-- **The left multiplication of the copy is the compressed left multiplication**: `L_N(y) = Wᴴ L(W y) W`. -/
theorem copyLeft_eq (y : Matrix Y Unit ℂ) :
    frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) y = Wᴴ * frobeniusLeftAction m (W * y) * W := by
  change Wᴴ * m * (W ⊗ₖ W) * insertLeftUnit y = Wᴴ * (m * insertLeftUnit (W * y)) * W
  rw [Matrix.mul_assoc _ (W ⊗ₖ W), kron_insertLeftUnit]
  simp only [Matrix.mul_assoc]

include iso hQ hL2 hR2 hLR hl hr in
/-- The left multiplication by a vector of the copy keeps the copy: `L(W y) W = W L_N(y)`. -/
theorem leftAction_W (y : Matrix Y Unit ℂ) :
    frobeniusLeftAction m (W * y) * W = W * frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) y := by
  have wm := W_mul_copyMul iso hQ hL2 hR2 hLR hl hr
  change m * insertLeftUnit (W * y) * W = W * (Wᴴ * m * (W ⊗ₖ W) * insertLeftUnit y)
  rw [← Matrix.mul_assoc W, wm, Matrix.mul_assoc m (W ⊗ₖ W), kron_insertLeftUnit]
  simp only [Matrix.mul_assoc]

include hL2 hR2 hLR hl hr hbal in
/-- The left multiplication by a vector of the copy is cut by `L` on both sides and commutes with `R`. -/
theorem copy_leftAction_cut {x : Matrix X Unit ℂ} (hx : L * R * x = x) :
    frobeniusLeftAction m x = L * frobeniusLeftAction m x * L ∧
      frobeniusLeftAction m x * R = R * frobeniusLeftAction m x := by
  constructor
  · calc frobeniusLeftAction m x = m * insertLeftUnit (L * (R * x)) := by
          rw [← Matrix.mul_assoc, hx]; rfl
      _ = L * (m * ((R ⊗ₖ (1 : Matrix X X ℂ)) * insertLeftUnit x)) := by
          rw [← kron_one_insertLeftUnit L, ← Matrix.mul_assoc, hl, Matrix.mul_assoc, kron_one_insertLeftUnit]
      _ = L * frobeniusLeftAction m x * L := by
          rw [← Matrix.mul_assoc m, hbal, Matrix.mul_assoc, one_kron_insertLeftUnit_comm]
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc m]; rfl
  · change m * insertLeftUnit x * R = R * (m * insertLeftUnit x)
    rw [Matrix.mul_assoc, ← one_kron_insertLeftUnit_comm, ← Matrix.mul_assoc, hr, Matrix.mul_assoc]

include hLh hRh hL2 hR2 hLR hl hr hbal in
/-- **The point adjoint keeps the copy**, given `L η = R η`. -/
theorem copy_pointAdjoint (hLη : L * η = R * η) {x : Matrix X Unit ℂ} (hx : L * R * x = x) :
    L * R * frobeniusPointAdjoint m η x = frobeniusPointAdjoint m η x := by
  obtain ⟨hc, hcR⟩ := copy_leftAction_cut hL2 hR2 hLR hl hr hbal hx
  set A := frobeniusLeftAction m x
  have hA : Aᴴ = L * Aᴴ * L := by
    conv_lhs => rw [hc]
    rw [conjTranspose_mul, conjTranspose_mul, hLh, Matrix.mul_assoc]
  have hAR : R * Aᴴ = Aᴴ * R := by
    have := congrArg conjTranspose hcR
    rwa [conjTranspose_mul, conjTranspose_mul, hRh] at this
  have e : Aᴴ * η = L * R * (Aᴴ * η) := by
    calc Aᴴ * η = L * Aᴴ * (L * η) := by rw [← Matrix.mul_assoc, ← hA]
      _ = L * R * (Aᴴ * η) := by
          rw [hLη, ← Matrix.mul_assoc, Matrix.mul_assoc L, ← hAR]; simp only [Matrix.mul_assoc]
  change L * R * (Aᴴ * η) = Aᴴ * η
  rw [← e]

variable {Z : Matrix X X ℂ}

include iso in
/-- **The fixed vectors of the copy of `Z`** are the coordinates of the fixed vectors of `Z` in the copy. -/
theorem mem_copyFixed (hZQ : Z * (W * Wᴴ) = W * Wᴴ * Z) (y : Matrix Y Unit ℂ) :
    Wᴴ * Z * W * y = y ↔ Z * (W * y) = W * y := by
  constructor
  · intro h
    calc Z * (W * y) = Z * (W * Wᴴ * W) * y := by rw [proj_mul_W iso, Matrix.mul_assoc]
      _ = W * (Wᴴ * Z * W * y) := by rw [← Matrix.mul_assoc Z, hZQ]; simp only [Matrix.mul_assoc]
      _ = W * y := by rw [h]
  · intro h
    rw [Matrix.mul_assoc (Wᴴ * Z), Matrix.mul_assoc Wᴴ, h, ← Matrix.mul_assoc, iso, Matrix.one_mul]

include iso hQ in
theorem copyFixed_of_mem (hZQ : Z * (W * Wᴴ) = W * Wᴴ * Z) {x : Matrix X Unit ℂ} (hZ : Z * x = x)
    (hx : L * R * x = x) : Wᴴ * Z * W * (Wᴴ * x) = Wᴴ * x ∧ W * (Wᴴ * x) = x := by
  have hW : W * (Wᴴ * x) = x := by rw [← Matrix.mul_assoc, hQ, hx]
  refine ⟨(mem_copyFixed iso hZQ _).mpr (by rw [hW, hZ]), hW⟩

include iso in
theorem copyZProj_herm (hZh : Zᴴ = Z) : (Wᴴ * Z * W)ᴴ = Wᴴ * Z * W := by
  rw [conjTranspose_mul, conjTranspose_mul, hZh, conjTranspose_conjTranspose, Matrix.mul_assoc]

include iso in
theorem copyZProj_idem (hZ2 : Z * Z = Z) (hZQ : Z * (W * Wᴴ) = W * Wᴴ * Z) :
    Wᴴ * Z * W * (Wᴴ * Z * W) = Wᴴ * Z * W := by
  have e : Wᴴ * (W * Wᴴ) = Wᴴ := by rw [← Matrix.mul_assoc, iso, Matrix.one_mul]
  calc Wᴴ * Z * W * (Wᴴ * Z * W) = Wᴴ * (Z * (W * Wᴴ)) * Z * W := by simp only [Matrix.mul_assoc]
    _ = Wᴴ * Z * W := by rw [hZQ, ← Matrix.mul_assoc, e, Matrix.mul_assoc Wᴴ Z Z, hZ2]

variable (hLη : L * η = R * η) (hZh : Zᴴ = Z) (hZQ : Z * (W * Wᴴ) = W * Wᴴ * Z) (hZη : Z * η = η)
  (hZmul : ∀ a b : Matrix X Unit ℂ, Z * a = a → Z * b = b →
    Z * (frobeniusLeftAction m a * b) = frobeniusLeftAction m a * b)
  (hZstar : ∀ a : Matrix X Unit ℂ, Z * a = a → Z * frobeniusPointAdjoint m η a = frobeniusPointAdjoint m η a)
  (hcomm : ∀ a b : Matrix X Unit ℂ, Z * a = a → L * R * a = a → Z * b = b → L * R * b = b →
    frobeniusLeftAction m a * b = frobeniusLeftAction m b * a)

include iso hQ hL2 hR2 hLR hl hr hZQ hZmul in
theorem copyFixed_mul (a b : Matrix Y Unit ℂ) (ha : a ∈ fixedVectors (Wᴴ * Z * W))
    (hb : b ∈ fixedVectors (Wᴴ * Z * W)) :
    frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) a * b ∈ fixedVectors (Wᴴ * Z * W) := by
  rw [mem_fixedVectors, mem_copyFixed iso hZQ] at ha hb ⊢
  have e : W * (frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) a * b) = frobeniusLeftAction m (W * a) * (W * b) := by
    rw [← Matrix.mul_assoc, ← leftAction_W iso hQ hL2 hR2 hLR hl hr, Matrix.mul_assoc]
  rw [e]
  exact hZmul _ _ ha hb

include iso hQ hL2 hR2 hLR hZQ hZη in
theorem copyFixed_unit : Wᴴ * η ∈ fixedVectors (Wᴴ * Z * W) := by
  rw [mem_fixedVectors, mem_copyFixed iso hZQ, ← Matrix.mul_assoc W, ← Matrix.mul_assoc Z, hZQ, Matrix.mul_assoc,
    hZη]

include iso hQ hLh hRh hL2 hR2 hLR hl hr hbal laws hLη hZQ hZstar in
/-- The adjoint of a left multiplication of the copy by a fixed vector is one. -/
theorem copyFixed_star (a : Matrix Y Unit ℂ) (ha : a ∈ fixedVectors (Wᴴ * Z * W)) :
    Wᴴ * frobeniusPointAdjoint m η (W * a) ∈ fixedVectors (Wᴴ * Z * W) ∧
      (frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) a)ᴴ =
        frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) (Wᴴ * frobeniusPointAdjoint m η (W * a)) := by
  rw [mem_fixedVectors, mem_copyFixed iso hZQ] at ha
  have hWa : L * R * (W * a) = W * a := by rw [← hQ, ← Matrix.mul_assoc, proj_mul_W iso]
  have hs := copy_pointAdjoint hLh hRh hL2 hR2 hLR hl hr hbal hLη hWa
  obtain ⟨hfix, hW⟩ := copyFixed_of_mem iso hQ hZQ (hZstar _ ha) hs
  refine ⟨hfix, ?_⟩
  rw [copyLeft_eq, copyLeft_eq, hW, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    leftAction_conjTranspose laws, Matrix.mul_assoc]

include iso hQ hLh hRh hL2 hR2 hLR hl hr hbal laws hZQ hcomm in
theorem copyFixed_comm (a b : Matrix Y Unit ℂ) (ha : a ∈ fixedVectors (Wᴴ * Z * W))
    (hb : b ∈ fixedVectors (Wᴴ * Z * W)) :
    frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) a * frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) b =
      frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) b * frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) a := by
  have lu := copyMul_leftUnit iso hQ hLh hL2 hl hbal laws
  have ru := copyMul_rightUnit iso hQ hRh hR2 hLR hr hbal laws
  have asc := copyMul_assoc iso hQ hL2 hR2 hLR hl hr laws
  rw [mem_fixedVectors, mem_copyFixed iso hZQ] at ha hb
  have hWa : L * R * (W * a) = W * a := by rw [← hQ, ← Matrix.mul_assoc, proj_mul_W iso]
  have hWb : L * R * (W * b) = W * b := by rw [← hQ, ← Matrix.mul_assoc, proj_mul_W iso]
  have e : frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) a * b = frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) b * a := by
    rw [copyLeft_eq, copyLeft_eq, Matrix.mul_assoc, Matrix.mul_assoc, hcomm _ _ ha hWa hb hWb]
    simp only [Matrix.mul_assoc]
  rw [← leftAction_leftAction_of lu ru asc, ← leftAction_leftAction_of lu ru asc, e]

include iso hQ hLh hRh hL2 hR2 hLR hl hr hbal laws hLη hZQ hZη hZmul hZstar in
/-- **The left multiplications of the copy by the fixed vectors** form a star subalgebra of the matrices. -/
def copyFixedAlgebra : StarSubalgebra ℂ (Matrix Y Y ℂ) where
  carrier := {M | ∃ a ∈ fixedVectors (Wᴴ * Z * W), frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) a = M}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, copyFixed_mul iso hQ hL2 hR2 hLR hl hr hZQ hZmul a b ha hb,
      leftAction_leftAction_of (copyMul_leftUnit iso hQ hLh hL2 hl hbal laws)
        (copyMul_rightUnit iso hQ hRh hR2 hLR hr hbal laws) (copyMul_assoc iso hQ hL2 hR2 hLR hl hr laws) a b⟩
  one_mem' := ⟨_, copyFixed_unit iso hQ hL2 hR2 hLR hZQ hZη, copyMul_leftUnit iso hQ hLh hL2 hl hbal laws⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, Submodule.add_mem _ ha hb, leftAction_add a b⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, leftAction_zero⟩
  algebraMap_mem' t := ⟨t • (Wᴴ * η), Submodule.smul_mem _ t (copyFixed_unit iso hQ hL2 hR2 hLR hZQ hZη), by
    rw [leftAction_smul, show frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) (Wᴴ * η) = 1 from
      copyMul_leftUnit iso hQ hLh hL2 hl hbal laws, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨h1, h2⟩ := copyFixed_star iso hQ hLh hRh hL2 hR2 hLR hl hr hbal laws hLη hZQ hZstar a ha
    exact ⟨_, h1, h2.symm⟩

include iso hQ hLh hRh hL2 hR2 hLR hl hr hbal laws hLη hZQ hZη hZmul hZstar hcomm in
/-- **The units of the copy of `Z`** (Lemma 15.17): orthogonal self-adjoint idempotent left
multiplications by fixed vectors `v_a`, summing to the unit, pairwise orthogonal and nonzero as vectors, spanning
the fixed vectors of `Wᴴ Z W`. -/
theorem exists_copyUnits :
    ∃ (n : ℕ) (v : Fin n → Matrix Y Unit ℂ), (∀ a, Wᴴ * Z * W * v a = v a) ∧
      (∀ a, (frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) (v a))ᴴ = frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) (v a)) ∧
      (∀ a b, frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) (v a) * frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) (v b) =
        if a = b then frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) (v a) else 0) ∧
      ∑ a, v a = Wᴴ * η ∧ (∀ a b, a ≠ b → (v a)ᴴ * v b = 0) ∧ (∀ a, v a ≠ 0) ∧
      ∀ y : Matrix Y Unit ℂ, Wᴴ * Z * W * y = y → ∃ t : Fin n → ℂ, y = ∑ a, t a • v a := by
  set S := copyFixedAlgebra iso hQ hLh hRh hL2 hR2 hLR hl hr hbal laws hLη hZQ hZη hZmul hZstar
  have ru := copyMul_rightUnit iso hQ hRh hR2 hLR hr hbal laws
  have hScomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact copyFixed_comm iso hQ hLh hRh hL2 hR2 hLR hl hr hbal laws hZQ hcomm a b ha hb
  obtain ⟨n, p, hpS, hherm, hpp, hne, hsum, hspan⟩ :=
    SymPlGH.Evaluation.Odd.Selection.exists_blockUnits_of_commute S hScomm
  choose v hvV hvp using fun a => (show p a ∈ S from hpS a)
  have hval (a : Fin n) : p a * (Wᴴ * η) = v a := by rw [← hvp, leftAction_unit_of ru]
  refine ⟨n, v, hvV, fun a => by rw [hvp, hherm], fun a b => by rw [hvp, hvp, hpp], ?_, ?_, ?_, ?_⟩
  · simp only [← hval, ← Matrix.sum_mul, hsum, Matrix.one_mul]
  · intro a b hab
    rw [← hval, ← hval, conjTranspose_mul, hherm, Matrix.mul_assoc, ← Matrix.mul_assoc (p a), hpp, if_neg hab,
      Matrix.zero_mul, Matrix.mul_zero]
  · intro a h
    exact hne a (by rw [← hvp, h, leftAction_zero])
  · intro y hy
    obtain ⟨t, ht⟩ := hspan _ (show frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) y ∈ S from ⟨y, hy, rfl⟩)
    refine ⟨t, ?_⟩
    rw [← leftAction_unit_of ru y, ht, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mul, hval]

include iso hQ hLh hRh hL2 hR2 hLR hl hr hbal laws hLη hZh hZQ hZη hZmul hZstar hcomm in
/-- **The copy of `Z` is the sum of the projections onto its normalised units** (Lemma 15.17): `Wᴴ Z W = ∑ u_a u_aᴴ`
with `u_a = v_a / ‖v_a‖`, `u_aᴴ u_a = 1`. -/
theorem copyProj_eq_sum_units (hZ2 : Z * Z = Z) :
    ∃ (n : ℕ) (v : Fin n → Matrix Y Unit ℂ), (∀ a, Wᴴ * Z * W * v a = v a) ∧
      (∀ a b, frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) (v a) * frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) (v b) =
        if a = b then frobeniusLeftAction (Wᴴ * m * (W ⊗ₖ W)) (v a) else 0) ∧
      ∑ a, v a = Wᴴ * η ∧ (∀ a, (colUnit (v a))ᴴ * colUnit (v a) = 1) ∧
      Wᴴ * Z * W = ∑ a, colUnit (v a) * (colUnit (v a))ᴴ := by
  obtain ⟨n, v, hfix, -, hidem, hsum, horth, hne, hspan⟩ :=
    exists_copyUnits iso hQ hLh hRh hL2 hR2 hLR hl hr hbal laws hLη hZQ hZη hZmul hZstar hcomm
  exact ⟨n, v, hfix, hidem, hsum, fun a => colUnit_norm (hne a),
    proj_eq_sum_unit (copyZProj_herm iso hZh) (copyZProj_idem iso hZ2 hZQ) v hfix horth hne hspan⟩

end Copy

section HostFlat

open CategoryTheory MonoidalCategory MulOpposite SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger A) Γ)

/-- **The block count at one copy by the units of the copy of `Z`** (Lemma 15.17): if the
closure of `Z` is `r` on the component and `Z` is neutral at the copy `p`, and the flat `Z` is a self-adjoint
idempotent fixing the unit, with fixed vectors closed under the product and the point adjoint and commuting at the
copy, then the copy of `Z` is `∑ u_a u_aᴴ` over the normalised units `v_a` of its fixed vectors, and
`r ⟨1, p 1⟩` is their number. -/
theorem hostFlat_copy_count_units (laws : Hs.FrobeniusLaws) (hstd : Hs.FlatStandard) (Zm : Hs.H ⟶ Hs.H) (r : ℂ)
    (hcl : mat (BalObj.hom (frobeniusClosure (BalObj.monoidalDagger A) Hs.mul Hs.unit Zm)) = r • 1)
    {p : K} (hp2 : p * p = p) (hps : star p = p) (hneutral : Hs.H.bo.bim.left p * mat (BalObj.hom Zm) =
      Hs.H.bo.bim.right (op p) * mat (BalObj.hom Zm))
    {Y : Type} [Fintype Y] [DecidableEq Y] {W : Matrix Hs.H.bo.bim.ι Y ℂ} (iso : Wᴴ * W = 1)
    (hQ : W * Wᴴ = Hs.H.bo.bim.left p * Hs.H.bo.bim.right (op p))
    (hZh : (mat (BalObj.hom Zm))ᴴ = mat (BalObj.hom Zm))
    (hZ2 : mat (BalObj.hom Zm) * mat (BalObj.hom Zm) = mat (BalObj.hom Zm))
    (hZη : mat (BalObj.hom Zm) * hostFlatUnit Hs = hostFlatUnit Hs)
    (hZmul : ∀ a b : Matrix Hs.H.bo.bim.ι Unit ℂ, mat (BalObj.hom Zm) * a = a → mat (BalObj.hom Zm) * b = b →
      mat (BalObj.hom Zm) * (frobeniusLeftAction (hostFlatMul Hs) a * b) =
        frobeniusLeftAction (hostFlatMul Hs) a * b)
    (hZstar : ∀ a : Matrix Hs.H.bo.bim.ι Unit ℂ, mat (BalObj.hom Zm) * a = a →
      mat (BalObj.hom Zm) * frobeniusPointAdjoint (hostFlatMul Hs) (hostFlatUnit Hs) a =
        frobeniusPointAdjoint (hostFlatMul Hs) (hostFlatUnit Hs) a)
    (hcomm : ∀ a b : Matrix Hs.H.bo.bim.ι Unit ℂ, mat (BalObj.hom Zm) * a = a → W * Wᴴ * a = a →
      mat (BalObj.hom Zm) * b = b → W * Wᴴ * b = b →
      frobeniusLeftAction (hostFlatMul Hs) a * b = frobeniusLeftAction (hostFlatMul Hs) b * a) :
    ∃ (n : ℕ) (v : Fin n → Matrix Y Unit ℂ), (∀ a, Wᴴ * mat (BalObj.hom Zm) * W * v a = v a) ∧
      (∀ a b, frobeniusLeftAction (Wᴴ * hostFlatMul Hs * (W ⊗ₖ W)) (v a) *
          frobeniusLeftAction (Wᴴ * hostFlatMul Hs * (W ⊗ₖ W)) (v b) =
        if a = b then frobeniusLeftAction (Wᴴ * hostFlatMul Hs * (W ⊗ₖ W)) (v a) else 0) ∧
      ∑ a, v a = Wᴴ * hostFlatUnit Hs ∧ (∀ a, (colUnit (v a))ᴴ * colUnit (v a) = 1) ∧
      Wᴴ * mat (BalObj.hom Zm) * W = ∑ a, colUnit (v a) * (colUnit (v a))ᴴ ∧
      r * ((refOne F)ᴴ * ((unitObj F).bim.left p * refOne F)) () () = n := by
  have hZQ : mat (BalObj.hom Zm) * (W * Wᴴ) = W * Wᴴ * mat (BalObj.hom Zm) := by
    have hl := (BalObj.hom Zm).left_comm p
    have hr := (BalObj.hom Zm).right_comm (op p)
    rw [hQ, ← Matrix.mul_assoc, hl, Matrix.mul_assoc, hr, Matrix.mul_assoc]
  have hcomm' : ∀ a b : Matrix Hs.H.bo.bim.ι Unit ℂ, mat (BalObj.hom Zm) * a = a →
      Hs.H.bo.bim.left p * Hs.H.bo.bim.right (op p) * a = a → mat (BalObj.hom Zm) * b = b →
      Hs.H.bo.bim.left p * Hs.H.bo.bim.right (op p) * b = b →
      frobeniusLeftAction (hostFlatMul Hs) a * b = frobeniusLeftAction (hostFlatMul Hs) b * a := by
    rw [← hQ]; exact hcomm
  obtain ⟨n, v, hfix, hidem, hsum, hnorm, hspan⟩ := copyProj_eq_sum_units iso hQ
    (by rw [← Hs.H.bo.bim.left_star, hps]) (by rw [← Hs.H.bo.bim.right_star, hps])
    (by rw [← map_mul, hp2]) (by rw [← map_mul, ← op_mul, hp2]) (Hs.H.bo.bim.commute p p)
    (hostFlat_left_kron_one Hs laws p) (hostFlat_one_kron_right Hs laws p) (hostFlat_balanced Hs p)
    (hostFlat_laws Hs laws) (hostFlat_left_eq_right Hs laws p) hZh hZQ hZη hZmul hZstar hcomm' hZ2
  refine ⟨n, v, hfix, hidem, hsum, hnorm, hspan, ?_⟩
  rw [copy_count Hs laws hstd Zm r hcl hp2 hneutral hQ (fun a => colUnit (v a)) hnorm hspan, Fintype.card_fin]

end HostFlat

end SymPlGH.Evaluation.Odd.Fine
