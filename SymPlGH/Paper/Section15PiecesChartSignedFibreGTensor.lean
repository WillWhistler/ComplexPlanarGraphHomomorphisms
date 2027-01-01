module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreTensor

/-!
# The graded product of a superalgebra with the super-opposite of another (Lemma 15.72, Step 8)

For finite `*`-superalgebras `B` and `B'`, the graded product `B ⊗ B'^{sop}` of `B` with the super-opposite of `B'`,
`(x ⊗ y)(x' ⊗ y') = (-1)^{|y|(|x'| + |y'|)} x x' ⊗ y' y` (the product `gMulL` of Step 8), is a finite `*`-superalgebra
in the product coordinates: the parity is `γ ⊗ γ'`, the unit `u ⊗ u'`, the star
`(x ⊗ y)^* = (-1)^{|x||y| + |y|} x^* ⊗ y^*`, the trace `τ ⊗ τ'`, and the product coordinates are orthonormal for its
form. The sign `(-1)^{|y|}` makes the star of the super-opposite one for which the trace form stays positive.

* `IsHom`, `tensor_induction`: homogeneous vectors; a property closed under sums that holds at the multiples of the
  tensors of homogeneous vectors holds everywhere;
* `tmul_pure`, `tst_pure`, `gParity_pure`, `τP_pure`: the product, the star, the parity and the trace at such tensors;
* `tmul_assoc`, `tst_tmul`, `tst_tst`, `gParity_tst`, `τP_tmul_comm`, `τP_form`: the laws of a `*`-superalgebra;
* `gTensorAlg B B'`: **the graded product as a finite `*`-superalgebra**, on `Fin (B.N * B'.N)`;
* `gTensorEquiv`: its coordinates as those of `B ⊗ B'`; `gTensorAlg_mul`, `gTensorAlg_γ`, `gTensorAlg_u`: the product
  is `gMulL`, the parity `γ ⊗ γ'`, the unit `u ⊗ u'`;
* `gTensorAlg_gradedSimple`: **the graded product of two graded-simple algebras is graded-simple**, of dimension
  `B.N · B'.N`.

Paper: Lemma 15.72 (Step 8, the product of the two actions: `𝖠` is the product of the two summands, the first with the
opposite product; Step 9).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped BigOperators Kronecker

/-! ### Homogeneous vectors -/

/-- The sign `(-1)^a` of a parity. -/
def pSign (a : Bool) : ℂ := if a then -1 else 1

theorem star_pSign (a : Bool) : star (pSign a) = pSign a := by cases a <;> simp [pSign]

theorem pSign_xor (a a' : Bool) : pSign (xor a a') = pSign a * pSign a' := by
  cases a <;> cases a' <;> norm_num [pSign]

/-- A homogeneous vector of parity `a`: `γ x = (-1)^a x`. -/
abbrev IsHom (A : FinSuperStarAlgebra) (a : Bool) (x : Fin A.N → ℂ) : Prop := A.γ *ᵥ x = pSign a • x

variable {A : FinSuperStarAlgebra}

theorem isHom_ev (x : Fin A.N → ℂ) : IsHom A false (A.ev x) := by
  rw [IsHom, γ_ev]; simp [pSign]

theorem isHom_od (x : Fin A.N → ℂ) : IsHom A true (A.od x) := by
  rw [IsHom, γ_od]; simp [pSign]

theorem isHom_u : IsHom A false A.u := by rw [IsHom, γ_u]; simp [pSign]

theorem isHom_mul {a a' : Bool} {x x' : Fin A.N → ℂ} (hx : IsHom A a x) (hx' : IsHom A a' x') :
    IsHom A (xor a a') (A.mul x x') := by
  rw [IsHom, γ_mul, hx, hx', smul_mul, mul_smul, smul_smul, pSign_xor, mul_comm]

theorem isHom_sstar {a : Bool} {x : Fin A.N → ℂ} (hx : IsHom A a x) : IsHom A a (A.sstar x) := by
  rw [IsHom, γ_sstar, hx, sstar_smul, star_pSign]

theorem ev_of_isHom {a : Bool} {x : Fin A.N → ℂ} (hx : IsHom A a x) : A.ev x = if a then 0 else x := by
  cases a
  · exact ev_of_even (by rw [hx]; simp [pSign])
  · exact ev_of_odd (by rw [hx]; simp [pSign])

theorem od_of_isHom {a : Bool} {x : Fin A.N → ℂ} (hx : IsHom A a x) : A.od x = if a then x else 0 := by
  cases a
  · exact od_of_even (by rw [hx]; simp [pSign])
  · exact od_of_odd (by rw [hx]; simp [pSign])

/-- The inner product of homogeneous vectors of different parities vanishes. -/
theorem inner_isHom_ne {a a' : Bool} {x x' : Fin A.N → ℂ} (hx : IsHom A a x) (hx' : IsHom A a' x')
    (h : a ≠ a') : inner x x' = 0 := by
  have e := γ_inner (A := A) x x'
  rw [hx, hx', inner_smul_left', inner_smul_right', star_pSign] at e
  have hs : pSign a' = -pSign a := by cases a <;> cases a' <;> simp_all [pSign]
  rw [hs] at e
  have ha : pSign a ≠ 0 := by cases a <;> norm_num [pSign]
  have : (2 * pSign a) * inner x x' = 0 := by linear_combination e
  exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero ha)

/-- The trace of an odd homogeneous vector vanishes. -/
theorem τ_isHom_true {x : Fin A.N → ℂ} (hx : IsHom A true x) : A.τ x = 0 :=
  inner_isHom_ne isHom_u hx (by decide)

/-! ### The graded product on the product coordinates -/

variable {B B' : FinSuperStarAlgebra}

/-- A vector is the combination of the basis vectors. -/
theorem vec_eq_sum_single' {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) :
    z = ∑ i, z i • (Pi.single i 1 : ι → ℂ) := by
  funext k; simp [Finset.sum_apply, Pi.single_apply]

/-- **The tensor induction**: a property of the vectors of `B ⊗ B'` closed under sums, true at `0` and at the multiples
of the tensors of homogeneous vectors, holds everywhere. -/
theorem tensor_induction {Q : (Fin B.N × Fin B'.N → ℂ) → Prop} (h0 : Q 0)
    (hadd : ∀ z w, Q z → Q w → Q (z + w))
    (hpure : ∀ (c : ℂ) (a b : Bool) (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ), IsHom B a x → IsHom B' b y →
      Q (c • vecTensor x y)) (z : Fin B.N × Fin B'.N → ℂ) : Q z := by
  rw [vec_eq_sum_vecTensor z]
  refine Finset.sum_induction _ Q hadd h0 fun p _ => ?_
  rw [← ev_add_od (Pi.single p.1 (1 : ℂ) : Fin B.N → ℂ), ← ev_add_od (Pi.single p.2 (1 : ℂ) : Fin B'.N → ℂ),
    vecTensor_add_left, vecTensor_add_right, vecTensor_add_right, smul_add, smul_add, smul_add]
  exact hadd _ _ (hadd _ _ (hpure _ _ _ _ _ (isHom_ev _) (isHom_ev _)) (hpure _ _ _ _ _ (isHom_ev _) (isHom_od _)))
    (hadd _ _ (hpure _ _ _ _ _ (isHom_od _) (isHom_ev _)) (hpure _ _ _ _ _ (isHom_od _) (isHom_od _)))

variable (B B') in
/-- The product of the graded product: `z · w = gMulL z w`. -/
def tmul (z w : Fin B.N × Fin B'.N → ℂ) : Fin B.N × Fin B'.N → ℂ := gMulL B B' z *ᵥ w

theorem gMulL_add (z z' : Fin B.N × Fin B'.N → ℂ) : gMulL B B' (z + z') = gMulL B B' z + gMulL B B' z' :=
  (gMulLLin B B').map_add z z'

theorem gMulL_smul' (c : ℂ) (z : Fin B.N × Fin B'.N → ℂ) : gMulL B B' (c • z) = c • gMulL B B' z :=
  (gMulLLin B B').map_smul c z

theorem gMulL_sum {ι : Type} (s : Finset ι) (f : ι → Fin B.N × Fin B'.N → ℂ) :
    gMulL B B' (∑ i ∈ s, f i) = ∑ i ∈ s, gMulL B B' (f i) :=
  map_sum (gMulLLin B B') f s

theorem tmul_add_left (z z' w : Fin B.N × Fin B'.N → ℂ) : tmul B B' (z + z') w = tmul B B' z w + tmul B B' z' w := by
  simp only [tmul, gMulL_add, add_mulVec]

theorem tmul_add_right (z w w' : Fin B.N × Fin B'.N → ℂ) : tmul B B' z (w + w') = tmul B B' z w + tmul B B' z w' := by
  simp only [tmul, mulVec_add]

theorem tmul_smul_left (c : ℂ) (z w : Fin B.N × Fin B'.N → ℂ) : tmul B B' (c • z) w = c • tmul B B' z w := by
  simp only [tmul, gMulL_smul', smul_mulVec]

theorem tmul_smul_right (c : ℂ) (z w : Fin B.N × Fin B'.N → ℂ) : tmul B B' z (c • w) = c • tmul B B' z w := by
  simp only [tmul, mulVec_smul]

theorem tmul_zero_left (w : Fin B.N × Fin B'.N → ℂ) : tmul B B' 0 w = 0 := by
  have := tmul_smul_left (B := B) (B' := B') 0 0 w
  simpa using this

theorem tmul_zero_right (z : Fin B.N × Fin B'.N → ℂ) : tmul B B' z 0 = 0 := by
  simp [tmul]

/-- The sign of the graded product at homogeneous tensors. -/
def gSign (b a' b' : Bool) : ℂ := if b then pSign a' * pSign b' else 1

/-- **The graded product at homogeneous tensors**: `(x ⊗ y)(x' ⊗ y') = ± x x' ⊗ y' y`. -/
theorem tmul_pure {b a' b' : Bool} (x : Fin B.N → ℂ) {x' : Fin B.N → ℂ} {y y' : Fin B'.N → ℂ} (hy : IsHom B' b y)
    (hx' : IsHom B a' x') (hy' : IsHom B' b' y') (c c' : ℂ) :
    tmul B B' (c • vecTensor x y) (c' • vecTensor x' y') =
      (c * c' * gSign b a' b') • vecTensor (B.mul x x') (B'.mul y' y) := by
  rw [tmul_smul_left, tmul_smul_right, smul_smul, tmul, gMulL_vecTensor, gLeft_mulVec_vecTensor,
    GradedStarBimodule.gprod, ev_of_isHom hy, od_of_isHom hy, hx', hy']
  cases b
  · simp only [Bool.false_eq_true, ite_false, gSign, mul_one, mul_zero]
    funext p
    simp [vecTensor]
  · simp only [ite_true, gSign, mul_zero, mul_smul, smul_mul]
    funext p
    simp [vecTensor]
    ring

variable (B B') in
/-- The sign operator `(-1)^{|x||y|}`: `(1 + γ ⊗ 1 + 1 ⊗ γ' - γ ⊗ γ') / 2`. -/
def sgnMat : Matrix (Fin B.N × Fin B'.N) (Fin B.N × Fin B'.N) ℂ :=
  (1 / 2 : ℂ) • (1 + B.γ ⊗ₖ (1 : Matrix (Fin B'.N) (Fin B'.N) ℂ) + (1 : Matrix (Fin B.N) (Fin B.N) ℂ) ⊗ₖ B'.γ -
    B.γ ⊗ₖ B'.γ)

variable (B B') in
/-- The star matrix of the graded product: `(-1)^{|x||y|} st ⊗ γ' st'`. -/
def tstMat : Matrix (Fin B.N × Fin B'.N) (Fin B.N × Fin B'.N) ℂ := sgnMat B B' * (B.st ⊗ₖ (B'.γ * B'.st))

variable (B B') in
/-- The star of the graded product. -/
def tst (z : Fin B.N × Fin B'.N → ℂ) : Fin B.N × Fin B'.N → ℂ := tstMat B B' *ᵥ star z

theorem tst_add (z w : Fin B.N × Fin B'.N → ℂ) : tst B B' (z + w) = tst B B' z + tst B B' w := by
  simp only [tst, star_add, mulVec_add]

theorem tst_zero : tst B B' 0 = 0 := by simp [tst]

/-- The sign of the star at homogeneous tensors, `(-1)^{|x||y| + |y|}`. -/
def stSign (a b : Bool) : ℂ := (if a && b then -1 else 1) * pSign b

theorem sgnMat_mulVec_isHom {a b : Bool} {x : Fin B.N → ℂ} {y : Fin B'.N → ℂ} (hx : IsHom B a x)
    (hy : IsHom B' b y) :
    sgnMat B B' *ᵥ vecTensor x y = (if a && b then -1 else 1 : ℂ) • vecTensor x y := by
  simp only [sgnMat, smul_mulVec, sub_mulVec, add_mulVec, one_mulVec, kron_mulVec_vecTensor, hx, hy]
  funext p
  cases a <;> cases b <;> simp [vecTensor, pSign] <;> ring

/-- **The star at homogeneous tensors**: `(c x ⊗ y)^* = c̄ (-1)^{|x||y| + |y|} x^* ⊗ y^*`. -/
theorem tst_pure {a b : Bool} {x : Fin B.N → ℂ} {y : Fin B'.N → ℂ} (hx : IsHom B a x) (hy : IsHom B' b y) (c : ℂ) :
    tst B B' (c • vecTensor x y) = (star c * stSign a b) • vecTensor (B.sstar x) (B'.sstar y) := by
  have hs : star (c • vecTensor x y) = star c • vecTensor (star x) (star y) := by
    funext p; simp [vecTensor, mul_comm]
  have hy2 : B'.γ *ᵥ B'.sstar y = pSign b • B'.sstar y := isHom_sstar hy
  rw [tst, tstMat, hs, mulVec_smul, ← mulVec_mulVec, kron_mulVec_vecTensor, ← mulVec_mulVec]
  change star c • (sgnMat B B' *ᵥ vecTensor (B.sstar x) (B'.γ *ᵥ B'.sstar y)) = _
  rw [hy2, vecTensor_smul_right, mulVec_smul, sgnMat_mulVec_isHom (isHom_sstar hx) (isHom_sstar hy), smul_smul,
    smul_smul, stSign]
  congr 1
  ring

/-- The parity at homogeneous tensors. -/
theorem gParity_pure {a b : Bool} {x : Fin B.N → ℂ} {y : Fin B'.N → ℂ} (hx : IsHom B a x) (hy : IsHom B' b y)
    (c : ℂ) : gParity B B' *ᵥ (c • vecTensor x y) = (c * (pSign a * pSign b)) • vecTensor x y := by
  rw [mulVec_smul, gParity_mulVec_vecTensor, hx, hy, vecTensor_smul_left, vecTensor_smul_right, smul_smul,
    smul_smul]
  congr 1
  ring

variable (B B') in
/-- The unit of the graded product, `u ⊗ u'`. -/
abbrev uP : Fin B.N × Fin B'.N → ℂ := vecTensor B.u B'.u

variable (B B') in
/-- The trace of the graded product, `τ ⊗ τ'`. -/
def τP (z : Fin B.N × Fin B'.N → ℂ) : ℂ := star (uP B B') ⬝ᵥ z

theorem τP_zero : τP B B' 0 = 0 := by simp [τP]

theorem τP_add (z w : Fin B.N × Fin B'.N → ℂ) : τP B B' (z + w) = τP B B' z + τP B B' w := by
  simp only [τP, dotProduct_add]

theorem τP_pure (c : ℂ) (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) :
    τP B B' (c • vecTensor x y) = c * (B.τ x * B'.τ y) := by
  rw [τP, dotProduct_smul, smul_eq_mul]
  congr 1
  exact inner_vecTensor B.u x B'.u y

/-! ### The laws -/

theorem gSign_assoc (b a' b' a'' b'' : Bool) :
    gSign b a' b' * gSign (xor b' b) a'' b'' = gSign b' a'' b'' * gSign b (xor a' a'') (xor b'' b') := by
  cases b <;> cases a' <;> cases b' <;> cases a'' <;> cases b'' <;> norm_num [gSign, pSign]

/-- **The product is associative.** -/
theorem tmul_assoc (z w v : Fin B.N × Fin B'.N → ℂ) :
    tmul B B' (tmul B B' z w) v = tmul B B' z (tmul B B' w v) := by
  induction z using tensor_induction with
  | h0 => simp [tmul_zero_left]
  | hadd z z' hz hz' => rw [tmul_add_left, tmul_add_left, tmul_add_left, hz, hz']
  | hpure c a b x y hx hy =>
    induction w using tensor_induction with
    | h0 => simp [tmul_zero_left, tmul_zero_right]
    | hadd w w' hw hw' => rw [tmul_add_right, tmul_add_left, hw, hw', tmul_add_left, tmul_add_right]
    | hpure c' a' b' x' y' hx' hy' =>
      induction v using tensor_induction with
      | h0 => simp [tmul_zero_right]
      | hadd v v' hv hv' => rw [tmul_add_right, tmul_add_right, tmul_add_right, hv, hv']
      | hpure c'' a'' b'' x'' y'' hx'' hy'' =>
        rw [tmul_pure x hy hx' hy', tmul_pure _ (isHom_mul hy' hy) hx'' hy'', tmul_pure x' hy' hx'' hy'',
          tmul_pure x hy (isHom_mul hx' hx'') (isHom_mul hy'' hy'), mul_assoc', mul_assoc']
        congr 1
        linear_combination (c * c' * c'') * gSign_assoc b a' b' a'' b''

/-- The unit is a left unit. -/
theorem tmul_unit_left (w : Fin B.N × Fin B'.N → ℂ) : tmul B B' (uP B B') w = w := by
  induction w using tensor_induction with
  | h0 => exact tmul_zero_right _
  | hadd w w' hw hw' => rw [tmul_add_right, hw, hw']
  | hpure c a b x y hx hy =>
    have e := tmul_pure (B := B) (B' := B') B.u isHom_u hx hy 1 c
    rw [one_smul] at e
    rw [e, one_mul', mul_one']
    simp [gSign]

/-- The unit is a right unit. -/
theorem tmul_unit_right (z : Fin B.N × Fin B'.N → ℂ) : tmul B B' z (uP B B') = z := by
  induction z using tensor_induction with
  | h0 => exact tmul_zero_left _
  | hadd z z' hz hz' => rw [tmul_add_left, hz, hz']
  | hpure c a b x y hx hy =>
    have e := tmul_pure (B := B) (B' := B') x hy isHom_u isHom_u c 1
    rw [one_smul] at e
    rw [e, mul_one', one_mul']
    congr 1
    cases b <;> simp [gSign, pSign]

/-- The parity is multiplicative. -/
theorem gParity_tmul (z w : Fin B.N × Fin B'.N → ℂ) :
    gParity B B' *ᵥ tmul B B' z w = tmul B B' (gParity B B' *ᵥ z) (gParity B B' *ᵥ w) := by
  induction z using tensor_induction with
  | h0 => simp [tmul_zero_left]
  | hadd z z' hz hz' => rw [tmul_add_left, mulVec_add, hz, hz', mulVec_add, tmul_add_left]
  | hpure c a b x y hx hy =>
    induction w using tensor_induction with
    | h0 => simp [tmul_zero_right]
    | hadd w w' hw hw' => rw [tmul_add_right, mulVec_add, hw, hw', mulVec_add, tmul_add_right]
    | hpure c' a' b' x' y' hx' hy' =>
      rw [tmul_pure x hy hx' hy', gParity_pure (isHom_mul hx hx') (isHom_mul hy' hy), gParity_pure hx hy,
        gParity_pure hx' hy', tmul_pure x hy hx' hy', pSign_xor, pSign_xor]
      congr 1
      ring

theorem stSign_mul (a b a' b' : Bool) :
    gSign b a' b' * stSign (xor a a') (xor b' b) = stSign a' b' * stSign a b * gSign b' a b := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> norm_num [gSign, pSign, stSign]

theorem star_gSign (b a' b' : Bool) : star (gSign b a' b') = gSign b a' b' := by
  cases b <;> cases a' <;> cases b' <;> simp [gSign, pSign]

theorem star_stSign (a b : Bool) : star (stSign a b) = stSign a b := by
  cases a <;> cases b <;> simp [stSign, pSign]

/-- **The star reverses products.** -/
theorem tst_tmul (z w : Fin B.N × Fin B'.N → ℂ) :
    tst B B' (tmul B B' z w) = tmul B B' (tst B B' w) (tst B B' z) := by
  induction z using tensor_induction with
  | h0 => simp [tmul_zero_left, tmul_zero_right, tst_zero]
  | hadd z z' hz hz' => rw [tmul_add_left, tst_add, hz, hz', tst_add, tmul_add_right]
  | hpure c a b x y hx hy =>
    induction w using tensor_induction with
    | h0 => simp [tmul_zero_left, tmul_zero_right, tst_zero]
    | hadd w w' hw hw' => rw [tmul_add_right, tst_add, hw, hw', tst_add, tmul_add_left]
    | hpure c' a' b' x' y' hx' hy' =>
      rw [tmul_pure x hy hx' hy', tst_pure (isHom_mul hx hx') (isHom_mul hy' hy), tst_pure hx hy,
        tst_pure hx' hy', tmul_pure _ (isHom_sstar hy') (isHom_sstar hx) (isHom_sstar hy), sstar_mul, sstar_mul]
      congr 1
      rw [star_mul', star_mul', star_gSign]
      linear_combination (star c * star c') * stSign_mul a b a' b'

/-- The star is an involution. -/
theorem tst_tst (z : Fin B.N × Fin B'.N → ℂ) : tst B B' (tst B B' z) = z := by
  induction z using tensor_induction with
  | h0 => simp [tst_zero]
  | hadd z z' hz hz' => rw [tst_add, tst_add, hz, hz']
  | hpure c a b x y hx hy =>
    rw [tst_pure hx hy, tst_pure (isHom_sstar hx) (isHom_sstar hy)]
    simp only [sstar_sstar, star_mul', star_star, star_stSign]
    congr 1
    cases a <;> cases b <;> norm_num [stSign, pSign]

/-- The parity commutes with the star. -/
theorem gParity_tst (z : Fin B.N × Fin B'.N → ℂ) : gParity B B' *ᵥ tst B B' z = tst B B' (gParity B B' *ᵥ z) := by
  induction z using tensor_induction with
  | h0 => simp [tst_zero]
  | hadd z z' hz hz' => rw [tst_add, mulVec_add, hz, hz', mulVec_add, tst_add]
  | hpure c a b x y hx hy =>
    rw [tst_pure hx hy, gParity_pure (isHom_sstar hx) (isHom_sstar hy), gParity_pure hx hy, tst_pure hx hy,
      star_mul', star_mul', star_pSign, star_pSign]
    congr 1
    ring

theorem τ_mul_isHom_ne {a a' : Bool} {x x' : Fin A.N → ℂ} (hx : IsHom A a x) (hx' : IsHom A a' x')
    (h : a ≠ a') : A.τ (A.mul x x') = 0 := by
  have := isHom_mul hx hx'
  have ha : xor a a' = true := by cases a <;> cases a' <;> simp_all
  rw [ha] at this
  exact τ_isHom_true this

/-- The trace of a product of homogeneous tensors. -/
theorem τP_tmul_pure {a b a' b' : Bool} {x x' : Fin B.N → ℂ} {y y' : Fin B'.N → ℂ} (hx : IsHom B a x)
    (hy : IsHom B' b y) (hx' : IsHom B a' x') (hy' : IsHom B' b' y') (c c' : ℂ) :
    τP B B' (tmul B B' (c • vecTensor x y) (c' • vecTensor x' y')) =
      (c * c' * gSign b a b) * (B.τ (B.mul x x') * B'.τ (B'.mul y' y)) := by
  rw [tmul_pure x hy hx' hy', τP_pure]
  by_cases ha : a = a'
  · by_cases hb : b = b'
    · subst ha hb; rfl
    · simp [τ_mul_isHom_ne hy' hy (Ne.symm hb)]
  · simp [τ_mul_isHom_ne hx hx' ha]

/-- **The trace is symmetric on products.** -/
theorem τP_tmul_comm (z w : Fin B.N × Fin B'.N → ℂ) :
    τP B B' (tmul B B' z w) = τP B B' (tmul B B' w z) := by
  induction z using tensor_induction with
  | h0 => simp [tmul_zero_left, tmul_zero_right]
  | hadd z z' hz hz' => rw [tmul_add_left, τP_add, hz, hz', tmul_add_right, τP_add]
  | hpure c a b x y hx hy =>
    induction w using tensor_induction with
    | h0 => simp [tmul_zero_left, tmul_zero_right]
    | hadd w w' hw hw' => rw [tmul_add_right, τP_add, hw, hw', tmul_add_left, τP_add]
    | hpure c' a' b' x' y' hx' hy' =>
      rw [τP_tmul_pure hx hy hx' hy', τP_tmul_pure hx' hy' hx hy, τ_mul_comm x x', τ_mul_comm y' y]
      by_cases ha : a = a'
      · by_cases hb : b = b'
        · subst ha hb; ring
        · simp [τ_mul_isHom_ne hy hy' hb]
      · simp [τ_mul_isHom_ne hx' hx (Ne.symm ha)]

/-- **The product coordinates are orthonormal for the trace form.** -/
theorem τP_form (z w : Fin B.N × Fin B'.N → ℂ) : τP B B' (tmul B B' (tst B B' z) w) = star z ⬝ᵥ w := by
  induction z using tensor_induction with
  | h0 => simp [tst_zero, tmul_zero_left, τP_zero]
  | hadd z z' hz hz' => rw [tst_add, tmul_add_left, τP_add, hz, hz', star_add, add_dotProduct]
  | hpure c a b x y hx hy =>
    induction w using tensor_induction with
    | h0 => simp [tmul_zero_right, τP_zero]
    | hadd w w' hw hw' => rw [tmul_add_right, τP_add, hw, hw', dotProduct_add]
    | hpure c' a' b' x' y' hx' hy' =>
      rw [tst_pure hx hy, τP_tmul_pure (isHom_sstar hx) (isHom_sstar hy) hx' hy', τ_form, τ_mul_comm, τ_form]
      have hr : star (c • vecTensor x y) ⬝ᵥ (c' • vecTensor x' y') = star c * c' * (inner x x' * inner y y') := by
        rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        change star c * (c' * inner (vecTensor x y) (vecTensor x' y')) = _
        rw [inner_vecTensor]
        ring
      rw [hr]
      by_cases ha : a = a'
      · by_cases hb : b = b'
        · subst ha hb
          have hs : stSign a b * gSign b a b = 1 := by cases a <;> cases b <;> norm_num [stSign, gSign, pSign]
          linear_combination (star c * c' * (inner x x' * inner y y')) * hs
        · rw [inner_isHom_ne hy hy' hb]; ring
      · rw [inner_isHom_ne hx hx' ha]; ring

/-! ### The graded product as a finite `*`-superalgebra -/

variable (B B') in
/-- The product coordinates of the graded product, numbered. -/
abbrev gTensorE : Fin B.N × Fin B'.N ≃ Fin (B.N * B'.N) := finProdFinEquiv

variable (B B') in
/-- The product matrix of the graded product on the product coordinates. -/
def tmulMat : Matrix (Fin B.N × Fin B'.N) ((Fin B.N × Fin B'.N) × (Fin B.N × Fin B'.N)) ℂ :=
  Matrix.of fun p ij => tmul B B' (Pi.single ij.1 1) (Pi.single ij.2 1) p

theorem tmul_sum_left {ι : Type} (s : Finset ι) (f : ι → Fin B.N × Fin B'.N → ℂ) (w : Fin B.N × Fin B'.N → ℂ) :
    tmul B B' (∑ i ∈ s, f i) w = ∑ i ∈ s, tmul B B' (f i) w := by
  simp only [tmul, gMulL_sum, sum_mulVec]

theorem tmul_sum_right {ι : Type} (s : Finset ι) (z : Fin B.N × Fin B'.N → ℂ) (f : ι → Fin B.N × Fin B'.N → ℂ) :
    tmul B B' z (∑ i ∈ s, f i) = ∑ i ∈ s, tmul B B' z (f i) := by
  simp only [tmul, mulVec_sum]

theorem tmulMat_mulVec (z w : Fin B.N × Fin B'.N → ℂ) : tmulMat B B' *ᵥ vecTensor z w = tmul B B' z w := by
  conv_rhs => rw [vec_eq_sum_single' z, vec_eq_sum_single' w]
  rw [tmul_sum_left]
  simp only [tmul_sum_right, tmul_smul_left, tmul_smul_right]
  funext p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, tmulMat, Matrix.of_apply,
    vecTensor, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable (B B') in
/-- The coordinates of the numbered product read as those of `B ⊗ B'`. -/
def toP (x : Fin (B.N * B'.N) → ℂ) : Fin B.N × Fin B'.N → ℂ := x ∘ gTensorE B B'

variable (B B') in
/-- The coordinates of `B ⊗ B'` numbered. -/
def ofP (z : Fin B.N × Fin B'.N → ℂ) : Fin (B.N * B'.N) → ℂ := z ∘ (gTensorE B B').symm

theorem toP_ofP (z : Fin B.N × Fin B'.N → ℂ) : toP B B' (ofP B B' z) = z := by
  funext p; simp only [toP, ofP, Function.comp_apply, Equiv.symm_apply_apply]

theorem ofP_toP (x : Fin (B.N * B'.N) → ℂ) : ofP B B' (toP B B' x) = x := by
  funext p; simp only [toP, ofP, Function.comp_apply, Equiv.apply_symm_apply]

theorem submatrix_mulVec_ofP (M : Matrix (Fin B.N × Fin B'.N) (Fin B.N × Fin B'.N) ℂ) (x : Fin (B.N * B'.N) → ℂ) :
    M.submatrix (gTensorE B B').symm (gTensorE B B').symm *ᵥ x = ofP B B' (M *ᵥ toP B B' x) := by
  rw [Matrix.submatrix_mulVec_equiv]
  rfl

theorem dotProduct_ofP (z w : Fin B.N × Fin B'.N → ℂ) : star (ofP B B' z) ⬝ᵥ ofP B B' w = star z ⬝ᵥ w := by
  simp only [dotProduct, ofP, Pi.star_apply, Function.comp_apply]
  exact Equiv.sum_comp (gTensorE B B').symm (fun p => star (z p) * w p)

theorem star_ofP (z : Fin B.N × Fin B'.N → ℂ) : star (ofP B B' z) = ofP B B' (star z) := rfl

theorem star_toP (x : Fin (B.N * B'.N) → ℂ) : star (toP B B' x) = toP B B' (star x) := rfl

variable (B B') in
/-- The product matrix of the numbered graded product. -/
def gTensorM : Matrix (Fin (B.N * B'.N)) (Fin (B.N * B'.N) × Fin (B.N * B'.N)) ℂ :=
  (tmulMat B B').submatrix (gTensorE B B').symm (Equiv.prodCongr (gTensorE B B').symm (gTensorE B B').symm)

theorem gTensorM_mulVec (x y : Fin (B.N * B'.N) → ℂ) :
    gTensorM B B' *ᵥ vecTensor x y = ofP B B' (tmul B B' (toP B B' x) (toP B B' y)) := by
  rw [gTensorM, Matrix.submatrix_mulVec_equiv, ← tmulMat_mulVec]
  rfl

variable (B B') in
/-- **The graded product of `B` with the super-opposite of `B'` as a finite `*`-superalgebra** (Lemma 15.72, Step 8),
on `Fin (B.N * B'.N)`: product `gMulL`, parity `γ ⊗ γ'`, unit `u ⊗ u'`, star `(x ⊗ y)^* = (-1)^{|x||y| + |y|} x^* ⊗ y^*`,
trace `τ ⊗ τ'`. -/
abbrev gTensorAlg : FinSuperStarAlgebra where
  N := B.N * B'.N
  γ := (gParity B B').submatrix (gTensorE B B').symm (gTensorE B B').symm
  m := gTensorM B B'
  u := ofP B B' (uP B B')
  st := (tstMat B B').submatrix (gTensorE B B').symm (gTensorE B B').symm
  γ_invol := by
    rw [Matrix.submatrix_mul_equiv, gParity_mul_self, Matrix.submatrix_one_equiv]
  γ_herm := by
    rw [Matrix.conjTranspose_submatrix, gParity, Matrix.conjTranspose_kronecker, B.γ_herm, B'.γ_herm]
  assoc x y z := by
    rw [gTensorM_mulVec, gTensorM_mulVec, gTensorM_mulVec, gTensorM_mulVec, toP_ofP, toP_ofP, tmul_assoc]
  unit_left x := by rw [gTensorM_mulVec, toP_ofP, tmul_unit_left, ofP_toP]
  unit_right x := by rw [gTensorM_mulVec, toP_ofP, tmul_unit_right, ofP_toP]
  even x y := by
    rw [gTensorM_mulVec, submatrix_mulVec_ofP, toP_ofP, gParity_tmul, gTensorM_mulVec, submatrix_mulVec_ofP,
      submatrix_mulVec_ofP, toP_ofP, toP_ofP]
  star_mul x y := by
    rw [gTensorM_mulVec, star_ofP, submatrix_mulVec_ofP, toP_ofP, gTensorM_mulVec, submatrix_mulVec_ofP,
      submatrix_mulVec_ofP, toP_ofP, toP_ofP]
    exact congrArg (ofP B B') (tst_tmul _ _)
  star_star x := by
    simp only [submatrix_mulVec_ofP, star_ofP, toP_ofP]
    have := tst_tst (B := B) (B' := B') (toP B B' x)
    rw [tst, tst] at this
    rw [← star_toP, this, ofP_toP]
  star_even x := by
    simp only [submatrix_mulVec_ofP, star_ofP, toP_ofP]
    have := gParity_tst (B := B) (B' := B') (toP B B' x)
    rw [tst, tst] at this
    rw [← star_toP, this]
  trace x y := by
    rw [gTensorM_mulVec, gTensorM_mulVec, dotProduct_ofP, dotProduct_ofP]
    exact τP_tmul_comm _ _
  form x y := by
    rw [gTensorM_mulVec, dotProduct_ofP, submatrix_mulVec_ofP, toP_ofP]
    have := τP_form (B := B) (B' := B') (toP B B' x) (toP B B' y)
    rw [tst, star_toP, τP] at this
    rw [this]
    conv_rhs => rw [← ofP_toP x, ← ofP_toP y]
    rw [dotProduct_ofP, star_toP]

/-- **The coordinates of the graded product as those of `B ⊗ B'`.** -/
def gTensorEquiv : (Fin (gTensorAlg B B').N → ℂ) ≃ₗ[ℂ] (Fin B.N × Fin B'.N → ℂ) where
  toFun := toP B B'
  invFun := ofP B B'
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := ofP_toP
  right_inv := toP_ofP

/-- **The product of the graded product is `gMulL`** in the coordinates of `B ⊗ B'`. -/
theorem gTensorAlg_mul (a b : Fin (gTensorAlg B B').N → ℂ) :
    gTensorEquiv (B := B) (B' := B') ((gTensorAlg B B').mul a b) =
      gMulL B B' (gTensorEquiv a) *ᵥ gTensorEquiv b := by
  change toP B B' (gTensorM B B' *ᵥ vecTensor a b) = _
  rw [gTensorM_mulVec, toP_ofP]
  rfl

/-- **The parity of the graded product is `γ ⊗ γ'`** in the coordinates of `B ⊗ B'`. -/
theorem gTensorAlg_γ (a : Fin (gTensorAlg B B').N → ℂ) :
    gTensorEquiv (B := B) (B' := B') ((gTensorAlg B B').γ *ᵥ a) = gParity B B' *ᵥ gTensorEquiv a := by
  change toP B B' ((gParity B B').submatrix (gTensorE B B').symm (gTensorE B B').symm *ᵥ a) = _
  rw [submatrix_mulVec_ofP, toP_ofP]
  rfl

/-- **The unit of the graded product is `u ⊗ u'`.** -/
theorem gTensorAlg_u : gTensorEquiv (B := B) (B' := B') (gTensorAlg B B').u = vecTensor B.u B'.u :=
  toP_ofP (B := B) (B' := B') (vecTensor B.u B'.u)

/-- **The graded product of two graded-simple algebras is graded-simple** (Lemma 15.72, Step 8). -/
theorem gTensorAlg_gradedSimple (hB : B.GradedSimple) (hB' : B'.GradedSimple) : (gTensorAlg B B').GradedSimple :=
  gradedSimple_of_gradedTensorEquiv gTensorEquiv gTensorAlg_mul gTensorAlg_γ hB hB'

/-- The dimension of the graded product. -/
theorem gTensorAlg_N : (gTensorAlg B B').N = B.N * B'.N := rfl

end SymPlGH.Paper.Section15Steps
