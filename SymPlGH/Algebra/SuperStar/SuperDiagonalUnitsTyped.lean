module

public import SymPlGH.Algebra.SuperStar.SuperDiagonalUnits
public import SymPlGH.Algebra.SuperStar.BlockDimension
public import SymPlGH.Evaluation.Odd.Matching.Types

/-!
# Diagonal units of the graded blocks by their type

Section 17 (the rank argument on `A`, the two corners being scalar; for type Q left and right multiplication
by the two odd generators are commuting odd involutions; in a common component the equality of dimensions excludes a
mixture of M and Q, as `n² = 2m²` is impossible; the graded-simple blocks `M(p|t)` and `Q_n`; all `D_i` are one
number `D`).

Let every graded block of a finite `*`-superalgebra have one dimension `K`. Then `K` is a square or twice a square
(`exists_sq_or_two_mul_sq`), never both (`sq_ne_two_mul_sq`), and all blocks have one type
(`exists_typedDiagonalUnits`):

* **matrix type**, `K = B²`: the diagonal matrix units of the block charts are diagonal units whose corners are scalar
  on all elements, so their odd corners vanish (`exists_superDiagonalUnits_matrix_all`, `oddCorner_eq_zero`);
* **queer type**, `K = 2 B²`: a block is `p + γ p` for a minimal central projection `p` (`block_type`); the corner of
  `p` with the parity forgotten is a full matrix algebra (`exists_cornerUnits`) of dimension `K / 2`
  (`k_eq_two_mul_trace`, `exists_queerBlock`). With its diagonal matrix units `f`, the elements `f + γ f` are even
  diagonal units (`queer_unit_mul`, `queer_corner`), `c = ∑ (p - γ p)` is an odd central self-adjoint involution, and
  the odd corners are `y x y = ν • y c` (`queer_mul_c`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators

variable {A : FinSuperStarAlgebra}

/-! ## Elementary facts -/

/-- A complex vector equal to its negative is zero. -/
theorem eq_zero_of_eq_neg' {n : ℕ} {v : Fin n → ℂ} (h : v = -v) : v = 0 := funext fun i => by
  have hi := congrFun h i
  simp only [Pi.neg_apply] at hi
  show v i = 0
  linear_combination hi / 2

/-- **The trace of the range projection of an isometry is its number of columns.** -/
theorem trace_isometry {n k : ℕ} {V : Matrix (Fin n) (Fin k) ℂ} (h : Vᴴ * V = 1) : (V * Vᴴ).trace = k := by
  rw [Matrix.trace_mul_comm, h, Matrix.trace_one, Fintype.card_fin]

/-- **The parity conjugates the left multiplications.** -/
theorem leftMat_γ (x : Fin A.N → ℂ) : A.leftMat (A.γ *ᵥ x) = A.γ * A.leftMat x * A.γ :=
  mat_ext_mulVec fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, leftMat_mulVec, leftMat_mulVec, γ_mul, γ_γ]

/-- The left multiplication matrices of `x` and of `γ x` have the same trace. -/
theorem trace_leftMat_γ (x : Fin A.N → ℂ) : (A.leftMat (A.γ *ᵥ x)).trace = (A.leftMat x).trace := by
  rw [leftMat_γ, Matrix.trace_mul_cycle, A.γ_invol, Matrix.one_mul]

/-- **A product through two orthogonal central elements vanishes.** -/
theorem mul_mul_eq_zero_of_orth {P Q u v : Fin A.N → ℂ} (hP : A.Central P) (hPQ : A.mul P Q = 0)
    (hu : A.mul u P = u) (hv : A.mul Q v = v) (x : Fin A.N → ℂ) : A.mul (A.mul u x) v = 0 := by
  calc A.mul (A.mul u x) v = A.mul (A.mul (A.mul u P) x) (A.mul Q v) := by rw [hu, hv]
    _ = A.mul u (A.mul (A.mul P x) (A.mul Q v)) := by simp only [mul_assoc']
    _ = A.mul u (A.mul (A.mul x P) (A.mul Q v)) := by rw [hP x]
    _ = A.mul u (A.mul x (A.mul (A.mul P Q) v)) := by simp only [mul_assoc']
    _ = 0 := by rw [hPQ, zero_mul, mul_zero, mul_zero]

/-- **An odd corner of an even element whose corners are scalar vanishes.** -/
theorem oddCorner_eq_zero {y x : Fin A.N → ℂ} (hy : A.γ *ᵥ y = y) (hx : A.γ *ᵥ x = -x) {ν : ℂ}
    (hν : A.mul (A.mul y x) y = ν • y) : A.mul (A.mul y x) y = 0 := by
  have h1 : A.γ *ᵥ A.mul (A.mul y x) y = -A.mul (A.mul y x) y := by
    rw [γ_mul, γ_mul, hy, hx, mul_neg, neg_mul]
  rw [hν, mulVec_smul, hy] at h1
  rw [hν]
  exact eq_zero_of_eq_neg' h1

/-! ## Matrix type -/

/-- **Diagonal units of blocks of matrix type with scalar corners on all elements** (Section 17): when
every graded block has the dimension `B²`, the diagonal matrix units of block charts. -/
theorem exists_superDiagonalUnits_matrix_all (Z : A.EvenBlocks) {B : ℕ} (hk : ∀ l, Z.k l = B ^ 2) :
    ∃ U : SuperDiagonalUnits A Z B, ∀ l p x, ∃ ν : ℂ, A.mul (A.mul (U.y l p) x) (U.y l p) = ν • U.y l p := by
  have hch : ∀ l, ∃ par : Fin B → ZMod 2, Nonempty (MatrixChart (Z.blockCorner l).standardize B par) := fun l =>
    exists_matrixChart (A := (Z.blockCorner l).standardize)
      (gradedSimple_rescale _ _ (Z.blockCorner_gradedSimple l)) standard_standardize
      (Nat.pos_of_ne_zero fun h0 => Z.k_ne_zero' l (by rw [hk l, h0]; rfl)) (hk l)
  choose par hpar using hch
  let ch := fun l => (hpar l).some
  refine ⟨⟨fun l p => Z.blockUnit l (ch l) p p, fun l p => ?_, fun l p l' p' => ?_, fun l p => ?_,
    fun l => Z.sum_blockUnit l _, fun l p x _ => Z.blockUnit_corner l (ch l) p x⟩,
    fun l p x => Z.blockUnit_corner l (ch l) p x⟩
  · rw [Z.γ_blockUnit l (ch l) p p, CharTwo.add_self_eq_zero, sgn_zero, one_smul]
  · by_cases hl : l = l'
    · subst hl
      rw [Z.blockUnit_mul_same]
      by_cases hp : p = p'
      · subst hp
        rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩]
      · rw [ite_eq_right hp, ite_eq_right fun h => hp h.2]
    · rw [Z.blockUnit_mul_ne l l' hl, ite_eq_right fun h => hl h.1]
  · exact Z.blockUnit_sstar l (ch l) p p

/-! ## The corner of a minimal central projection -/

/-- **The corner of a minimal central projection, with the parity forgotten, is a full matrix algebra**: its
dimension is a square `s²`, and its diagonal matrix units are `s` orthogonal self-adjoint idempotents summing to the
projection whose corners are scalar on all elements. -/
theorem exists_cornerUnits {w : Fin A.N → ℂ} (hw : A.Central w) (hww : A.mul w w = w) (hws : A.sstar w = w)
    (hmin : A.MinimalCentral w) {k : ℕ} {V : Matrix (Fin A.N) (Fin k) ℂ} (hV1 : Vᴴ * V = 1)
    (hV2 : V * Vᴴ = A.leftMat w) (hk : 0 < k) :
    ∃ s : ℕ, k = s ^ 2 ∧ ∃ f : Fin s → Fin A.N → ℂ,
      (∀ a b, A.mul (f a) (f b) = if a = b then f a else 0) ∧ (∀ a, A.sstar (f a) = f a) ∧
      ∑ a, f a = w ∧ ∀ a x, ∃ ν : ℂ, A.mul (A.mul (f a) x) (f a) = ν • f a := by
  have hwE : (forgetParity A).EvenCentral w := ⟨one_mulVec w, fun y => hw y⟩
  have hww' : (forgetParity A).mul w w = w := hww
  have hws' : (forgetParity A).sstar w = w := hws
  have hV2' : V * Vᴴ = (forgetParity A).leftMat w := hV2
  have hCγ : (corner hwE hww' hws' hV1 hV2').γ = 1 := by
    change Vᴴ * (1 : Matrix (Fin A.N) (Fin A.N) ℂ) * V = 1
    rw [Matrix.mul_one, hV1]
  have hCs : (corner hwE hww' hws' hV1 hV2').GradedSimple :=
    corner_gradedSimple hwE hww' hws' hV1 hV2' fun e he hee hez => hmin e he.2 hee hez
  obtain ⟨s, -, hN, par, ⟨ch⟩⟩ := exists_matrixChart_of_trivialParity
    (A := (corner hwE hww' hws' hV1 hV2').standardize) (standardize_γ.trans hCγ)
    (gradedSimple_rescale _ _ hCs) standard_standardize hk
  have hm : ∀ x y, A.mul (V *ᵥ x) (V *ᵥ y) = V *ᵥ (corner hwE hww' hws' hV1 hV2').mul x y :=
    fun x y => (corner_mul hwE hww' hws' hV1 hV2' x y).symm
  have hst : ∀ x, A.sstar (V *ᵥ x) = V *ᵥ (corner hwE hww' hws' hV1 hV2').sstar x :=
    fun x => (corner_st_eq hwE hww' hws' hV1 hV2' x).symm
  have hzV : ∀ v : Fin k → ℂ, A.mul (V *ᵥ v) w = V *ᵥ v := fun v => by
    rw [hw (V *ᵥ v)]
    exact corner_zV hwE hww' hws' hV1 hV2' v
  refine ⟨s, hN, fun a => V *ᵥ scaledUnit (corner hwE hww' hws' hV1 hV2').standardScale standardScale_ne_zero
    ch a a, fun a b => ?_, fun a => ?_, ?_, fun a x => ?_⟩
  · rw [hm]
    refine (congrArg (V *ᵥ ·) (scaledUnit_mul _ _ ch a a b b)).trans ?_
    by_cases h : a = b
    · subst h
      simp
    · simp [h]
  · rw [hst]
    exact congrArg (V *ᵥ ·) (scaledUnit_sstar _ _ ch a a)
  · rw [← mulVec_sum]
    exact (congrArg (V *ᵥ ·) (sum_scaledUnit _ _ ch)).trans (corner_u_eq hwE hww' hws' hV1 hV2')
  · obtain ⟨ν, hν⟩ := scaledUnit_corner (corner hwE hww' hws' hV1 hV2').standardScale standardScale_ne_zero ch a
      (Vᴴ *ᵥ A.mul w x)
    refine ⟨ν, ?_⟩
    have e0 : V *ᵥ (Vᴴ *ᵥ A.mul w x) = A.mul w x :=
      corner_proj hwE hww' hws' hV1 hV2' (show (forgetParity A).mul w (A.mul w x) = A.mul w x by
        change A.mul w (A.mul w x) = A.mul w x
        rw [← mul_assoc', hww])
    have e1 : A.mul (V *ᵥ scaledUnit (corner hwE hww' hws' hV1 hV2').standardScale standardScale_ne_zero ch a a) x =
        A.mul (V *ᵥ scaledUnit (corner hwE hww' hws' hV1 hV2').standardScale standardScale_ne_zero ch a a)
          (V *ᵥ (Vᴴ *ᵥ A.mul w x)) := by
      rw [e0, ← mul_assoc', hzV]
    rw [e1, hm, hm, hν, mulVec_smul]

/-! ## The dimension of a block of queer type -/

/-- **A block of queer type has twice the dimension of the corner of either half** (Lemma 17.19): the traces of the
range projections. -/
theorem k_eq_two_mul_trace (Z : A.EvenBlocks) (l : Fin Z.r) {p : Fin A.N → ℂ} (hsum : p + A.γ *ᵥ p = Z.z l)
    {k : ℕ} {V : Matrix (Fin A.N) (Fin k) ℂ} (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = A.leftMat p) :
    Z.k l = 2 * k := by
  have h1 : ((Z.k l : ℕ) : ℂ) = (A.leftMat (Z.z l)).trace := by
    rw [← Z.range l, trace_isometry (Z.iso l)]
  have h2 : (A.leftMat (Z.z l)).trace = 2 * (k : ℂ) := by
    rw [← hsum, map_add, Matrix.trace_add, trace_leftMat_γ, ← hV2, trace_isometry hV1]
    ring
  exact_mod_cast h1.trans h2

/-- **A block of dimension `2 B²` is of queer type**: the block is `p + γ p` for a minimal central self-adjoint
projection `p` with `p (γ p) = 0`, and `p` is the sum of `B` orthogonal self-adjoint idempotents whose corners are
scalar on all elements. -/
theorem exists_queerBlock (Z : A.EvenBlocks) (l : Fin Z.r) {B : ℕ} (hB : 0 < B) (hkl : Z.k l = 2 * B ^ 2) :
    ∃ p : Fin A.N → ℂ, A.Central p ∧ A.mul p p = p ∧ A.sstar p = p ∧ A.mul p (A.γ *ᵥ p) = 0 ∧
      p + A.γ *ᵥ p = Z.z l ∧ ∃ f : Fin B → Fin A.N → ℂ,
        (∀ a b, A.mul (f a) (f b) = if a = b then f a else 0) ∧ (∀ a, A.sstar (f a) = f a) ∧
        ∑ a, f a = p ∧ ∀ a x, ∃ ν : ℂ, A.mul (A.mul (f a) x) (f a) = ν • f a := by
  rcases block_type (Z.central l) (Z.idem l) (Z.ne l) (fun e he hee hez => Z.z_minimal l he hee hez) with
    hmin | ⟨p, hp, hpp, -, horth, hsum, hpmin, -⟩
  · exfalso
    obtain ⟨s, hs, -⟩ := exists_cornerUnits (Z.central l).2 (Z.idem l) (Z.sa l) hmin (Z.iso l) (Z.range l)
      (Nat.pos_of_ne_zero (Z.k_ne_zero' l))
    exact SymPlGH.Evaluation.Odd.Matching.sq_ne_two_mul_sq hB (hs.symm.trans hkl)
  · have hp0 : p ≠ 0 := by
      intro h
      rw [h, mulVec_zero, add_zero] at hsum
      exact Z.ne l hsum.symm
    have hps : A.sstar p = p := sstar_eq_of_minimalCentral hp hpp hp0 hpmin
    have hL : (A.leftMat p)ᴴ = A.leftMat p := by rw [← leftMat_star, hps]
    have hLL : A.leftMat p * A.leftMat p = A.leftMat p := by rw [← leftMat_mul, hpp]
    obtain ⟨kp, Vp, hV1, hV2⟩ := exists_projection_isometry _ hL hLL
    have hdim := k_eq_two_mul_trace Z l hsum hV1 hV2
    rw [hkl] at hdim
    have hkp : kp = B ^ 2 := (Nat.eq_of_mul_eq_mul_left two_pos hdim).symm
    obtain ⟨s, hs, f, hf1, hf2, hf3, hf4⟩ := exists_cornerUnits hp hpp hps hpmin hV1 hV2
      (by rw [hkp]; positivity)
    have hsB : s = B := Nat.pow_left_injective (by norm_num) (hs.symm.trans hkp)
    subst hsB
    exact ⟨p, hp, hpp, hps, horth, hsum, f, hf1, hf2, hf3, hf4⟩

/-! ## Queer type -/

section Queer

/-- A product of an element under `P` and an element under `γ P` vanishes, for `P (γ P) = 0`. -/
theorem queer_orth {P u v : Fin A.N → ℂ} (horth : A.mul P (A.γ *ᵥ P) = 0) (hu : A.mul u P = u)
    (hv : A.mul (A.γ *ᵥ P) v = v) : A.mul u v = 0 := by
  rw [← hu, ← hv, mul_assoc', ← mul_assoc' P, horth, zero_mul, mul_zero]

/-- A product of an element under `γ P` and an element under `P` vanishes, for `P` central with `P (γ P) = 0`. -/
theorem queer_orth' {P u v : Fin A.N → ℂ} (hP : A.Central P) (horth : A.mul P (A.γ *ᵥ P) = 0)
    (hu : A.mul u (A.γ *ᵥ P) = u) (hv : A.mul P v = v) : A.mul u v = 0 := by
  rw [← hu, ← hv, mul_assoc', ← mul_assoc' (A.γ *ᵥ P), hP (A.γ *ᵥ P), horth, zero_mul, mul_zero]

variable {P : Fin A.N → ℂ} (hP : A.Central P) (horth : A.mul P (A.γ *ᵥ P) = 0)

include hP in
/-- An element fixed by right multiplication by `P` is fixed by left multiplication by `P`. -/
theorem queer_P_mul {f : Fin A.N → ℂ} (hfP : A.mul f P = f) : A.mul P f = f := by rw [← hP f, hfP]

/-- If `f * P = f`, then `γ f * γ P = γ f`. -/
theorem queer_γ_mul_γP {f : Fin A.N → ℂ} (hfP : A.mul f P = f) : A.mul (A.γ *ᵥ f) (A.γ *ᵥ P) = A.γ *ᵥ f := by
  rw [← γ_mul, hfP]

include hP in
/-- If `f * P = f`, then `γ P * γ f = γ f`. -/
theorem queer_γP_mul_γ {f : Fin A.N → ℂ} (hfP : A.mul f P = f) : A.mul (A.γ *ᵥ P) (A.γ *ᵥ f) = A.γ *ᵥ f := by
  rw [← γ_mul, queer_P_mul hP hfP]

include hP horth in
/-- **The corner of `f + γ f`** is the sum of the corners of `f` and of `γ f`. -/
theorem queer_corner {f : Fin A.N → ℂ} (hfP : A.mul f P = f) (x : Fin A.N → ℂ) :
    A.mul (A.mul (f + A.γ *ᵥ f) x) (f + A.γ *ᵥ f) =
      A.mul (A.mul f x) f + A.γ *ᵥ A.mul (A.mul f (A.γ *ᵥ x)) f := by
  have c1 : A.mul (A.mul f x) (A.γ *ᵥ f) = 0 :=
    mul_mul_eq_zero_of_orth hP horth hfP (queer_γP_mul_γ hP hfP) x
  have c2 : A.mul (A.mul (A.γ *ᵥ f) x) f = 0 :=
    mul_mul_eq_zero_of_orth (central_γ hP) (by rw [hP (A.γ *ᵥ P), horth]) (queer_γ_mul_γP hfP)
      (queer_P_mul hP hfP) x
  rw [add_mul, add_mul, mul_add, mul_add, c1, c2, γ_mul, γ_mul, γ_γ]
  abel

include hP horth in
/-- `(f + γ f) (P - γ P) = f - γ f`. -/
theorem queer_mul_c {f : Fin A.N → ℂ} (hfP : A.mul f P = f) :
    A.mul (f + A.γ *ᵥ f) (P - A.γ *ᵥ P) = f - A.γ *ᵥ f := by
  have h1 : A.mul f (A.γ *ᵥ P) = 0 := by rw [← hfP, mul_assoc', horth, mul_zero]
  have h2 : A.mul (A.γ *ᵥ f) P = 0 := by
    rw [← queer_γ_mul_γP hfP, mul_assoc', hP (A.γ *ᵥ P), horth, mul_zero]
  rw [add_mul, mul_sub, mul_sub, hfP, h1, h2, queer_γ_mul_γP hfP]
  abel

include hP horth in
/-- **The elements `f + γ f` of orthogonal idempotents `f` under `P` are orthogonal idempotents.** -/
theorem queer_unit_mul {B : ℕ} {f : Fin B → Fin A.N → ℂ} (hf1 : ∀ a b, A.mul (f a) (f b) = if a = b then f a else 0)
    (hfP : ∀ a, A.mul (f a) P = f a) (a b : Fin B) :
    A.mul (f a + A.γ *ᵥ f a) (f b + A.γ *ᵥ f b) = if a = b then f a + A.γ *ᵥ f a else 0 := by
  have c1 : A.mul (f a) (A.γ *ᵥ f b) = 0 := queer_orth horth (hfP a) (queer_γP_mul_γ hP (hfP b))
  have c2 : A.mul (A.γ *ᵥ f a) (f b) = 0 := queer_orth' hP horth (queer_γ_mul_γP (hfP a)) (queer_P_mul hP (hfP b))
  rw [add_mul, mul_add, mul_add, c1, c2, ← γ_mul, hf1]
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left h, add_zero, zero_add]
  · rw [ite_eq_right h, ite_eq_right h, mulVec_zero, add_zero, add_zero]

end Queer
/-! ## The classification -/

/-- **Diagonal units of the graded blocks by their type** (Section 17): when every
graded block has one dimension `K`, there are a multiplicity `μ ∈ {1, 2}` and diagonal units of a size `B > 0` with
`K = μ B²`; at `μ = 1` (matrix type) the odd corners of the units vanish, at `μ = 2` (queer type) there is an odd
central self-adjoint involution `c` and the odd corners are multiples of `y c`. -/
theorem exists_typedDiagonalUnits (Z : A.EvenBlocks) {K : ℕ} (hK : ∀ l, Z.k l = K) :
    ∃ (μ B : ℕ) (U : SuperDiagonalUnits A Z B), (μ = 1 ∨ μ = 2) ∧ 0 < B ∧ (∀ l, Z.k l = μ * B ^ 2) ∧
      (μ = 1 → ∀ l p x, A.γ *ᵥ x = -x → A.mul (A.mul (U.y l p) x) (U.y l p) = 0) ∧
      (μ = 2 → ∃ c : Fin A.N → ℂ, A.γ *ᵥ c = -c ∧ A.Central c ∧ A.mul c c = A.u ∧ A.sstar c = c ∧
        ∀ l p x, A.γ *ᵥ x = -x → ∃ ν : ℂ, A.mul (A.mul (U.y l p) x) (U.y l p) = ν • A.mul (U.y l p) c) := by
  by_cases hr : Z.r = 0
  · have he : IsEmpty (Fin Z.r) := ⟨fun l => by have := l.2; omega⟩
    exact ⟨1, 1, ⟨fun l => isEmptyElim l, fun l => isEmptyElim l, fun l => isEmptyElim l,
      fun l => isEmptyElim l, fun l => isEmptyElim l, fun l => isEmptyElim l⟩, Or.inl rfl, one_pos,
      fun l => isEmptyElim l, fun _ l => isEmptyElim l, fun h => absurd h (by norm_num)⟩
  have l₀ : Fin Z.r := ⟨0, Nat.pos_of_ne_zero hr⟩
  rcases exists_sq_or_two_mul_sq (Z.blockCorner_gradedSimple l₀) (Nat.pos_of_ne_zero (Z.k_ne_zero' l₀)) with
    ⟨s, hs, hsN⟩ | ⟨b, hb, hbN⟩
  · -- matrix type
    have hk : ∀ l, Z.k l = s ^ 2 := fun l => (hK l).trans ((hK l₀).symm.trans hsN)
    obtain ⟨U, hU⟩ := exists_superDiagonalUnits_matrix_all Z hk
    refine ⟨1, s, U, Or.inl rfl, hs, fun l => by rw [hk l, one_mul], fun _ l p x hx => ?_,
      fun h => absurd h (by norm_num)⟩
    obtain ⟨ν, hν⟩ := hU l p x
    exact oddCorner_eq_zero (U.even l p) hx hν
  · -- queer type
    have hk : ∀ l, Z.k l = 2 * b ^ 2 := fun l => (hK l).trans ((hK l₀).symm.trans hbN)
    choose p hp hpp hps horth hsum f hf1 hf2 hf3 hf4 using fun l => exists_queerBlock Z l hb (hk l)
    have hfP : ∀ l a, A.mul (f l a) (p l) = f l a := fun l a => by
      rw [← hf3 l, mul_sum, Finset.sum_eq_single a (fun a' _ ha' => by rw [hf1, ite_eq_right (Ne.symm ha')])
        (fun h => absurd (Finset.mem_univ a) h), hf1, ite_eq_left rfl]
    have hzl : ∀ l, A.mul (p l) (Z.z l) = p l := fun l => by
      rw [← hsum l, mul_add, hpp, horth, add_zero]
    have hγzl : ∀ l, A.mul (A.γ *ᵥ p l) (Z.z l) = A.γ *ᵥ p l := fun l => by
      have h := congrArg (A.γ *ᵥ ·) (hzl l)
      simp only [γ_mul, (Z.central l).1] at h
      exact h
    have hcz : ∀ l, A.mul (p l - A.γ *ᵥ p l) (Z.z l) = p l - A.γ *ᵥ p l := fun l => by
      rw [sub_mul, hzl, hγzl]
    have hyz : ∀ l a, A.mul (f l a + A.γ *ᵥ f l a) (Z.z l) = f l a + A.γ *ᵥ f l a := fun l a => by
      have h1 : A.mul (f l a) (Z.z l) = f l a := by rw [← hfP l a, mul_assoc', hzl]
      have h2 : A.mul (A.γ *ᵥ f l a) (Z.z l) = A.γ *ᵥ f l a := by
        have h := congrArg (A.γ *ᵥ ·) h1
        simp only [γ_mul, (Z.central l).1] at h
        exact h
      rw [add_mul, h1, h2]
    have hblk : ∀ {l l' : Fin Z.r}, l ≠ l' → ∀ u v, A.mul u (Z.z l) = u → A.mul (Z.z l') v = v →
        A.mul u v = 0 := fun {l l'} hl u v hu hv => by
      rw [← hu, ← hv, mul_assoc', ← mul_assoc' (Z.z l), Z.orth, ite_eq_right hl, zero_mul, mul_zero]
    have hzleft : ∀ l v, A.mul v (Z.z l) = v → A.mul (Z.z l) v = v := fun l v hv => by
      rw [← (Z.central l).2 v, hv]
    have hcl : ∀ l a, A.mul (f l a + A.γ *ᵥ f l a) (∑ l', (p l' - A.γ *ᵥ p l')) = f l a - A.γ *ᵥ f l a :=
      fun l a => by
        rw [mul_sum, Finset.sum_eq_single l]
        · exact queer_mul_c (hp l) (horth l) (hfP l a)
        · intro l' _ hl'
          exact hblk (Ne.symm hl') _ _ (hyz l a) (hzleft l' _ (hcz l'))
        · intro h; exact absurd (Finset.mem_univ l) h
    refine ⟨2, b, ⟨fun l a => f l a + A.γ *ᵥ f l a, fun l a => ?_, fun l a l' a' => ?_, fun l a => ?_,
      fun l => ?_, fun l a x hx => ?_⟩, Or.inr rfl, hb, hk, fun h => absurd h (by norm_num),
      fun _ => ⟨∑ l, (p l - A.γ *ᵥ p l), ?_, ?_, ?_, ?_, fun l a x hx => ?_⟩⟩
    · -- even
      rw [mulVec_add, γ_γ, add_comm]
    · -- orthogonal idempotents
      by_cases hl : l = l'
      · subst hl
        rw [queer_unit_mul (hp l) (horth l) (hf1 l) (hfP l) a a']
        by_cases ha : a = a'
        · rw [ite_eq_left ha, ite_eq_left ⟨rfl, ha⟩]
        · rw [ite_eq_right ha, ite_eq_right fun h => ha h.2]
      · rw [ite_eq_right fun h => hl h.1]
        exact hblk hl _ _ (hyz l a) (hzleft l' _ (hyz l' a'))
    · -- self-adjoint
      rw [sstar_add, ← γ_sstar, hf2]
    · -- sum
      rw [Finset.sum_add_distrib, ← mulVec_sum, hf3, hsum]
    · -- even corners
      obtain ⟨ν, hν⟩ := hf4 l a x
      refine ⟨ν, ?_⟩
      rw [queer_corner (hp l) (horth l) (hfP l a), hx, hν, mulVec_smul, smul_add]
    · -- odd
      rw [mulVec_sum]
      simp only [mulVec_sub, γ_γ]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => (neg_sub _ _).symm
    · -- central
      intro w
      rw [mul_sum, sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_sub, sub_mul, hp l w, central_γ (hp l) w]
    · -- involution
      rw [sum_mul, ← Z.sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_sum, Finset.sum_eq_single l]
      · have h1 : A.mul (A.γ *ᵥ p l) (p l) = 0 := by rw [hp l (A.γ *ᵥ p l), horth]
        rw [mul_sub, sub_mul, sub_mul, hpp, horth, h1, γ_idem (hpp l), ← hsum l]
        abel
      · intro l' _ hl'
        exact hblk (Ne.symm hl') _ _ (hcz l) (hzleft l' _ (hcz l'))
      · intro h; exact absurd (Finset.mem_univ l) h
    · -- self-adjoint
      rw [sstar_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [sstar_sub, ← γ_sstar, hps]
    · -- odd corners
      obtain ⟨ν, hν⟩ := hf4 l a x
      refine ⟨ν, ?_⟩
      rw [hcl, queer_corner (hp l) (horth l) (hfP l a), hx, mul_neg, neg_mul, hν, mulVec_neg, mulVec_smul,
        smul_sub, sub_eq_add_neg]

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
