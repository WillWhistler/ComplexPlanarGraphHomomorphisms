module

public import SymPlGH.Paper.Section17SlotAlgebras
public import SymPlGH.Algebra.SuperStar.SuperDiagonalUnitsTyped
public import SymPlGH.Algebra.SuperStar.StarMatrixUnits

/-!
# Section 17.6, Lemma 17.21: the grade-zero algebra is a sum of full matrix algebras

Let `A` be a finite `*`-superalgebra whose product is special (`m mᴴ = 1`) and whose graded blocks (`EvenBlocks`)
all have one dimension `K` (Lemma 17.19). Then, with its parity forgotten, `A` is a sum of full matrix algebras of
spaces of one dimension `n` (`exists_matrixSummands`): each graded block is one matrix summand of size `n` (a block of
matrix type, `K = n²`) or two (a block of Clifford type, `K = 2 n²`), the units of the summands are orthogonal and
sum to the unit of the block. By `MatrixSummand.inner_eq` the inner product of every summand is `n · tr(x* y)`
(`exists_matrixSummands_inner`).

* `MatrixSummand.ofUnits`: a family of matrix units `E_pq` of `A`, multiplying as matrix units, reversed by the star,
  with central unit `∑ E_pp` and spanning `(∑ E_pp) A`, is a summand that is the algebra of all matrices;
* `exists_summand_of_minimalCentral`: the corner of a minimal central self-adjoint projection `w` of dimension `k` is
  such a summand, of size `s` with `k = s²`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped BigOperators

variable {A : FinSuperStarAlgebra}

/-- A matrix whose columns are given vectors, applied to coordinates. -/
theorem of_mulVec_eq_sum {ι : Type} [Fintype ι] (v : ι → Fin A.N → ℂ) (w : ι → ℂ) :
    (Matrix.of fun i j => v j i) *ᵥ w = ∑ j, w j • v j := by
  funext i
  simp only [mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The product of two combinations of matrix units is the combination of the product matrix. -/
theorem units_mul_sum {s : ℕ} (E : Fin s → Fin s → Fin A.N → ℂ)
    (hmul : ∀ p q p' q', A.mul (E p q) (E p' q') = if q = p' then E p q' else 0) (X Z : Matrix (Fin s) (Fin s) ℂ) :
    A.mul (∑ pq : Fin s × Fin s, X pq.1 pq.2 • E pq.1 pq.2) (∑ rt : Fin s × Fin s, Z rt.1 rt.2 • E rt.1 rt.2) =
      ∑ pt : Fin s × Fin s, (X * Z) pt.1 pt.2 • E pt.1 pt.2 := by
  have inner : ∀ p q, A.mul (X p q • E p q) (∑ rt : Fin s × Fin s, Z rt.1 rt.2 • E rt.1 rt.2) =
      ∑ t, (X p q * Z q t) • E p t := by
    intro p q
    rw [FinSuperStarAlgebra.mul_sum, Fintype.sum_prod_type, Finset.sum_eq_single q]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [FinSuperStarAlgebra.smul_mul, FinSuperStarAlgebra.mul_smul, hmul, if_pos rfl, smul_smul]
    · intro r _ hr
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [FinSuperStarAlgebra.smul_mul, FinSuperStarAlgebra.mul_smul, hmul, if_neg (Ne.symm hr), smul_zero, smul_zero]
    · simp
  rw [FinSuperStarAlgebra.sum_mul, Fintype.sum_prod_type]
  simp only [inner]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_apply, Finset.sum_smul]

/-- **Matrix units of `A` make a matrix summand**: `X ↦ ∑ X_pq E_pq`. -/
def MatrixSummand.ofUnits {s : ℕ} (E : Fin s → Fin s → Fin A.N → ℂ)
    (hmul : ∀ p q p' q', A.mul (E p q) (E p' q') = if q = p' then E p q' else 0)
    (hstar : ∀ p q, A.sstar (E p q) = E q p) (hcen : A.Central (∑ p, E p p))
    (hrange : ∀ y, ∃ a : Fin s × Fin s → ℂ, A.mul (∑ p, E p p) y = ∑ pq, a pq • E pq.1 pq.2)
    (hne : ∑ p, E p p ≠ 0) : MatrixSummand A s where
  c := Matrix.of fun i (pq : Fin s × Fin s) => E pq.1 pq.2 i
  inj := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    rw [Matrix.toLin'_apply, of_mulVec_eq_sum (fun pq : Fin s × Fin s => E pq.1 pq.2)] at hw
    beta_reduce at hw
    -- every unit is nonzero
    have hdiag : ∀ p, E p p ≠ 0 := by
      intro p hp
      apply hne
      refine Finset.sum_eq_zero fun p' _ => ?_
      have : E p' p' = A.mul (E p' p) (A.mul (E p p) (E p p')) := by simp [hmul]
      rw [this, hp, A.zero_mul, A.mul_zero]
    have hunit : ∀ p q, E p q ≠ 0 := by
      intro p q hpq
      apply hdiag p
      have : E p p = A.mul (E p q) (E q p) := by rw [hmul]; simp
      rw [this, hpq, A.zero_mul]
    have key : ∀ p q, A.mul (E p p) (A.mul (∑ pq : Fin s × Fin s, w pq • E pq.1 pq.2) (E q q)) = w (p, q) • E p q := by
      intro p q
      rw [FinSuperStarAlgebra.sum_mul, FinSuperStarAlgebra.mul_sum, Fintype.sum_prod_type, Finset.sum_eq_single p, Finset.sum_eq_single q]
      · simp [FinSuperStarAlgebra.smul_mul, FinSuperStarAlgebra.mul_smul, hmul]
      · intro b _ hb
        simp [FinSuperStarAlgebra.smul_mul, FinSuperStarAlgebra.mul_smul, hmul, hb, A.mul_zero]
      · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : b = q <;> simp [FinSuperStarAlgebra.smul_mul, FinSuperStarAlgebra.mul_smul, hmul, hb, Ne.symm ha, A.mul_zero]
      · simp
    funext pq
    obtain ⟨p, q⟩ := pq
    have h := key p q
    rw [hw, A.zero_mul, A.mul_zero] at h
    rcases smul_eq_zero.mp h.symm with h0 | h0
    · exact h0
    · exact absurd h0 (hunit p q)
  mul X Z := by
    simp only [of_mulVec_eq_sum (fun pq : Fin s × Fin s => E pq.1 pq.2)]
    exact units_mul_sum E hmul X Z
  star X := by
    simp only [of_mulVec_eq_sum (fun pq : Fin s × Fin s => E pq.1 pq.2), sstar_sum, sstar_smul, hstar,
      Fintype.sum_prod_type, matCoords, conjTranspose_apply]
    rw [Finset.sum_comm]
  central := by
    have e : (Matrix.of fun i (pq : Fin s × Fin s) => E pq.1 pq.2 i) *ᵥ matCoords (1 : Matrix (Fin s) (Fin s) ℂ) =
        ∑ p, E p p := by
      rw [of_mulVec_eq_sum (fun pq : Fin s × Fin s => E pq.1 pq.2), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [matCoords, Matrix.one_apply, Ne.symm hq]) (by simp)]
      simp [matCoords]
    rw [e]
    exact hcen
  range y := by
    obtain ⟨a, ha⟩ := hrange y
    refine ⟨a, ?_⟩
    have e : (Matrix.of fun i (pq : Fin s × Fin s) => E pq.1 pq.2 i) *ᵥ matCoords (1 : Matrix (Fin s) (Fin s) ℂ) =
        ∑ p, E p p := by
      rw [of_mulVec_eq_sum (fun pq : Fin s × Fin s => E pq.1 pq.2), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [matCoords, Matrix.one_apply, Ne.symm hq]) (by simp)]
      simp [matCoords]
    rw [e, ha, of_mulVec_eq_sum (fun pq : Fin s × Fin s => E pq.1 pq.2)]

/-- The coordinates of a matrix unit. -/
theorem matCoords_single {s : ℕ} (p q : Fin s) :
    matCoords (Matrix.single p q (1 : ℂ)) = Pi.single (p, q) 1 := by
  funext ab
  obtain ⟨a, b⟩ := ab
  simp only [matCoords, Matrix.single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h : p = a ∧ q = b
  · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1.symm, h'.2.symm⟩]

/-- A chart applied to coordinates is the combination of its matrix units. -/
theorem chart_mulVec_eq_sum {C : FinSuperStarAlgebra} {s : ℕ} {par : Fin s → ZMod 2} (ch : MatrixChart C s par)
    (w : Fin s × Fin s → ℂ) : ch.c *ᵥ w = ∑ pq : Fin s × Fin s, w pq • chartUnit ch pq.1 pq.2 := by
  have hw : w = ∑ pq : Fin s × Fin s, w pq • Pi.single pq 1 := by
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun pq _ => ?_
  rw [Matrix.mulVec_smul, chartUnit, matCoords_single]

/-- **The corner of a minimal central projection is a matrix summand** of size `s`, `k = s²`, with unit the
projection. -/
theorem exists_summand_of_minimalCentral {w : Fin A.N → ℂ} (hw : A.Central w) (hww : A.mul w w = w)
    (hws : A.sstar w = w) (hmin : A.MinimalCentral w) (hw0 : w ≠ 0) {k : ℕ} {V : Matrix (Fin A.N) (Fin k) ℂ}
    (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = A.leftMat w) :
    ∃ s : ℕ, k = s ^ 2 ∧ ∃ S : MatrixSummand A s, S.c *ᵥ matCoords (1 : Matrix (Fin s) (Fin s) ℂ) = w := by
  have hwE : (forgetParity A).EvenCentral w := ⟨one_mulVec w, fun y => hw y⟩
  have hww' : (forgetParity A).mul w w = w := hww
  have hws' : (forgetParity A).sstar w = w := hws
  have hV2' : V * Vᴴ = (forgetParity A).leftMat w := hV2
  have hCγ : (corner hwE hww' hws' hV1 hV2').γ = 1 := by
    change Vᴴ * (1 : Matrix (Fin A.N) (Fin A.N) ℂ) * V = 1
    rw [Matrix.mul_one, hV1]
  have hCs : (corner hwE hww' hws' hV1 hV2').GradedSimple :=
    corner_gradedSimple hwE hww' hws' hV1 hV2' fun e he hee hez => hmin e he.2 hee hez
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      subst h
      apply hw0
      apply leftMat_injective
      rw [← hV2, map_zero]
      ext i j
      simp [Matrix.mul_apply]
    · exact h
  obtain ⟨s, -, hN, par, ⟨ch⟩⟩ := exists_matrixChart_of_trivialParity
    (A := (corner hwE hww' hws' hV1 hV2').standardize) (standardize_γ.trans hCγ)
    (gradedSimple_rescale _ _ hCs) standard_standardize hk
  set C := corner hwE hww' hws' hV1 hV2' with hC
  set σ := C.standardScale with hσ
  have hm : ∀ x y, A.mul (V *ᵥ x) (V *ᵥ y) = V *ᵥ C.mul x y := fun x y => (corner_mul hwE hww' hws' hV1 hV2' x y).symm
  have hst : ∀ x, A.sstar (V *ᵥ x) = V *ᵥ C.sstar x := fun x => (corner_st_eq hwE hww' hws' hV1 hV2' x).symm
  let E : Fin s → Fin s → Fin A.N → ℂ := fun p q => V *ᵥ scaledUnit σ standardScale_ne_zero ch p q
  have hmul : ∀ p q p' q', A.mul (E p q) (E p' q') = if q = p' then E p q' else 0 := by
    intro p q p' q'
    change A.mul (V *ᵥ _) (V *ᵥ _) = _
    rw [hm, scaledUnit_mul σ standardScale_ne_zero ch p q p' q']
    split_ifs
    · rfl
    · exact mulVec_zero V
  have hstar : ∀ p q, A.sstar (E p q) = E q p := fun p q => by
    change A.sstar (V *ᵥ _) = V *ᵥ _
    rw [hst, scaledUnit_sstar σ standardScale_ne_zero ch p q]
  have hsum : ∑ p, E p p = w := by
    change ∑ p, V *ᵥ scaledUnit σ standardScale_ne_zero ch p p = w
    rw [← mulVec_sum, sum_scaledUnit σ standardScale_ne_zero ch]
    exact corner_u_eq hwE hww' hws' hV1 hV2'
  have hrange : ∀ y, ∃ a : Fin s × Fin s → ℂ, A.mul (∑ p, E p p) y = ∑ pq, a pq • E pq.1 pq.2 := by
    intro y
    rw [hsum]
    let x : Fin C.standardize.N → ℂ := Vᴴ *ᵥ A.mul w y
    have hx : V *ᵥ x = A.mul w y :=
      corner_proj hwE hww' hws' hV1 hV2' (show (forgetParity A).mul w (A.mul w y) = A.mul w y by
        change A.mul w (A.mul w y) = A.mul w y
        rw [← mul_assoc', hww])
    have hx2 : ch.c *ᵥ (ch.cᴴ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, ch.coiso, Matrix.one_mulVec]
    refine ⟨fun pq => (σ : ℂ) * (ch.cᴴ *ᵥ x) pq, ?_⟩
    conv_lhs => rw [← hx, ← hx2]
    rw [chart_mulVec_eq_sum]
    erw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun pq _ => ?_
    change V *ᵥ ((ch.cᴴ *ᵥ x) pq • chartUnit ch pq.1 pq.2) =
      ((σ : ℂ) * (ch.cᴴ *ᵥ x) pq) • (V *ᵥ scaledUnit σ standardScale_ne_zero ch pq.1 pq.2)
    erw [Matrix.mulVec_smul, scaledUnit, Matrix.mulVec_smul, smul_smul]
    rw [mul_comm (σ : ℂ) _, mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero' σ standardScale_ne_zero), mul_one]
    rfl
  refine ⟨s, hN, MatrixSummand.ofUnits E hmul hstar (by rw [hsum]; exact hw) hrange (by rw [hsum]; exact hw0), ?_⟩
  change (Matrix.of fun i (pq : Fin s × Fin s) => E pq.1 pq.2 i) *ᵥ matCoords (1 : Matrix (Fin s) (Fin s) ℂ) = w
  rw [of_mulVec_eq_sum (fun pq : Fin s × Fin s => E pq.1 pq.2), Fintype.sum_prod_type, ← hsum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p (fun q _ hq => by simp [matCoords, Matrix.one_apply, Ne.symm hq]) (by simp)]
  simp [matCoords]

/-- The unit `c(1)` of a matrix summand. -/
abbrev MatrixSummand.unit {s : ℕ} (S : MatrixSummand A s) : Fin A.N → ℂ :=
  S.c *ᵥ matCoords (1 : Matrix (Fin s) (Fin s) ℂ)

/-- **A graded block is one matrix summand or two** (of matrix type, or of Clifford type), with orthogonal units
summing to the unit of the block. -/
theorem exists_block_summands (Z : A.EvenBlocks) (l : Fin Z.r) :
    ∃ (t s : ℕ) (S : Fin t → MatrixSummand A s),
      ((t = 1 ∧ Z.k l = s ^ 2) ∨ (t = 2 ∧ Z.k l = 2 * s ^ 2)) ∧ ∑ i, (S i).unit = Z.z l ∧
      ∀ i i', A.mul (S i).unit (S i').unit = if i = i' then (S i).unit else 0 := by
  rcases block_type (Z.central l) (Z.idem l) (Z.ne l) (fun e he hee hez => Z.z_minimal l he hee hez) with
    hmin | ⟨p, hp, hpp, -, horth, hsum, hpmin, hγmin⟩
  · obtain ⟨s, hks, S, hS⟩ := exists_summand_of_minimalCentral (Z.central l).2 (Z.idem l) (Z.sa l) hmin (Z.ne l)
      (Z.iso l) (Z.range l)
    refine ⟨1, s, fun _ => S, Or.inl ⟨rfl, hks⟩, ?_, fun i i' => ?_⟩
    · rw [Fin.sum_univ_one]; exact hS
    · rw [if_pos (Subsingleton.elim i i')]
      change A.mul S.unit S.unit = S.unit
      rw [show S.unit = Z.z l from hS, Z.idem l]
  · have hp0 : p ≠ 0 := by
      intro h
      rw [h, mulVec_zero, add_zero] at hsum
      exact Z.ne l hsum.symm
    have hq0 : A.γ *ᵥ p ≠ 0 := by
      intro h
      apply hp0
      rw [← γ_γ p, h, mulVec_zero]
    have hps : A.sstar p = p := sstar_eq_of_minimalCentral hp hpp hp0 hpmin
    have hqc : A.Central (A.γ *ᵥ p) := central_γ hp
    have hqq : A.mul (A.γ *ᵥ p) (A.γ *ᵥ p) = A.γ *ᵥ p := γ_idem hpp
    have hqs : A.sstar (A.γ *ᵥ p) = A.γ *ᵥ p := sstar_eq_of_minimalCentral hqc hqq hq0 hγmin
    have hLp : (A.leftMat p)ᴴ = A.leftMat p := by rw [← leftMat_star, hps]
    have hLLp : A.leftMat p * A.leftMat p = A.leftMat p := by rw [← leftMat_mul, hpp]
    have hLq : (A.leftMat (A.γ *ᵥ p))ᴴ = A.leftMat (A.γ *ᵥ p) := by rw [← leftMat_star, hqs]
    have hLLq : A.leftMat (A.γ *ᵥ p) * A.leftMat (A.γ *ᵥ p) = A.leftMat (A.γ *ᵥ p) := by rw [← leftMat_mul, hqq]
    obtain ⟨kp, Vp, hVp1, hVp2⟩ := exists_projection_isometry _ hLp hLLp
    obtain ⟨kq, Vq, hVq1, hVq2⟩ := exists_projection_isometry _ hLq hLLq
    have hdim := k_eq_two_mul_trace Z l hsum hVp1 hVp2
    have hkpq : kp = kq := by
      have h1 : ((kp : ℕ) : ℂ) = (A.leftMat p).trace := by rw [← hVp2, trace_isometry hVp1]
      have h2 : ((kq : ℕ) : ℂ) = (A.leftMat (A.γ *ᵥ p)).trace := by rw [← hVq2, trace_isometry hVq1]
      rw [trace_leftMat_γ] at h2
      exact_mod_cast h1.trans h2.symm
    obtain ⟨sp, hksp, Sp, hSp⟩ := exists_summand_of_minimalCentral hp hpp hps hpmin hp0 hVp1 hVp2
    obtain ⟨sq, hksq, Sq, hSq⟩ := exists_summand_of_minimalCentral hqc hqq hqs hγmin hq0 hVq1 hVq2
    have hs : sq = sp := Nat.pow_left_injective (n := 2) (by norm_num) (hksq.symm.trans (hkpq.symm.trans hksp))
    subst hs
    have hpq : A.mul (A.γ *ᵥ p) p = 0 := by rw [hp (A.γ *ᵥ p)]; exact horth
    refine ⟨2, sq, ![Sp, Sq], Or.inr ⟨rfl, by rw [hdim, hksp]⟩, ?_, fun i i' => ?_⟩
    · rw [Fin.sum_univ_two]
      change Sp.unit + Sq.unit = Z.z l
      rw [show Sp.unit = p from hSp, show Sq.unit = A.γ *ᵥ p from hSq, hsum]
    · have e0 : (![Sp, Sq] 0).unit = p := hSp
      have e1 : (![Sp, Sq] 1).unit = A.γ *ᵥ p := hSq
      fin_cases i <;> fin_cases i'
      · simp only [Fin.zero_eta, Fin.isValue, if_true, e0, hpp]
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, e0, e1, horth, zero_ne_one, if_false]
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, e0, e1, hpq, one_ne_zero, if_false]
      · simp only [Fin.isValue, Fin.mk_one, if_true, e1, hqq]

/-- **The grade-zero algebra is a sum of full matrix algebras of spaces of one dimension `n`** (Section 17.6,
Lemma 17.21): for a special `A` whose graded blocks all have one dimension `K` (Lemma 17.19),
there are `n` and, for every graded block `l`, one summand (`K = n²`) or two (`K = 2 n²`, the Clifford blocks) that
are the algebras of all `n × n` matrices, with orthogonal units summing to the unit of the block; the sizes `s l` of
the summands are all `n`. -/
theorem exists_matrixSummands (Z : A.EvenBlocks) {K : ℕ} (hK : ∀ l, Z.k l = K) :
    ∃ (n : ℕ) (t s : Fin Z.r → ℕ) (S : ∀ l, Fin (t l) → MatrixSummand A (s l)), (∀ l, s l = n) ∧
      (∀ l, (t l = 1 ∧ K = n ^ 2) ∨ (t l = 2 ∧ K = 2 * n ^ 2)) ∧ (∀ l, ∑ i, (S l i).unit = Z.z l) ∧
      ∀ l i i', A.mul (S l i).unit (S l i').unit = if i = i' then (S l i).unit else 0 := by
  choose t s S hts hsum horth using exists_block_summands Z
  by_cases hr : Z.r = 0
  · exact ⟨0, t, s, S, fun l => absurd l.2 (by omega), fun l => absurd l.2 (by omega), hsum, horth⟩
  set l₀ : Fin Z.r := ⟨0, Nat.pos_of_ne_zero hr⟩
  have hpos : ∀ l, 0 < s l := by
    intro l
    rcases hts l with ⟨-, h⟩ | ⟨-, h⟩
    · exact Nat.pos_of_ne_zero fun h0 => Z.k_ne_zero' l (by rw [h, h0]; rfl)
    · exact Nat.pos_of_ne_zero fun h0 => Z.k_ne_zero' l (by rw [h, h0]; rfl)
  have hsame : ∀ l, s l = s l₀ ∧ t l = t l₀ := by
    intro l
    have hkl : Z.k l = Z.k l₀ := (hK l).trans (hK l₀).symm
    rcases hts l with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hts l₀ with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨Nat.pow_left_injective (n := 2) (by norm_num) (h2.symm.trans (hkl.trans h4)), h1.trans h3.symm⟩
    · exact absurd (h2.symm.trans (hkl.trans h4)) (SymPlGH.Evaluation.Odd.Matching.sq_ne_two_mul_sq (hpos l₀))
    · exact absurd (h4.symm.trans (hkl.symm.trans h2)) (SymPlGH.Evaluation.Odd.Matching.sq_ne_two_mul_sq (hpos l))
    · refine ⟨Nat.pow_left_injective (n := 2) (by norm_num) ?_, h1.trans h3.symm⟩
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (h2.symm.trans (hkl.trans h4))
  refine ⟨s l₀, t, s, S, fun l => (hsame l).1, fun l => ?_, hsum, horth⟩
  rcases hts l with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨h1, by rw [← hK l, h2, (hsame l).1]⟩
  · right; exact ⟨h1, by rw [← hK l, h2, (hsame l).1]⟩

/-- **The inner product of every summand is `n · tr(x* y)`** for a special `A` whose graded blocks have one
dimension. -/
theorem exists_matrixSummands_inner (hsp : A.m * A.mᴴ = 1) (Z : A.EvenBlocks) {K : ℕ} (hK : ∀ l, Z.k l = K) :
    ∃ (n : ℕ) (t s : Fin Z.r → ℕ) (S : ∀ l, Fin (t l) → MatrixSummand A (s l)), (∀ l, s l = n) ∧
      (∀ l, (t l = 1 ∧ K = n ^ 2) ∨ (t l = 2 ∧ K = 2 * n ^ 2)) ∧ (∀ l, ∑ i, (S l i).unit = Z.z l) ∧
      (∀ l i i', A.mul (S l i).unit (S l i').unit = if i = i' then (S l i).unit else 0) ∧
      ∀ l i (X Y : Matrix (Fin (s l)) (Fin (s l)) ℂ),
        inner ((S l i).c *ᵥ matCoords X) ((S l i).c *ᵥ matCoords Y) = (n : ℂ) * (Xᴴ * Y).trace := by
  obtain ⟨n, t, s, S, hs, h1, h2, h3⟩ := exists_matrixSummands Z hK
  refine ⟨n, t, s, S, hs, h1, h2, h3, fun l i X Y => ?_⟩
  rw [(S l i).inner_eq hsp X Y, show ((s l : ℕ) : ℂ) = (n : ℂ) by exact_mod_cast hs l]

end SymPlGH.Paper.Section17
