module

public import SymPlGH.Algebra.SuperStar.SuperDiagonalUnitsTyped
public import SymPlGH.Algebra.SuperStar.StarMatrixUnits

/-!
# Matrix units of the graded blocks by their type

Section 17 (homogeneous matrix units, first on the even matrix units for type Q, the balanced blocks of the
fermionic case having odd units; the graded-simple blocks `M(p|t)` and `Q_n`).

* A minimal central self-adjoint idempotent `w` has full matrix units of its corner with the parity forgotten
  (`exists_cornerMatrixUnits`): the chart units of the standard corner, rescaled and included.
* **Queer type.** A block of dimension `2 B²` is `p + γ p` with `p (γ p) = 0` (`exists_queerMatrixBlock`); with the
  matrix units `f_ab` of the corner of `p`, the elements `f_ab + γ f_ab` are even matrix units of the block
  (`queer_matUnit_mul`, `queer_matUnit_sstar`, `queer_matUnit_even`). So when all blocks have dimension `2 B²` there
  are even matrix units of all blocks, of size `B` (`exists_queerStarMatrixUnits`).
* **Matrix type.** When all blocks have dimension `B²`, the chart units of the graded charts of the blocks are matrix
  units of the blocks, homogeneous of the degree `π_p + π_q` for a parity pattern `π` of each block
  (`exists_matrixStarMatrixUnits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators

variable {A : FinSuperStarAlgebra}

/-! ## Full matrix units of a corner with the parity forgotten -/

/-- **A minimal central self-adjoint idempotent has full matrix units of its corner** with the parity forgotten: the
chart units of the standard corner, rescaled to its trace and included into `A`. -/
theorem exists_cornerMatrixUnits {w : Fin A.N → ℂ} (hw : A.Central w) (hww : A.mul w w = w)
    (hws : A.sstar w = w) (hmin : A.MinimalCentral w) {k : ℕ} {V : Matrix (Fin A.N) (Fin k) ℂ} (hV1 : Vᴴ * V = 1)
    (hV2 : V * Vᴴ = A.leftMat w) (hk : 0 < k) :
    ∃ s : ℕ, k = s ^ 2 ∧ ∃ f : Fin s → Fin s → Fin A.N → ℂ,
      (∀ a b c d, A.mul (f a b) (f c d) = if b = c then f a d else 0) ∧ (∀ a b, A.sstar (f a b) = f b a) ∧
      ∑ a, f a a = w ∧ (∀ a b, A.mul (f a b) w = f a b) ∧
      ∀ a x, ∃ ν : ℂ, A.mul (A.mul (f a a) x) (f a a) = ν • f a a := by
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
  refine ⟨s, hN, fun a b => V *ᵥ scaledUnit (corner hwE hww' hws' hV1 hV2').standardScale standardScale_ne_zero
    ch a b, fun a b c d => ?_, fun a b => ?_, ?_, fun a b => hzV _, fun a x => ?_⟩
  · rw [hm]
    refine (congrArg (V *ᵥ ·) (scaledUnit_mul _ _ ch a b c d)).trans ?_
    by_cases h : b = c
    · simp [h]
    · simp [h]
  · rw [hst]
    exact congrArg (V *ᵥ ·) (scaledUnit_sstar _ _ ch a b)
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

/-! ## Queer type -/

/-- **A block of dimension `2 B²` is of queer type with full matrix units of the corner of one half**: the block is
`p + γ p` for a central self-adjoint projection `p` with `p (γ p) = 0`, and the corner of `p` has matrix units `f_ab`
of size `B`. -/
theorem exists_queerMatrixBlock (Z : A.EvenBlocks) (l : Fin Z.r) {B : ℕ} (hB : 0 < B) (hkl : Z.k l = 2 * B ^ 2) :
    ∃ p : Fin A.N → ℂ, A.Central p ∧ A.mul p p = p ∧ A.sstar p = p ∧ A.mul p (A.γ *ᵥ p) = 0 ∧
      p + A.γ *ᵥ p = Z.z l ∧ ∃ f : Fin B → Fin B → Fin A.N → ℂ,
        (∀ a b c d, A.mul (f a b) (f c d) = if b = c then f a d else 0) ∧ (∀ a b, A.sstar (f a b) = f b a) ∧
        ∑ a, f a a = p ∧ (∀ a b, A.mul (f a b) p = f a b) ∧
        ∀ a x, ∃ ν : ℂ, A.mul (A.mul (f a a) x) (f a a) = ν • f a a := by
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
    obtain ⟨s, hs, f, hf1, hf2, hf3, hf4, hf5⟩ := exists_cornerMatrixUnits hp hpp hps hpmin hV1 hV2
      (by rw [hkp]; positivity)
    have hsB : s = B := Nat.pow_left_injective (by norm_num) (hs.symm.trans hkp)
    subst hsB
    exact ⟨p, hp, hpp, hps, horth, hsum, f, hf1, hf2, hf3, hf4, hf5⟩

section Queer

variable {P : Fin A.N → ℂ} (hP : A.Central P) (horth : A.mul P (A.γ *ᵥ P) = 0)

include hP horth in
/-- **The even matrix units of a block of queer type**: `(f_ab + γ f_ab) (f_cd + γ f_cd) = [b = c] (f_ad + γ f_ad)`
for matrix units `f` of the corner of `P`. -/
theorem queer_matUnit_mul {B : ℕ} {f : Fin B → Fin B → Fin A.N → ℂ}
    (hf1 : ∀ a b c d, A.mul (f a b) (f c d) = if b = c then f a d else 0) (hfP : ∀ a b, A.mul (f a b) P = f a b)
    (a b c d : Fin B) :
    A.mul (f a b + A.γ *ᵥ f a b) (f c d + A.γ *ᵥ f c d) = if b = c then f a d + A.γ *ᵥ f a d else 0 := by
  have c1 : A.mul (f a b) (A.γ *ᵥ f c d) = 0 := queer_orth horth (hfP a b) (queer_γP_mul_γ hP (hfP c d))
  have c2 : A.mul (A.γ *ᵥ f a b) (f c d) = 0 :=
    queer_orth' hP horth (queer_γ_mul_γP (hfP a b)) (queer_P_mul hP (hfP c d))
  rw [add_mul, mul_add, mul_add, c1, c2, ← γ_mul, hf1]
  by_cases h : b = c
  · rw [ite_eq_left h, ite_eq_left h, add_zero, zero_add]
  · rw [ite_eq_right h, ite_eq_right h, mulVec_zero, add_zero, add_zero]

include hP horth in
/-- **The diagonal even units of a block of queer type have scalar corners on even elements**: for `f` under `P` with
`f x f ∈ ℂ f`, the cross terms of `(f + γ f) x (f + γ f)` vanish and `γ f x γ f = γ (f x f)` for even `x`. -/
theorem queer_matUnit_corner {f x : Fin A.N → ℂ} (hfP : A.mul f P = f) (hcor : ∃ ν : ℂ, A.mul (A.mul f x) f = ν • f)
    (hx : A.γ *ᵥ x = x) :
    ∃ ν : ℂ, A.mul (A.mul (f + A.γ *ᵥ f) x) (f + A.γ *ᵥ f) = ν • (f + A.γ *ᵥ f) := by
  obtain ⟨ν, hν⟩ := hcor
  have hγP : A.Central (A.γ *ᵥ P) := central_γ hP
  have h1 : A.mul (A.mul f x) P = A.mul f x := by rw [mul_assoc', hP x, ← mul_assoc', hfP]
  have h2 : A.mul (A.mul (A.γ *ᵥ f) x) (A.γ *ᵥ P) = A.mul (A.γ *ᵥ f) x := by
    rw [mul_assoc', hγP x, ← mul_assoc', queer_γ_mul_γP hfP]
  have c1 : A.mul (A.mul f x) (A.γ *ᵥ f) = 0 := queer_orth horth h1 (queer_γP_mul_γ hP hfP)
  have c2 : A.mul (A.mul (A.γ *ᵥ f) x) f = 0 := queer_orth' hP horth h2 (queer_P_mul hP hfP)
  have c3 : A.mul (A.mul (A.γ *ᵥ f) x) (A.γ *ᵥ f) = ν • A.γ *ᵥ f := by
    rw [← hx, ← γ_mul, ← γ_mul, hν, mulVec_smul]
  refine ⟨ν, ?_⟩
  rw [add_mul, add_mul, mul_add, mul_add, hν, c1, c2, c3, add_zero, zero_add, smul_add]

end Queer

/-- The star of `f + γ f` is `f' + γ f'` for `f' = f*`. -/
theorem queer_matUnit_sstar {x y : Fin A.N → ℂ} (h : A.sstar x = y) :
    A.sstar (x + A.γ *ᵥ x) = y + A.γ *ᵥ y := by
  rw [sstar_add, ← γ_sstar, h]

/-- `f + γ f` is even. -/
theorem queer_matUnit_even (x : Fin A.N → ℂ) : A.γ *ᵥ (x + A.γ *ᵥ x) = x + A.γ *ᵥ x := by
  rw [mulVec_add, γ_γ, add_comm]

/-- **Even matrix units of the blocks of queer type** (Section 17 type Q; Lemma 17.19): when every block has the
dimension `2 B²`, the elements `f_ab + γ f_ab` of the matrix units of the corners of the halves are even matrix units
of all blocks, the diagonal ones of a block summing to its unit and forming diagonal units of the blocks with scalar
corners on even elements (`queer_matUnit_corner`). -/
theorem exists_queerStarMatrixUnits (Z : A.EvenBlocks) {B : ℕ} (hB : 0 < B) (hk : ∀ l, Z.k l = 2 * B ^ 2) :
    ∃ c : Fin Z.r → Fin B → Fin B → Fin A.N → ℂ, StarMatrixUnits A c ∧ (∀ l p q, A.γ *ᵥ c l p q = c l p q) ∧
      (∀ l, ∑ p, c l p p = Z.z l) ∧ ∃ Du : SuperDiagonalUnits A Z B, ∀ l p, Du.y l p = c l p p := by
  choose P hP hPP hPs horth hsum f hf1 hf2 hf3 hfP hfc using fun l => exists_queerMatrixBlock Z l hB (hk l)
  have hfz : ∀ l a b, A.mul (f l a b + A.γ *ᵥ f l a b) (Z.z l) = f l a b + A.γ *ᵥ f l a b := fun l a b => by
    have hPz : A.mul (P l) (Z.z l) = P l := by
      rw [← hsum l, mul_add, hPP, horth, add_zero]
    have hγz : A.mul (A.γ *ᵥ P l) (Z.z l) = A.γ *ᵥ P l := by
      have h := congrArg (A.γ *ᵥ ·) hPz
      simp only [γ_mul, (Z.central l).1] at h
      exact h
    have e1 : A.mul (f l a b) (Z.z l) = f l a b := by rw [← hfP l a b, mul_assoc', hPz]
    have e2 : A.mul (A.γ *ᵥ f l a b) (Z.z l) = A.γ *ᵥ f l a b := by
      rw [← queer_γ_mul_γP (hfP l a b), mul_assoc', hγz]
    rw [add_mul, e1, e2]
  have hmc : ∀ l p q l' p' q', A.mul (f l p q + A.γ *ᵥ f l p q) (f l' p' q' + A.γ *ᵥ f l' p' q') =
      if l = l' ∧ q = p' then f l p q' + A.γ *ᵥ f l p q' else 0 := fun l p q l' p' q' => by
    by_cases hl : l = l'
    · subst hl
      rw [queer_matUnit_mul (hP l) (horth l) (hf1 l) (hfP l)]
      by_cases hq : q = p'
      · rw [ite_eq_left hq, ite_eq_left ⟨rfl, hq⟩]
      · rw [ite_eq_right hq, ite_eq_right fun h => hq h.2]
    · rw [ite_eq_right fun h => hl h.1]
      have hzz : A.mul (Z.z l) (Z.z l') = 0 := by rw [Z.orth, ite_eq_right hl]
      have e' : f l' p' q' + A.γ *ᵥ f l' p' q' = A.mul (Z.z l') (f l' p' q' + A.γ *ᵥ f l' p' q') := by
        rw [← (Z.central l').2, hfz]
      calc A.mul (f l p q + A.γ *ᵥ f l p q) (f l' p' q' + A.γ *ᵥ f l' p' q')
          = A.mul (A.mul (f l p q + A.γ *ᵥ f l p q) (Z.z l))
              (A.mul (Z.z l') (f l' p' q' + A.γ *ᵥ f l' p' q')) := by rw [hfz, ← e']
        _ = A.mul (f l p q + A.γ *ᵥ f l p q) (A.mul (A.mul (Z.z l) (Z.z l'))
              (f l' p' q' + A.γ *ᵥ f l' p' q')) := by rw [mul_assoc', mul_assoc']
        _ = 0 := by rw [hzz, zero_mul, mul_zero]
  refine ⟨fun l a b => f l a b + A.γ *ᵥ f l a b, ⟨hmc, fun l p q => queer_matUnit_sstar (hf2 l p q), ?_⟩,
    fun l p q => queer_matUnit_even _, fun l => ?_, ?_⟩
  · have hl : ∀ l, ∑ a, (f l a a + A.γ *ᵥ f l a a) = Z.z l := fun l => by
      rw [Finset.sum_add_distrib, ← mulVec_sum, hf3, hsum]
    simp only [hl]
    exact Z.sum
  · rw [Finset.sum_add_distrib, ← mulVec_sum, hf3, hsum]
  · refine ⟨⟨fun l p => f l p p + A.γ *ᵥ f l p p, fun l p => queer_matUnit_even _, fun l p l' p' => ?_,
      fun l p => queer_matUnit_sstar (hf2 l p p), fun l => ?_,
      fun l p x hx => queer_matUnit_corner (hP l) (horth l) (hfP l p p) (hfc l p x) hx⟩, fun _ _ => rfl⟩
    · rw [hmc]
      by_cases h : l = l' ∧ p = p'
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · rw [ite_eq_right h, ite_eq_right h]
    · rw [Finset.sum_add_distrib, ← mulVec_sum, hf3, hsum]

/-! ## Matrix type -/

/-- The grading on both sides of a matrix unit is the sign of its degree. -/
theorem gradingOp_single_gradingOp {s : ℕ} (par : Fin s → ZMod 2) (p q : Fin s) :
    gradingOp par * Matrix.single p q (1 : ℂ) * gradingOp par = (sgn (par p) * sgn (par q)) • Matrix.single p q 1 := by
  ext a b
  simp only [gradingOp, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.single, Matrix.of_apply,
    smul_eq_mul]
  by_cases h : p = a ∧ q = b
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ite_true, mul_one]
  · simp only [h, ite_false, MulZeroClass.mul_zero, MulZeroClass.zero_mul]

/-- **The chart units of a block are homogeneous** of the degree of their indices. -/
theorem blockUnit_γ (Z : A.EvenBlocks) (l : Fin Z.r) {s : ℕ} {par : Fin s → ZMod 2}
    (ch : MatrixChart (Z.blockCorner l).standardize s par) (p q : Fin s) :
    A.γ *ᵥ Z.blockUnit l ch p q = (sgn (par p) * sgn (par q)) • Z.blockUnit l ch p q := by
  have key : (Z.blockCorner l).standardize.γ *ᵥ (ch.c *ᵥ matCoords (Matrix.single p q (1 : ℂ))) =
      (sgn (par p) * sgn (par q)) • (ch.c *ᵥ matCoords (Matrix.single p q (1 : ℂ))) := by
    rw [ch.parity, gradingOp_single_gradingOp]
    exact Matrix.mulVec_smul ch.c (sgn (par p) * sgn (par q)) (matCoords (Matrix.single p q (1 : ℂ)))
  have key' : ((Z.V l)ᴴ * A.γ * Z.V l) *ᵥ (fun i => (ch.c *ᵥ matCoords (Matrix.single p q (1 : ℂ))) i) =
      (sgn (par p) * sgn (par q)) • (ch.c *ᵥ matCoords (Matrix.single p q (1 : ℂ))) := key
  unfold EvenBlocks.blockUnit scaledUnit chartUnit
  rw [← corner_γ_eq (Z.central l) (Z.idem l) (Z.sa l) (Z.iso l) (Z.range l), mulVec_smul]
  erw [key']
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [Pi.smul_apply, Pi.smul_apply]
  simp only [Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
