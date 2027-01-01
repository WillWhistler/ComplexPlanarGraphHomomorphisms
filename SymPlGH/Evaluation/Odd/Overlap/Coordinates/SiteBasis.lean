module

public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Genuine

/-!
# The basis of shifts and clocks of one spin space

Theorem 15.22 and its proof: starting from a common eigenvector, diagonalise the
clocks and let the shifts generate the basis; the eigencharacters differ, and their number, the spin
dimension, is the square root of the order of the group. The basis is homogeneous, and the parity is affine on
the coordinate group and equals a scalar times a clock.

For a projective group basis `u` of `M_n` with `|D| = n²`, split `D = A ⊕ B` into isotropic clocks
`A`, containing the parity index, and shifts `B` (`exists_symplecticSplit`). Both are Lagrangian
and `|B| = n` (`split_card`). Rescale the clocks and the shifts to representations `Z`, `X`
(`exists_rep`). A nonzero column of `∑_{a ∈ A} Z_a` is a homogeneous algebraic common fixed
vector of the clocks; normalise it to `e₀`. The vectors `e_b = X_b e₀`, `b ∈ B`, are orthonormal
(distinct clock characters), homogeneous of parity `p₀ + deg b`, and
`u_{a+b} e_{b'} = κ · ω(a, b') e_{b+b'}` (`exists_shiftClockBasis`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ShiftClock

open Matrix
open scoped ComplexOrder

variable {r : Type} [Fintype r] [DecidableEq r] {par : r → ZMod 2}
  {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  {u : D → Matrix r r ℂ} {deg : D → ZMod 2}

/-- The cardinalities of a split: `|A| |B| = |D|`. -/
theorem card_mul_of_split {A B : AddSubgroup D} (inf : A ⊓ B = ⊥) (sup : A ⊔ B = ⊤) :
    Nat.card A * Nat.card B = Nat.card D := by
  rw [← Nat.card_prod]
  apply Nat.card_eq_of_bijective (fun p : A × B => (p.1 : D) + p.2)
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ e
    simp only at e
    have h1 : (a : D) - a' = b' - b := by rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
    have mem : (a : D) - a' ∈ A ⊓ B := ⟨A.sub_mem a.2 a'.2, h1 ▸ B.sub_mem b'.2 b.2⟩
    rw [inf, AddSubgroup.mem_bot, sub_eq_zero] at mem
    have mem' : (b' : D) = b := by rw [← sub_eq_zero, ← h1, mem, sub_self]
    exact Prod.ext (Subtype.ext mem) (Subtype.ext mem'.symm)
  · intro d
    have : d ∈ A ⊔ B := by rw [sup]; exact AddSubgroup.mem_top d
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp this
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

/-- **The two halves of a split are Lagrangian, of equal size.** -/
theorem split_card {ω : D → D → ℂ} (hω : AlternatingForm ω) (nd : Nondegenerate ω)
    {A B : AddSubgroup D} (isoA : hω.Isotropic A) (isoB : hω.Isotropic B) (inf : A ⊓ B = ⊥)
    (sup : A ⊔ B = ⊤) :
    hω.perp A = A ∧ hω.perp B = B ∧ Nat.card A = Nat.card B ∧
      Nat.card B * Nat.card B = Nat.card D := by
  have hAB := card_mul_of_split inf sup
  have pA := hω.card_mul_card_perp nd A
  have pB := hω.card_mul_card_perp nd B
  have lA : Nat.card A ≤ Nat.card (hω.perp A) := AddSubgroup.card_le_of_le isoA
  have lB : Nat.card B ≤ Nat.card (hω.perp B) := AddSubgroup.card_le_of_le isoB
  have posA : 0 < Nat.card A := Nat.card_pos
  have posB : 0 < Nat.card B := Nat.card_pos
  have AB : Nat.card A ≤ Nat.card B := by
    have : Nat.card A * Nat.card A ≤ Nat.card A * Nat.card B := by
      rw [hAB, ← pA]; exact Nat.mul_le_mul_left _ lA
    exact Nat.le_of_mul_le_mul_left this posA
  have BA : Nat.card B ≤ Nat.card A := by
    have : Nat.card B * Nat.card B ≤ Nat.card A * Nat.card B := by
      rw [hAB, ← pB]; exact Nat.mul_le_mul_left _ lB
    exact Nat.le_of_mul_le_mul_right this posB
  have eqAB := le_antisymm AB BA
  have cpA : Nat.card (hω.perp A) = Nat.card A := by
    have : Nat.card A * Nat.card (hω.perp A) = Nat.card A * Nat.card A := by
      rw [pA, ← hAB, eqAB]
    exact Nat.eq_of_mul_eq_mul_left posA this
  have cpB : Nat.card (hω.perp B) = Nat.card B := by
    have : Nat.card B * Nat.card (hω.perp B) = Nat.card B * Nat.card B := by
      rw [pB, ← hAB, eqAB]
    exact Nat.eq_of_mul_eq_mul_left posB this
  refine ⟨(AddSubgroup.eq_of_le_of_card_ge isoA cpA.le).symm,
    (AddSubgroup.eq_of_le_of_card_ge isoB cpB.le).symm, eqAB, ?_⟩
  rw [← hAB, eqAB]

/-- Normalisation of a nonzero vector with algebraic entries by an algebraic scalar. -/
theorem exists_normalize {w : r → ℂ} (hw : w ≠ 0) (alg : ∀ i, w i ∈ algNum) :
    ∃ s : ℂ, s ≠ 0 ∧ s ∈ algNum ∧ star (s • w) ⬝ᵥ (s • w) = 1 := by
  set N := star w ⬝ᵥ w
  have Npos : 0 < N := lt_of_le_of_ne (dotProduct_star_self_nonneg w)
    (Ne.symm (star_dot_self_ne_zero hw))
  have Nre : N = ((N.re : ℝ) : ℂ) := (Complex.ext rfl (Complex.pos_iff.mp Npos).2.symm)
  have repos : 0 < N.re := (Complex.pos_iff.mp Npos).1
  set t : ℝ := Real.sqrt N.re
  have tpos : 0 < t := Real.sqrt_pos.mpr repos
  have tsq : ((t : ℂ)) ^ 2 = N := by
    rw [Nre, ← Complex.ofReal_pow, Real.sq_sqrt repos.le]
  have t0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tpos.ne'
  have Nalg : N ∈ algNum := by
    simp only [N, dotProduct]
    exact sum_mem fun i _ => mul_mem (star_mem_algNum (alg i)) (alg i)
  have talg : (t : ℂ) ∈ algNum := mem_algNum_of_pow two_pos (by rw [tsq]; exact Nalg)
  refine ⟨(t : ℂ)⁻¹, inv_ne_zero t0, inv_mem talg, ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : star ((t : ℂ)⁻¹) = (t : ℂ)⁻¹ := by rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [this, ← sq, inv_pow, tsq, inv_mul_cancel₀ (star_dot_self_ne_zero hw)]

/-- **The basis of shifts and clocks of one spin space** (Step 5; Lemma 10.8). -/
structure ShiftClockBasis (hb : Structure.IsProjectiveBasis par u deg) [Nonempty r] where
  /-- The clocks. -/
  A : AddSubgroup D
  /-- The shifts. -/
  B : AddSubgroup D
  /-- The new basis is indexed by the shifts. -/
  σ : r ≃ B
  /-- The change of basis: its column `k` is `e_{σ k}`. -/
  mat : Matrix r r ℂ
  unitary : matᴴ * mat = 1
  algebraic : AlgMat mat
  /-- The parity of `e₀`. -/
  par₀ : ZMod 2
  homogeneous : ∀ i k, mat i k ≠ 0 → par i = par₀ + deg (σ k)
  inf : A ⊓ B = ⊥
  sup : A ⊔ B = ⊤
  /-- Every basis element acts as a scalar times a clock character times a shift. -/
  monomial : ∀ a ∈ A, ∀ b ∈ B, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ k k',
    (matᴴ * u (a + b) * mat) k k' = if (σ k : D) = b + σ k' then κ * comm hb a (σ k') else 0
  /-- The clock characters separate the clocks. -/
  sep : ∀ a ∈ A, (∀ b ∈ B, comm hb a b = 1) → a = 0
  /-- The clocks are even. -/
  degA : ∀ a ∈ A, deg a = 0

/-- Moving a matrix across the inner product on the right. -/
theorem dot_mulVec_adj (M : Matrix r r ℂ) (e y : r → ℂ) :
    star e ⬝ᵥ (M *ᵥ y) = star (Mᴴ *ᵥ e) ⬝ᵥ y := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

/-- Moving a matrix across the inner product on the left. -/
theorem dot_mulVec_left (M : Matrix r r ℂ) (e y : r → ℂ) :
    star (M *ᵥ e) ⬝ᵥ y = star e ⬝ᵥ (Mᴴ *ᵥ y) := by
  rw [dot_mulVec_adj, conjTranspose_conjTranspose]

/-- Entry formula for `Mᴴ U M` as the pairing of two columns of `M` through `U`. -/
theorem entry_conj (M U : Matrix r r ℂ) (k k' : r) :
    (Mᴴ * U * M) k k' = star (fun i => M i k) ⬝ᵥ (U *ᵥ fun i => M i k') := by
  simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Dividing a unitary by a scalar of modulus one gives a unitary. -/
theorem scaled_unitary {U : Matrix r r ℂ} (hU : Uᴴ * U = 1) {c : ℂ} (hc : star c * c = 1) :
    (c⁻¹ • U)ᴴ * (c⁻¹ • U) = 1 := by
  rw [conjTranspose_smul, smul_mul_smul_comm, hU, star_inv₀, ← mul_inv, hc, inv_one, one_smul]

/-- The sign map on `ZMod 2` is injective. -/
theorem sgn_inj {e f : ZMod 2} (h : Algebra.Super.sgn e = Algebra.Super.sgn f) : e = f := by
  rcases Algebra.Super.zmod2_cases e with rfl | rfl <;>
    rcases Algebra.Super.zmod2_cases f with rfl | rfl
  · rfl
  · rw [Algebra.Super.sgn_zero, Algebra.Super.sgn_one] at h; norm_num at h
  · rw [Algebra.Super.sgn_zero, Algebra.Super.sgn_one] at h; norm_num at h
  · rfl

section Rep

variable (A : AddSubgroup D) (Z : D → Matrix r r ℂ)
  (Zlaw : ∀ a ∈ A, ∀ a' ∈ A, Z a * Z a' = Z (a + a'))
include Zlaw

open Classical in
/-- Multiplying the sum of the representatives over the subgroup `A` by one of them on the left
    leaves the sum unchanged. -/
theorem rep_mul_sum {a : D} (ha : a ∈ A) : Z a * ∑ a' : A, Z a' = ∑ a' : A, Z a' := by
  rw [Matrix.mul_sum]
  calc ∑ a' : A, Z a * Z a' = ∑ a' : A, Z ((Equiv.addLeft (⟨a, ha⟩ : A) a' : A) : D) :=
        Finset.sum_congr rfl fun a' _ => Zlaw a ha a' a'.2
    _ = ∑ a' : A, Z a' := Equiv.sum_comp (Equiv.addLeft (⟨a, ha⟩ : A)) (fun a' : A => Z a')

open Classical in
/-- Multiplying the sum of the representatives over the subgroup `A` by one of them on the right
    leaves the sum unchanged. -/
theorem rep_sum_mul {a : D} (ha : a ∈ A) : (∑ a' : A, Z a') * Z a = ∑ a' : A, Z a' := by
  rw [Matrix.sum_mul]
  calc ∑ a' : A, Z a' * Z a = ∑ a' : A, Z ((Equiv.addRight (⟨a, ha⟩ : A) a' : A) : D) :=
        Finset.sum_congr rfl fun a' _ => Zlaw a' a'.2 a ha
    _ = ∑ a' : A, Z a' := Equiv.sum_comp (Equiv.addRight (⟨a, ha⟩ : A)) (fun a' : A => Z a')

open Classical in
/-- **A homogeneous algebraic unit vector fixed by the clocks**: a normalised nonzero column of
`∑_{a ∈ A} Z_a`, homogeneous because the grading is a clock. -/
theorem exists_fixed_vector {f : r → ℂ} (hf0 : f ≠ 0) (Zf : ∀ a ∈ A, Z a *ᵥ f = f)
    (Zalg : ∀ a ∈ A, AlgMat (Z a)) {g₀ : D} (gA : g₀ ∈ A) {c : ℂ}
    (hΓ : Algebra.Super.gradingOp par = c • Z g₀) :
    ∃ e₀ : r → ℂ, (∀ a ∈ A, Z a *ᵥ e₀ = e₀) ∧ star e₀ ⬝ᵥ e₀ = 1 ∧
      (∃ p : ZMod 2, ∀ i, e₀ i ≠ 0 → par i = p) ∧ ∀ i, e₀ i ∈ algNum := by
  classical
  set P : Matrix r r ℂ := ∑ a : A, Z a with hP
  have Pf : P *ᵥ f = (Fintype.card A : ℂ) • f := by
    rw [hP, Matrix.sum_mulVec, Finset.sum_congr rfl (fun (a : A) _ => Zf a a.2), Finset.sum_const,
      Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have P0 : P ≠ 0 := by
    intro h
    rw [h, Matrix.zero_mulVec] at Pf
    rcases smul_eq_zero.mp Pf.symm with h1 | h1
    · exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h1
    · exact hf0 h1
  obtain ⟨j, hj⟩ : ∃ j, (fun i => P i j) ≠ 0 := by
    by_contra h
    push Not at h
    exact P0 (Matrix.ext fun i j => congrFun (h j) i)
  set col : r → ℂ := fun i => P i j with hcol
  have Pcol : ∀ a ∈ A, Z a *ᵥ col = col := fun a ha => by
    ext i
    have := congrFun (congrFun (rep_mul_sum A Z Zlaw ha) i) j
    rw [Matrix.mul_apply] at this
    simp only [mulVec, dotProduct, col, hP]
    exact this
  have ΓP : Algebra.Super.gradingOp par * P = P * Algebra.Super.gradingOp par := by
    rw [hΓ, smul_mul_assoc, Matrix.mul_smul, hP, rep_mul_sum A Z Zlaw gA,
      rep_sum_mul A Z Zlaw gA]
  have colHom : ∀ i, col i ≠ 0 → par i = par j := fun i hi => by
    have := congrFun (congrFun ΓP i) j
    rw [Algebra.Super.gradingOp, diagonal_mul, mul_diagonal] at this
    exact sgn_inj (mul_left_cancel₀ hi (by rw [mul_comm]; exact this))
  have colAlg : ∀ i, col i ∈ algNum := fun i =>
    algMat_sum Finset.univ (fun a : A => Z a) (fun a _ => Zalg a a.2) i j
  obtain ⟨s, -, salg, snorm⟩ := exists_normalize hj colAlg
  refine ⟨s • col, fun a ha => by rw [mulVec_smul, Pcol a ha], snorm, ⟨par j, fun i hi => ?_⟩,
    fun i => ?_⟩
  · apply colHom
    intro h0
    apply hi
    simp [h0]
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_mem salg (colAlg i)

end Rep

/-- **Distinct clock characters make the shifted vectors orthogonal.** -/
theorem dot_shift_eq_zero (Z X : D → Matrix r r ℂ) (w : D → D → ℂ) {e₀ : r → ℂ} {a c : D}
    (Ze : Z a *ᵥ e₀ = e₀) (Zu : (Z a)ᴴ * Z a = 1) (ZX : Z a * X c = w a c • (X c * Z a))
    (hac : w a c ≠ 1) : star e₀ ⬝ᵥ (X c *ᵥ e₀) = 0 := by
  have Zadj : (Z a)ᴴ *ᵥ e₀ = e₀ := by
    conv_lhs => rw [← Ze]
    rw [mulVec_mulVec, Zu, one_mulVec]
  set T := star e₀ ⬝ᵥ (X c *ᵥ e₀)
  have : T = w a c * T := by
    calc T = star ((Z a)ᴴ *ᵥ e₀) ⬝ᵥ (X c *ᵥ e₀) := by rw [Zadj]
      _ = star e₀ ⬝ᵥ (Z a *ᵥ (X c *ᵥ e₀)) := (dot_mulVec_adj (Z a) e₀ (X c *ᵥ e₀)).symm
      _ = w a c * T := by
        rw [mulVec_mulVec, ZX, smul_mulVec, ← mulVec_mulVec, Ze, dotProduct_smul, smul_eq_mul]
  have h1 : (1 - w a c) * T = 0 := by rw [sub_mul, one_mul, ← this, sub_self]
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (Ne.symm hac))

variable (hb : Structure.IsProjectiveBasis par u deg)
include hb

open Classical in
/-- The clocks and shifts of a split, rescaled to representations. -/
structure SplitReps [Nonempty r] where
  A : AddSubgroup D
  B : AddSubgroup D
  g₀ : D
  gA : g₀ ∈ A
  inf : A ⊓ B = ⊥
  sup : A ⊔ B = ⊤
  pA : (alternating hb).perp A = A
  pB : (alternating hb).perp B = B
  isoA : (alternating hb).Isotropic A
  cardB : Fintype.card B = Fintype.card r
  hωg : ∀ h, comm hb g₀ h = Algebra.Super.sgn (deg h)
  Z : D → Matrix r r ℂ
  X : D → Matrix r r ℂ
  μ : D → ℂ
  ν : D → ℂ
  hZ : ∀ a ∈ A, Z a = (μ a)⁻¹ • u a
  hX : ∀ b ∈ B, X b = (ν b)⁻¹ • u b
  μ0 : ∀ a ∈ A, μ a ≠ 0
  ν0 : ∀ b ∈ B, ν b ≠ 0
  Zlaw : ∀ a ∈ A, ∀ a' ∈ A, Z a * Z a' = Z (a + a')
  Xlaw : ∀ b ∈ B, ∀ b' ∈ B, X b * X b' = X (b + b')
  Zu : ∀ a ∈ A, (Z a)ᴴ * Z a = 1
  Xu : ∀ b ∈ B, (X b)ᴴ * X b = 1
  Zalg : ∀ a ∈ A, AlgMat (Z a)
  Xalg : ∀ b ∈ B, AlgMat (X b)
  f : r → ℂ
  hf0 : f ≠ 0
  Zf : ∀ a ∈ A, Z a *ᵥ f = f
  cΓ : ℂ
  hΓ : Algebra.Super.gradingOp par = cΓ • Z g₀

open Classical in
/-- When the basis has size the square of the dimension, split representatives exist. -/
theorem exists_splitReps [Nonempty r] (card : Fintype.card D = Fintype.card r ^ 2) :
    Nonempty (SplitReps hb) := by
  classical
  have hω := alternating hb
  have nd := nondegenerate hb card
  obtain ⟨g₀, cΓ, -, two, hΓ, hωg⟩ := exists_grading_index hb card
  obtain ⟨A, B, gA, isoA, isoB, inf, sup⟩ := hω.exists_symplecticSplit nd g₀ two
  obtain ⟨pA, pB, -, cBB⟩ := split_card hω nd isoA isoB inf sup
  have comA : ∀ a ∈ A, ∀ a' ∈ A, u a * u a' = u a' * u a := fun a ha a' ha' => by
    rw [comm_spec hb a a', isoA ha' a ha, one_smul]
  have comB : ∀ b ∈ B, ∀ b' ∈ B, u b * u b' = u b' * u b := fun b hb' b' hb'' => by
    rw [comm_spec hb b b', isoB hb'' b hb', one_smul]
  obtain ⟨μ, f, hf0, hμ, lawZ⟩ := exists_rep hb A comA
  obtain ⟨ν, f', hf'0, hν, lawX⟩ := exists_rep hb B comB
  have μ0 : ∀ a ∈ A, μ a ≠ 0 := fun a ha h0 => by
    have := (hμ a ha).2.1; rw [h0, mul_zero] at this; exact zero_ne_one this
  have ν0 : ∀ b ∈ B, ν b ≠ 0 := fun b hb' h0 => by
    have := (hν b hb').2.1; rw [h0, mul_zero] at this; exact zero_ne_one this
  have cardB : Fintype.card B = Fintype.card r := by
    have h := cBB
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card, sq] at h
    exact Nat.mul_self_inj.mp h
  refine ⟨⟨A, B, g₀, gA, inf, sup, pA, pB, isoA, cardB, hωg, fun a => (μ a)⁻¹ • u a,
    fun b => (ν b)⁻¹ • u b, μ, ν, fun _ _ => rfl, fun _ _ => rfl, μ0, ν0, lawZ, lawX,
    fun a ha => scaled_unitary (hb.unitary a) (hμ a ha).2.1,
    fun b hb' => scaled_unitary (hb.unitary b) (hν b hb').2.1,
    fun a ha => (algMat_of_isAlgebraic (hb.algebraic a)).smul (inv_mem (hμ a ha).2.2),
    fun b hb' => (algMat_of_isAlgebraic (hb.algebraic b)).smul (inv_mem (hν b hb').2.2),
    f, hf0, fun a ha => ?_, cΓ * μ g₀, ?_⟩⟩
  · rw [smul_mulVec, (hμ a ha).1, smul_smul, inv_mul_cancel₀ (μ0 a ha), one_smul]
  · rw [hΓ, smul_smul, mul_assoc, mul_inv_cancel₀ (μ0 g₀ gA), mul_one]

namespace SplitReps

variable {hb} [Nonempty r] (R : SplitReps hb)

/-- The shift at zero is the identity. -/
theorem X0 : R.X 0 = 1 := by
  have h := R.Xlaw 0 R.B.zero_mem 0 R.B.zero_mem
  rw [add_zero] at h
  have u0 := R.Xu 0 R.B.zero_mem
  calc R.X 0 = (R.X 0)ᴴ * R.X 0 * R.X 0 := by rw [u0, Matrix.one_mul]
    _ = 1 := by rw [Matrix.mul_assoc, h, u0]

/-- The adjoint of the representative `X b` is `X (-b)`. -/
theorem Xadj {b : D} (hb' : b ∈ R.B) : (R.X b)ᴴ = R.X (-b) := by
  calc (R.X b)ᴴ = (R.X b)ᴴ * (R.X b * R.X (-b)) := by
        rw [R.Xlaw b hb' _ (R.B.neg_mem hb'), add_neg_cancel, R.X0, Matrix.mul_one]
    _ = R.X (-b) := by rw [← Matrix.mul_assoc, R.Xu b hb', Matrix.one_mul]

/-- A clock and a shift commute up to the commutator scalar. -/
theorem ZX {a b : D} (ha : a ∈ R.A) (hb' : b ∈ R.B) :
    R.Z a * R.X b = comm hb a b • (R.X b * R.Z a) := by
  rw [R.hZ a ha, R.hX b hb', smul_mul_smul_comm, comm_spec hb a b, smul_smul, smul_mul_smul_comm,
    smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  ring

/-- Every nonzero element of `B` has a partner in `A` with nontrivial commutator. -/
theorem exists_clock_partner {c : D} (hc : c ∈ R.B) (c0 : c ≠ 0) :
    ∃ a ∈ R.A, comm hb a c ≠ 1 := by
  by_contra h
  push Not at h
  have : c ∈ (alternating hb).perp R.A := h
  rw [R.pA] at this
  have h2 : c ∈ R.A ⊓ R.B := ⟨this, hc⟩
  rw [R.inf, AddSubgroup.mem_bot] at h2
  exact c0 h2

/-- The basis unitary of `a + b`, with `a` in `A` and `b` in `B`, is a nonzero multiple of `Z a * X
    b`. -/
theorem u_add {a b : D} (ha : a ∈ R.A) (hb' : b ∈ R.B) :
    ∃ κ : ℂ, κ ≠ 0 ∧ u (a + b) = κ • (R.Z a * R.X b) := by
  obtain ⟨k₀, hk₀⟩ := hb.law a b
  have k0 := law_ne_zero hb hk₀
  refine ⟨R.μ a * R.ν b * k₀⁻¹, mul_ne_zero (mul_ne_zero (R.μ0 a ha) (R.ν0 b hb')) (inv_ne_zero k0),
    ?_⟩
  rw [R.hZ a ha, R.hX b hb', smul_mul_smul_comm, hk₀, smul_smul, smul_smul]
  have : R.μ a * R.ν b * k₀⁻¹ * ((R.μ a)⁻¹ * (R.ν b)⁻¹) * k₀ = 1 := by
    field_simp [R.μ0 a ha, R.ν0 b hb', k0]
  rw [this, one_smul]

end SplitReps

open Classical in
/-- **Existence of the basis of shifts and clocks.** -/
theorem exists_shiftClockBasis [Nonempty r] (card : Fintype.card D = Fintype.card r ^ 2) :
    Nonempty (ShiftClockBasis hb) := by
  classical
  obtain ⟨R⟩ := exists_splitReps hb card
  obtain ⟨e₀, Ze, enorm, ⟨p, eHom⟩, eAlg⟩ := exists_fixed_vector R.A R.Z R.Zlaw R.hf0 R.Zf R.Zalg
    R.gA R.hΓ
  let σ : r ≃ R.B := Fintype.equivOfCardEq R.cardB.symm
  let E : r → r → ℂ := fun k => R.X (σ k) *ᵥ e₀
  let mat : Matrix r r ℂ := Matrix.of fun i k => E k i
  have colMat : ∀ k, (fun i => mat i k) = E k := fun k => rfl
  have inner : ∀ k k', star (E k) ⬝ᵥ E k' = if k = k' then 1 else 0 := fun k k' => by
    have e1 : star (E k) ⬝ᵥ E k' = star e₀ ⬝ᵥ (R.X ((σ k' : D) - σ k) *ᵥ e₀) := by
      simp only [E]
      rw [dot_mulVec_left, mulVec_mulVec, R.Xadj (σ k).2,
        R.Xlaw _ (R.B.neg_mem (σ k).2) _ (σ k').2, neg_add_eq_sub]
    rw [e1]
    split_ifs with h
    · rw [h, sub_self, R.X0, one_mulVec, enorm]
    · have hc : (σ k' : D) - σ k ∈ R.B := R.B.sub_mem (σ k').2 (σ k).2
      have c0 : (σ k' : D) - σ k ≠ 0 := by
        intro h0
        apply h
        apply σ.injective
        exact Subtype.ext (sub_eq_zero.mp h0).symm
      obtain ⟨a, ha, hac⟩ := R.exists_clock_partner hc c0
      exact dot_shift_eq_zero R.Z R.X (comm hb) (Ze a ha) (R.Zu a ha) (R.ZX ha hc) hac
  have shift : ∀ b (hb' : b ∈ R.B) k, R.X b *ᵥ E k = E (σ.symm ⟨b + σ k, R.B.add_mem hb' (σ k).2⟩) :=
    fun b hb' k => by
      simp only [E]
      rw [Equiv.apply_symm_apply, mulVec_mulVec, R.Xlaw b hb' _ (σ k).2]
  have clock : ∀ a ∈ R.A, ∀ k, R.Z a *ᵥ E k = comm hb a (σ k) • E k := fun a ha k => by
    simp only [E]
    rw [mulVec_mulVec, R.ZX ha (σ k).2, smul_mulVec, ← mulVec_mulVec, Ze a ha]
  refine ⟨⟨R.A, R.B, σ, mat, ?_, ?_, p, ?_, R.inf, R.sup, ?_, ?_, ?_⟩⟩
  · ext k k'
    have e := entry_conj mat 1 k k'
    rw [Matrix.mul_one] at e
    rw [e, one_mulVec, colMat, colMat, inner, Matrix.one_apply]
  · intro i k
    simp only [mat, Matrix.of_apply, E, mulVec, dotProduct]
    exact sum_mem fun l _ => mul_mem (R.Xalg _ (σ k).2 i l) (eAlg l)
  · intro i k hik
    simp only [mat, Matrix.of_apply, E, mulVec, dotProduct] at hik
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hik
    have hX' : u (σ k) i l ≠ 0 := by
      intro h0; apply left_ne_zero_of_mul hl
      rw [R.hX _ (σ k).2, Matrix.smul_apply, smul_eq_mul, h0, mul_zero]
    have h1 := hb.homogeneous _ i l hX'
    have h2 := eHom l (right_ne_zero_of_mul hl)
    rw [← h1, ← h2]
    have : par l + par l = 0 := by
      rcases Algebra.Super.zmod2_cases (par l) with e | e <;> rw [e] <;> decide
    linear_combination (exp := 1) -this
  · intro a ha b hb'
    obtain ⟨κ₀, κ0, hu⟩ := R.u_add ha hb'
    refine ⟨κ₀ * comm hb a b, mul_ne_zero κ0 ((alternating hb).ne_zero a b), fun k k' => ?_⟩
    rw [entry_conj, colMat, colMat, hu, smul_mulVec, ← mulVec_mulVec, shift b hb' k', clock a ha,
      Equiv.apply_symm_apply, dotProduct_smul, dotProduct_smul, inner, smul_eq_mul, smul_eq_mul]
    have ωadd : comm hb a (b + σ k') = comm hb a b * comm hb a (σ k') :=
      (alternating hb).right_add a b _
    simp only [ωadd]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd (by rw [h1, Equiv.apply_symm_apply]) h2
    · exact absurd (by rw [Equiv.eq_symm_apply]; exact Subtype.ext h2) h1
    · ring
  · intro a ha hab
    have : a ∈ (alternating hb).perp R.B := fun b hb' => by
      rw [(alternating hb).swap, hab b hb', inv_one]
    rw [R.pB] at this
    have h2 : a ∈ R.A ⊓ R.B := ⟨ha, this⟩
    rwa [R.inf, AddSubgroup.mem_bot] at h2
  · intro a ha
    have h1 := R.hωg a
    rw [R.isoA ha R.g₀ R.gA] at h1
    apply sgn_inj
    rw [← h1, Algebra.Super.sgn_zero]

end ShiftClock

end SymPlGH.Evaluation.Odd.Overlap
