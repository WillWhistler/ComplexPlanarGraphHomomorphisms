module

public import SymPlGH.Paper.Section14StepsDisplacement

/-!
# The algebra of a side from flat atoms (Section 14.6, `The algebra of a side', the step `Absolute values')

Let `P_0, …, P_{r-1}` be pairwise orthogonal orthogonal projections with sum `I`, with `P_0 𝟙 = 𝟙`, all of whose
nonzero entries have the absolute value `1/r` and which all have the support of `P_0`. Then (`sideAlgebra_of_atoms`)
they are the minimal projections of an algebra of a side (`SideAlgebra`): `P_g(x, x) = 1/r`; the supports of the rows
of `P_0` divide the colours into parts of `r` colours each; `P_0` is the sum of the averaging projections of the
parts; every `P_g` vanishes between different parts; and on each part `P_g` is the projection onto a vector all of
whose entries have the absolute value `r^{-1/2}` (`rank_one_entry`: equality in the Cauchy–Schwarz inequality for
the columns of `P_g`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDisplacement

open Matrix
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Equality in the Cauchy–Schwarz inequality for the columns of a projection**: if `|P(ρ, x)|² = P(ρ, ρ) P(x, x)`
and `|P(ρ, y)|² = P(ρ, ρ) P(y, y)`, then `P(x, y) P(ρ, ρ) = P(x, ρ) P(ρ, y)`. -/
theorem rank_one_entry {P : Matrix ι ι ℂ} (herm : Pᴴ = P) (idem : P * P = P) {ρ x y : ι} (hρ : P ρ ρ ≠ 0)
    (hx : Complex.normSq (P ρ x) = (P ρ ρ).re * (P x x).re)
    (hy : Complex.normSq (P ρ y) = (P ρ ρ).re * (P y y).re) :
    P x y * P ρ ρ = P x ρ * P ρ y := by
  let col : ι → EuclideanSpace ℂ ι := fun a => WithLp.toLp 2 (fun z => P z a)
  have inner_col : ∀ a b, inner ℂ (col a) (col b) = P a b := by
    intro a b
    have h := congrFun (congrFun (show Pᴴ * P = P by rw [herm, idem]) a) b
    rw [← h, EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [conjTranspose_apply, mul_comm]; rfl
  have norm_col : ∀ a, ‖col a‖ ^ 2 = (P a a).re := by
    intro a
    rw [@norm_sq_eq_re_inner ℂ, inner_col]; rfl
  have diag_real : ∀ a, P a a = ((P a a).re : ℂ) := by
    intro a
    have h := congrFun (congrFun herm a) a
    rw [conjTranspose_apply] at h
    exact (Complex.conj_eq_iff_re.mp h).symm
  have cs : ∀ b, Complex.normSq (P ρ b) = (P ρ ρ).re * (P b b).re →
      col b = (P ρ b / P ρ ρ) • col ρ := by
    intro b hb
    have e : ‖inner ℂ (col ρ) (col b)‖ = ‖col ρ‖ * ‖col b‖ := by
      rw [inner_col]
      have h1 : ‖P ρ b‖ ^ 2 = (‖col ρ‖ * ‖col b‖) ^ 2 := by
        rw [mul_pow, norm_col, norm_col, ← hb, Complex.sq_norm]
      exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h1
    have t := ((norm_inner_eq_norm_tfae ℂ (col ρ) (col b)).out 1 2).mp e
    rcases t with h0 | h1
    · exfalso; apply hρ; rw [← inner_col, h0, inner_zero_left]
    · rw [h1, inner_col, inner_col]
  have ex := cs x hx
  have ey := cs y hy
  have hxy : P x y = inner ℂ (col x) (col y) := (inner_col x y).symm
  rw [hxy, ex, ey, inner_smul_left, inner_smul_right, inner_col]
  have hxρ : P x ρ = conj (P ρ x) := by
    have h := congrFun (congrFun herm x) ρ
    rw [conjTranspose_apply] at h
    rw [← h]; rfl
  have hρρ : conj (P ρ ρ) = P ρ ρ := by
    rw [diag_real ρ, Complex.conj_ofReal]
  rw [hxρ, map_div₀, hρρ]
  field_simp

/-- **Equality in the triangle inequality**: complex numbers with sum `1` and sum of absolute values `1` are
nonnegative reals. -/
theorem eq_norm_of_sum {κ : Type} [Fintype κ] (z : κ → ℂ) (hs : ∑ k, z k = 1) (hn : ∑ k, ‖z k‖ = 1) (k : κ) :
    z k = (‖z k‖ : ℂ) := by
  have hre : ∀ j, (z j).re ≤ ‖z j‖ := fun j => Complex.re_le_norm (z j)
  have sumre : ∑ j, (z j).re = 1 := by
    have := congrArg Complex.re hs
    rwa [Complex.re_sum, Complex.one_re] at this
  have eqk : (z k).re = ‖z k‖ := by
    by_contra hne
    have lt : (z k).re < ‖z k‖ := lt_of_le_of_ne (hre k) hne
    have : ∑ j, (z j).re < ∑ j, ‖z j‖ :=
      Finset.sum_lt_sum (fun j _ => hre j) ⟨k, Finset.mem_univ _, lt⟩
    linarith
  have him : (z k).im = 0 := by
    have h1 := Complex.sq_norm (z k)
    rw [Complex.normSq_apply, ← eqk] at h1
    nlinarith [sq_nonneg (z k).im]
  apply Complex.ext
  · simp [eqk]
  · simp [him]


/-- **The algebra of a side from flat atoms** (the step `Absolute values'). -/
theorem sideAlgebra_of_atoms {r : ℕ} [NeZero r] (P : Fin r → Matrix ι ι ℂ) (herm : ∀ g, (P g)ᴴ = P g)
    (orth : ∀ g h, P g * P h = if g = h then P g else 0) (sum : ∑ g, P g = 1)
    (unit : P 0 *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1)
    (abs : ∀ g x y, P g x y ≠ 0 → ‖P g x y‖ = 1 / (r : ℝ)) (supp : ∀ g x y, P g x y ≠ 0 ↔ P 0 x y ≠ 0) :
    ∃ (d : ℕ) (A : SideAlgebra ι r d), ∀ g, A.E g = P g := by
  classical
  have rpos : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have rne : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have idem : ∀ g, P g * P g = P g := fun g => by rw [orth]; simp
  have conjE : ∀ g x y, conj (P g x y) = P g y x := by
    intro g x y
    have h := congrFun (congrFun (herm g) y) x
    rw [conjTranspose_apply] at h
    exact h
  -- the squares of a row
  have rowsq : ∀ g x, ∑ y, ‖P g x y‖ ^ 2 = (P g x x).re := by
    intro g x
    have h := congrFun (congrFun (idem g) x) x
    rw [Matrix.mul_apply] at h
    have h' : ∑ y, P g x y * conj (P g x y) = P g x x := by
      rw [← h]; exact Finset.sum_congr rfl fun y _ => by rw [conjE]
    have := congrArg Complex.re h'
    rw [Complex.re_sum] at this
    rw [← this]
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have diag_real : ∀ g x, P g x x = ((P g x x).re : ℂ) := by
    intro g x; exact (Complex.conj_eq_iff_re.mp (conjE g x x)).symm
  have diag0 : ∀ x, P 0 x x ≠ 0 := by
    intro x h0
    have z : ∀ y, P 0 x y = 0 := by
      have h1 := rowsq 0 x
      rw [h0, Complex.zero_re] at h1
      intro y
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg ‖P 0 x y‖)).mp h1 y (Finset.mem_univ _)
      exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)
    have := congrFun unit x
    simp only [mulVec, dotProduct, z, zero_mul, Finset.sum_const_zero] at this
    exact zero_ne_one this
  have diag : ∀ g x, P g x x = ((1 / (r : ℝ) : ℝ) : ℂ) := by
    intro g x
    have hne : P g x x ≠ 0 := (supp g x x).mpr (diag0 x)
    have hn := abs g x x hne
    have hre : 0 ≤ (P g x x).re := by rw [← rowsq]; exact Finset.sum_nonneg fun y _ => sq_nonneg _
    rw [diag_real g x]
    congr 1
    rw [← hn, ← Complex.norm_of_nonneg hre, ← diag_real]
  have normv : ∀ g x y, P g x y ≠ 0 → Complex.normSq (P g x y) = (1 / (r : ℝ)) ^ 2 := by
    intro g x y h
    rw [← Complex.sq_norm, abs g x y h]
  -- the count of a row of the vacuum
  have count : ∀ x, ((Finset.univ.filter fun y => P 0 x y ≠ 0).card : ℝ) = r := by
    intro x
    have h1 := rowsq 0 x
    rw [diag 0 x, Complex.ofReal_re] at h1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => P 0 x y ≠ 0)] at h1
    have e1 : ∑ y ∈ Finset.univ.filter (fun y => P 0 x y ≠ 0), ‖P 0 x y‖ ^ 2 =
        ((Finset.univ.filter fun y => P 0 x y ≠ 0).card : ℝ) * (1 / (r : ℝ)) ^ 2 := by
      rw [Finset.sum_congr rfl fun y hy => by rw [abs 0 x y (Finset.mem_filter.mp hy).2], Finset.sum_const,
        nsmul_eq_mul]
    have e2 : ∑ y ∈ Finset.univ.filter (fun y => ¬ P 0 x y ≠ 0), ‖P 0 x y‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun y hy => by
        rw [not_not.mp (Finset.mem_filter.mp hy).2, norm_zero]; ring
    rw [e1, e2, add_zero] at h1
    field_simp at h1
    linarith
  have vacNorm : ∀ x y, P 0 x y = (‖P 0 x y‖ : ℂ) := by
    intro x y
    refine eq_norm_of_sum (fun y => P 0 x y) ?_ ?_ y
    · have := congrFun unit x
      simpa [mulVec, dotProduct] using this
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => P 0 x y ≠ 0)]
      rw [Finset.sum_congr rfl fun y hy => abs 0 x y (Finset.mem_filter.mp hy).2, Finset.sum_const,
        nsmul_eq_mul, count x]
      rw [Finset.sum_eq_zero fun y hy => by rw [not_not.mp (Finset.mem_filter.mp hy).2, norm_zero]]
      field_simp
      simp
  -- the parts
  let rel : ι → ι → Prop := fun x y => P 0 x y ≠ 0
  have rrefl : ∀ x, rel x x := diag0
  have rsymm : ∀ {x y}, rel x y → rel y x := by
    intro x y h h0; apply h; rw [← conjE, h0, map_zero]
  have rtrans : ∀ {x y z}, rel x y → rel y z → rel x z := by
    intro x y z hxy hyz h0
    have e := congrFun (congrFun (idem 0) x) z
    rw [Matrix.mul_apply, h0] at e
    have e' : ((∑ w, ‖P 0 x w‖ * ‖P 0 w z‖ : ℝ) : ℂ) = 0 := by
      rw [← e, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [Complex.ofReal_mul, ← vacNorm, ← vacNorm]
    rw [Complex.ofReal_eq_zero] at e'
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => mul_nonneg (norm_nonneg (P 0 x w))
      (norm_nonneg (P 0 w z)))).mp e' y (Finset.mem_univ _)
    rcases mul_eq_zero.mp this with h | h
    · exact hxy (norm_eq_zero.mp h)
    · exact hyz (norm_eq_zero.mp h)
  let S : Setoid ι := ⟨rel, ⟨rrefl, rsymm, rtrans⟩⟩
  let Q := Quotient S
  let eQ := Fintype.equivFin Q
  let part : ι → Fin (Fintype.card Q) := fun x => eQ (Quotient.mk S x)
  let rep : Fin (Fintype.card Q) → ι := fun p => (eQ.symm p).out
  have part_iff : ∀ x y, part x = part y ↔ rel x y := by
    intro x y
    constructor
    · intro h; exact Quotient.exact (eQ.injective h)
    · intro h; exact congrArg eQ (Quotient.sound h)
  have part_rep : ∀ p, part (rep p) = p := by
    intro p; simp only [part, rep, Quotient.out_eq, Equiv.apply_symm_apply]
  have rel_rep : ∀ x, rel x (rep (part x)) := fun x => (part_iff _ _).mp (part_rep (part x)).symm
  let v : Fin r → ι → ℂ := fun g x => (Real.sqrt r : ℂ) * P g x (rep (part x))
  have sqr : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = r := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt rpos.le]; rfl
  refine ⟨Fintype.card Q, ⟨P, part, ?_, v, ?_, ?_, orth, sum, ?_⟩, fun g => rfl⟩
  · intro p
    have e : (Finset.univ.filter fun x => part x = p) = Finset.univ.filter fun y => P 0 (rep p) y ≠ 0 := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have h' : part y = part (rep p) := by rw [part_rep, h]
        exact rsymm ((part_iff _ _).mp h')
      · intro h
        rw [← part_rep p]
        exact (part_iff _ _).mpr (rsymm h)
    rw [e]
    exact_mod_cast count (rep p)
  · intro g a b
    split_ifs with hab
    · set ρ := rep (part a)
      have ha : rel a ρ := rel_rep a
      have hb : rel b ρ := by have := rel_rep b; rwa [← hab] at this
      have hρa : P g ρ a ≠ 0 := (supp g ρ a).mpr (rsymm ha)
      have hρb : P g ρ b ≠ 0 := (supp g ρ b).mpr (rsymm hb)
      have hρρ : P g ρ ρ ≠ 0 := (supp g ρ ρ).mpr (diag0 ρ)
      have key := rank_one_entry (herm g) (idem g) hρρ
        (by rw [normv g ρ a hρa, diag g ρ, diag g a, Complex.ofReal_re]; ring)
        (by rw [normv g ρ b hρb, diag g ρ, diag g b, Complex.ofReal_re]; ring) (x := a) (y := b)
      simp only [v, ρ] at key ⊢
      rw [show rep (part b) = rep (part a) by rw [hab]]
      rw [diag g] at key
      rw [map_mul, Complex.conj_ofReal, conjE]
      have : P g a b = (r : ℂ) * (P g a (rep (part a)) * P g (rep (part a)) b) := by
        rw [← key]; push_cast; rw [mul_comm, mul_assoc, one_div, inv_mul_cancel₀ rne, mul_one]
      rw [this, ← sqr]; ring
    · have hn : ¬ rel a b := fun h => hab ((part_iff a b).mpr h)
      exact not_not.mp (fun h => hn ((supp g a b).mp h))
  · intro g a
    have ha : P g a (rep (part a)) ≠ 0 := (supp g _ _).mpr (rel_rep a)
    simp only [v]
    rw [map_mul, Complex.conj_ofReal]
    have e : conj (P g a (rep (part a))) * P g a (rep (part a)) = ((1 / (r : ℝ)) ^ 2 : ℝ) := by
      rw [mul_comm, Complex.mul_conj, normv g a _ ha]
    calc (Real.sqrt r : ℂ) * conj (P g a (rep (part a))) * ((Real.sqrt r : ℂ) * P g a (rep (part a)))
        = ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) * (conj (P g a (rep (part a))) * P g a (rep (part a))) := by ring
      _ = (r : ℂ)⁻¹ := by
        rw [sqr, e]; push_cast; field_simp
  · intro a b
    split_ifs with hab
    · have h := (part_iff a b).mp hab
      rw [vacNorm a b, abs 0 a b h]; push_cast; ring
    · exact not_not.mp (fun h => hab ((part_iff a b).mpr h))

end SymPlGH.Paper.StepsDisplacement
