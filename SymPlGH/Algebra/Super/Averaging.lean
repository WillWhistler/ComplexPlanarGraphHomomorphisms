module

public import SymPlGH.Algebra.Super.Basic

/-!
# (S3) The averaging map onto the graded commutant

Lemma 15.21: the trace-form reproducing identity
`∑_v u v ⊗ v^* = ∑_v v ⊗ v^* u` and the averaging map.

For an orthonormal basis `v` of a graded `*`-subalgebra `A` (for `Tr(xᴴ y)`), consisting of
homogeneous elements, and `b ∈ A`, the coefficients of `b v_i` and of `v_jᴴ b` in the bases `v`
and `vᴴ` are the same numbers `Tr(v_jᴴ b v_i)` (`reproducing`). With the signs
`(-1)^{|x||v_i|}` this gives `avg · b = (-1)^{|x||b|} b · avg` (`avg_mul`), the graded commutant.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-- A homogeneous `z` that supercommutes with the homogeneous elements of `A` lies in the graded
commutant. -/
theorem mem_gradedCommutant_of_hom {A : GradedStarSub par} {p : ZMod 2} {z : Matrix n n ℂ}
    (hz : IsHom par p z)
    (h : ∀ (q : ZMod 2) (y : Matrix n n ℂ), IsHom par q y → y ∈ A.carrier → z * y = sgn (p * q) • (y * z)) :
    z ∈ gradedCommutant par A.carrier := by
  intro y hy
  have h0 := h 0 _ (isHom_evenPart y) (evenPart_mem hy)
  have h1 := h 1 _ (isHom_oddPart y) (oddPart_mem hy)
  unfold Supercommutes
  rw [hz.evenPart_eq, hz.oddPart_eq]
  rcases zmod2_cases p with rfl | rfl
  · simp only [ite_true, zero_mul, mul_zero, sgn_zero, one_smul] at h0 h1 ⊢
    refine ⟨?_, by simp, by simp⟩
    conv_lhs => rw [← evenPart_add_oddPart (par := par) y]
    conv_rhs => rw [← evenPart_add_oddPart (par := par) y]
    rw [Matrix.mul_add, Matrix.add_mul, h0, h1]
  · have e : (1 : ZMod 2) ≠ 0 := by decide
    simp only [e, ite_false, mul_zero, mul_one, sgn_zero, sgn_one, one_smul, neg_smul] at h0 h1 ⊢
    exact ⟨by simp, h0, h1⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Expansion in an orthonormal spanning family. -/
theorem expand {S : Submodule ℂ (Matrix n n ℂ)} (v : ι → Matrix n n ℂ)
    (orth : ∀ i j, ((v i)ᴴ * v j).trace = if i = j then 1 else 0)
    (span : Submodule.span ℂ (Set.range v) = S) {w : Matrix n n ℂ} (hw : w ∈ S) :
    w = ∑ i, ((v i)ᴴ * w).trace • v i := by
  rw [← span] at hw
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Matrix.mul_sum, trace_sum, Finset.sum_eq_single i]
  · rw [Matrix.mul_smul, trace_smul, orth, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro j _ hj; rw [Matrix.mul_smul, trace_smul, orth, ite_eq_right (Ne.symm hj), smul_zero]
  · simp

section Averaging

variable (A : GradedStarSub par) (v : ι → Matrix n n ℂ)
  (hv : ∀ i, v i ∈ A.carrier)
  (orth : ∀ i j, ((v i)ᴴ * v j).trace = if i = j then 1 else 0)
  (span : Submodule.span ℂ (Set.range v) = Subalgebra.toSubmodule A.carrier)

include hv orth span in
/-- Expansion in the adjoint basis. -/
theorem expandStar {w : Matrix n n ℂ} (hw : w ∈ A.carrier) :
    w = ∑ i, (v i * w).trace • (v i)ᴴ := by
  have h := expand v orth span (A.star_mem w hw)
  have := congrArg conjTranspose h
  rw [conjTranspose_conjTranspose, conjTranspose_sum] at this
  refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [conjTranspose_smul, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, trace_mul_comm]

include hv orth span in
/-- **The reproducing identity**, left form. -/
theorem reproducing_left (s : ι → ℂ) (b x : Matrix n n ℂ) (hb : b ∈ A.carrier) :
    b * ∑ i, s i • (v i * x * (v i)ᴴ) =
      ∑ i, ∑ j, (s i * ((v j)ᴴ * b * v i).trace) • (v j * x * (v i)ᴴ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := expand v orth span (A.carrier.mul_mem hb (hv i))
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Finset.sum_mul, Finset.sum_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc (v j)ᴴ]

include hv orth span in
/-- **The reproducing identity**, right form. -/
theorem reproducing_right (s : ι → ℂ) (b x : Matrix n n ℂ) (hb : b ∈ A.carrier) :
    (∑ j, s j • (v j * x * (v j)ᴴ)) * b =
      ∑ j, ∑ i, (s j * ((v j)ᴴ * b * v i).trace) • (v j * x * (v i)ᴴ) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := expandStar A v hv orth span (A.carrier.mul_mem (A.star_mem _ (hv j)) hb)
  rw [Matrix.smul_mul, Matrix.mul_assoc]
  conv_lhs => rw [this]
  rw [Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, smul_smul, trace_mul_comm (v i)]

end Averaging

/-- **(S3) Averaging.** -/
theorem averaging : AveragingStatement := by
  intro n _ _ par A ι _ _ v pv hv hpv orth span x px hx avg
  have hvh : ∀ i, IsHom par (pv i) (v i) := hpv
  have hxh : IsHom par px x := hx
  -- `avg` is homogeneous of parity `px`
  have avgHom : IsHom par px avg := by
    refine IsHom.sum _ _ fun i => ?_
    refine IsHom.smul ?_ _
    have := ((hvh i).mul hxh).mul (hvh i).conjTranspose
    intro a b h
    rw [this a b h, add_comm (pv i) px, add_assoc, ← two_mul, show (2 : ZMod 2) = 0 by decide,
      zero_mul, add_zero]
  -- the graded commutation with homogeneous elements of `A`
  have comm : ∀ (q : ZMod 2) (b : Matrix n n ℂ), IsHom par q b → b ∈ A.carrier →
      avg * b = sgn (px * q) • (b * avg) := by
    intro q b hb hbA
    change (∑ j, sgn (px * pv j) • (v j * x * (v j)ᴴ)) * b =
      sgn (px * q) • (b * ∑ i, sgn (px * pv i) • (v i * x * (v i)ᴴ))
    rw [reproducing_right A v hv orth span _ b x hbA, reproducing_left A v hv orth span _ b x hbA]
    simp_rw [Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    by_cases h0 : ((v j)ᴴ * b * v i).trace = 0
    · simp [h0]
    · have hpar : pv j + q + pv i = 0 := by
        by_contra hne
        have hom := ((hvh j).conjTranspose.mul hb).mul (hvh i)
        have odd : IsHom par 1 ((v j)ᴴ * b * v i) := by
          intro a c hac
          rw [hom a c hac]
          rcases zmod2_cases (pv j + q + pv i) with e | e
          · exact absurd e hne
          · exact e
        exact h0 (trace_eq_zero_of_odd odd)
      have h22 : (2 : ZMod 2) = 0 := by decide
      have : pv j = q + pv i := by linear_combination hpar - (q + pv i) * h22
      rw [this, mul_add, sgn_add]
      ring_nf
  refine ⟨mem_gradedCommutant_of_hom avgHom comm, fun hxc => ?_⟩
  change ∑ i, sgn (px * pv i) • (v i * x * (v i)ᴴ) = x * ∑ i, v i * (v i)ᴴ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (supercommutes_hom_iff hxh (hvh i)).mp (hxc _ (hv i))
  have h' : v i * x = sgn (px * pv i) • (x * v i) := by
    rw [h, smul_smul, sgn_mul_self, one_smul]
  rw [h', Matrix.smul_mul, smul_smul, sgn_mul_self, one_smul, Matrix.mul_assoc]

end SymPlGH.Algebra.Super
