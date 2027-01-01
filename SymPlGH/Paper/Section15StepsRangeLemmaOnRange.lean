module

public import SymPlGH.Paper.Section15StepsLifts
public import SymPlGH.Paper.Section15StepsStringsTransferIota
public import SymPlGH.Evaluation.Frames.Transport

/-!
# Lemma 13.3 for a passage on a range

A passage `c` of a label wire `D` through the range of a projection `Q` (`PassageOnRange`) is a unitary from
`D ⊗ Q` onto `Q ⊗ D`; beside the exchange on the complement of `Q` it is a unitary of the whole space which carries
the unit of `D` across. So the range lemma (Lemma 13.3, in its form with a transparent vector and the unit of
`D` carried across) applies: a projection `P ≤ Q` whose range contains a nonzero transparent vector, and whose
transported projection has its powers on finitely many lines, commutes with the passage.

* `onRangeBlock_mul_one_kron`, `onRangeBlock_kron_one_mul`: the blocks of `c (1 ⊗ M)` and `(M ⊗ 1) c`;
* `passOnRange_mul_range`, `passOnRange_range_mul`: `c (1 ⊗ Q) = c = (Q ⊗ 1) c`;
* `passOnRange_ones`: `c (𝟙 ⊗ a) = Q a ⊗ 𝟙`;
* `passOnRange_transportedProjection_eq`, `passOnRange_proj_comm`: the range lemma on a range.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
attribute [default_instance 101] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

section RangeOnRange

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

theorem kron_sub_right {A : Matrix D D ℂ} (B C : Matrix X X ℂ) : A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext p r; simp [Matrix.kroneckerMap_apply, mul_sub]

theorem kron_sub_left (A B : Matrix X X ℂ) {C : Matrix D D ℂ} : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext p r; simp [Matrix.kroneckerMap_apply, sub_mul]

theorem onRangeBlock_mul_one_kron (c : Matrix (X × D) (D × X) ℂ) (M : Matrix X X ℂ) (a b : D) :
    passageBlock (c * ((1 : Matrix D D ℂ) ⊗ₖ M)) a b = passageBlock c a b * M := by
  ext x x'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem onRangeBlock_kron_one_mul (c : Matrix (X × D) (D × X) ℂ) (M : Matrix X X ℂ) (a b : D) :
    passageBlock ((M ⊗ₖ (1 : Matrix D D ℂ)) * c) a b = M * passageBlock c a b := by
  ext x x'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem onRange_ext_block {c c' : Matrix (X × D) (D × X) ℂ} (h : ∀ a b, passageBlock c a b = passageBlock c' a b) :
    c = c' := by
  ext ⟨x, a⟩ ⟨b, x'⟩
  exact congrFun (congrFun (h a b) x) x'

variable {Q : Matrix X X ℂ} {c : Matrix (X × D) (D × X) ℂ}

theorem passOnRange_mul_range (hc : PassageOnRange Q c) : c * ((1 : Matrix D D ℂ) ⊗ₖ Q) = c :=
  onRange_ext_block fun a b => by rw [onRangeBlock_mul_one_kron]; exact (hc.2.2.1 a b).1

theorem passOnRange_range_mul (hc : PassageOnRange Q c) : (Q ⊗ₖ (1 : Matrix D D ℂ)) * c = c :=
  onRange_ext_block fun a b => by rw [onRangeBlock_kron_one_mul]; exact (hc.2.2.1 a b).2

/-- **The unit of `D` is carried across a passage on a range**: `c (𝟙 ⊗ a) = Q a ⊗ 𝟙`. -/
theorem passOnRange_ones (hc : PassageOnRange Q c) (v : X → ℂ) :
    c *ᵥ tensorVec (fun _ : D => (1 : ℂ)) v = tensorVec (Q *ᵥ v) (fun _ : D => (1 : ℂ)) := by
  funext ⟨x, d⟩
  have hs := hc.2.2.2.2.1 d
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tensorVec, one_mul, mul_one]
  rw [← hs]
  simp only [Matrix.sum_apply, Finset.sum_mul, passageBlock]
  exact Finset.sum_comm

theorem mul_proj_mul_adj {Y : Type} [Fintype Y] (A : Matrix Y (D × X) ℂ) {k : Matrix (D × X) (D × X) ℂ}
    (hk : k * k = k) (hkh : kᴴ = k) : A * k * Aᴴ = A * k * (A * k)ᴴ := by
  rw [conjTranspose_mul, hkh]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc k k, hk]

/-- The exchange `x ⊗ d ↦ d ⊗ x`, as a map `D ⊗ X → X ⊗ D`. -/
def rangeSwap : Matrix (X × D) (D × X) ℂ := Matrix.of fun p r => if p.1 = r.2 ∧ p.2 = r.1 then 1 else 0

theorem rangeSwap_apply (p : X × D) (r : D × X) :
    (rangeSwap : Matrix (X × D) (D × X) ℂ) p r = if p = (r.2, r.1) then 1 else 0 := by
  obtain ⟨x, d⟩ := p
  obtain ⟨d', x'⟩ := r
  simp only [rangeSwap, Matrix.of_apply, Prod.mk.injEq]

theorem rangeSwap_mulVec (u : D → ℂ) (v : X → ℂ) :
    (rangeSwap : Matrix (X × D) (D × X) ℂ) *ᵥ tensorVec u v = tensorVec v u := by
  funext ⟨x, d⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (d, x)]
  · simp [rangeSwap_apply, tensorVec, mul_comm]
  · intro r _ hr
    rw [rangeSwap_apply, if_neg (fun h => hr (by obtain ⟨r1, r2⟩ := r; simp only [Prod.mk.injEq] at h ⊢; obtain ⟨h1, h2⟩ := h; subst h1 h2; exact ⟨rfl, rfl⟩)), zero_mul]
  · simp

theorem rangeSwap_kron (M : Matrix X X ℂ) :
    (rangeSwap : Matrix (X × D) (D × X) ℂ) * ((1 : Matrix D D ℂ) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix D D ℂ)) * rangeSwap := by
  ext ⟨x, d⟩ ⟨d', x'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (d, x), Finset.sum_eq_single (x', d')]
  · simp only [rangeSwap_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, if_true, one_mul, mul_one]
    by_cases h : d = d'
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro r _ hr
    rw [rangeSwap_apply, if_neg (fun h => hr (by obtain ⟨r1, r2⟩ := r; simp only [Prod.mk.injEq] at h ⊢; obtain ⟨h1, h2⟩ := h; subst h1 h2; exact ⟨rfl, rfl⟩)), mul_zero]
  · simp
  · intro r _ hr
    rw [rangeSwap_apply, if_neg (fun h => hr (by obtain ⟨r1, r2⟩ := r; simp only [Prod.mk.injEq] at h ⊢; obtain ⟨h1, h2⟩ := h; subst h1 h2; exact ⟨rfl, rfl⟩)), zero_mul]
  · simp

theorem rangeSwap_unitary :
    (rangeSwap : Matrix (X × D) (D × X) ℂ)ᴴ * (rangeSwap : Matrix (X × D) (D × X) ℂ) = 1 ∧
      (rangeSwap : Matrix (X × D) (D × X) ℂ) * (rangeSwap : Matrix (X × D) (D × X) ℂ)ᴴ = 1 := by
  constructor
  · ext ⟨d, x⟩ ⟨d', x'⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single (x, d)]
    · simp only [Matrix.conjTranspose_apply, rangeSwap_apply, if_true, star_one, one_mul, Matrix.one_apply,
        Prod.mk.injEq]
      by_cases h1 : x = x' <;> by_cases h2 : d = d' <;> simp [h1, h2, eq_comm]
    · intro r _ hr
      rw [Matrix.conjTranspose_apply, rangeSwap_apply, if_neg (fun h => hr h), star_zero, zero_mul]
    · simp
  · ext ⟨x, d⟩ ⟨x', d'⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single (d, x)]
    · simp only [Matrix.conjTranspose_apply, rangeSwap_apply, if_true, one_mul, Matrix.one_apply,
        Prod.mk.injEq, apply_ite star, star_one, star_zero]
      by_cases h1 : x = x' <;> by_cases h2 : d = d' <;> simp [h1, h2, eq_comm]
    · intro r _ hr
      rw [rangeSwap_apply, if_neg (fun h => hr (by obtain ⟨r1, r2⟩ := r; simp only [Prod.mk.injEq] at h ⊢; obtain ⟨h1, h2⟩ := h; subst h1 h2; exact ⟨rfl, rfl⟩)), zero_mul]
    · simp

/-- **A passage on a range, completed by the exchange** on the complement of the range: a unitary of the whole
space. -/
def passOnRangeExt (Q : Matrix X X ℂ) (c : Matrix (X × D) (D × X) ℂ) : Matrix (X × D) (D × X) ℂ :=
  c + (rangeSwap : Matrix (X × D) (D × X) ℂ) * ((1 : Matrix D D ℂ) ⊗ₖ (1 - Q))

variable (hc : PassageOnRange Q c) (hQh : Qᴴ = Q) (hQQ : Q * Q = Q)
include hc hQh hQQ

theorem passOnRange_compl_right : c * ((1 : Matrix D D ℂ) ⊗ₖ (1 - Q)) = 0 := by
  rw [kron_sub_right, Matrix.mul_sub, passOnRange_mul_range hc, Matrix.one_kronecker_one, Matrix.mul_one,
    sub_self]

theorem passOnRange_compl_left : cᴴ * ((1 - Q) ⊗ₖ (1 : Matrix D D ℂ)) = 0 := by
  have h := congrArg conjTranspose (passOnRange_range_mul hc)
  rw [conjTranspose_mul, conjTranspose_kronecker, hQh, conjTranspose_one] at h
  rw [kron_sub_left, Matrix.mul_sub, h, Matrix.one_kronecker_one, Matrix.mul_one, sub_self]

theorem passOnRangeExt_unitary :
    (passOnRangeExt Q c)ᴴ * passOnRangeExt Q c = 1 ∧ passOnRangeExt Q c * (passOnRangeExt Q c)ᴴ = 1 := by
  have hcomp : IsOrthProjection (1 - Q) := (⟨hQQ, hQh⟩ : IsOrthProjection Q).compl
  set K : Matrix (D × X) (D × X) ℂ := (1 : Matrix D D ℂ) ⊗ₖ (1 - Q) with hK
  set E : Matrix (X × D) (D × X) ℂ := rangeSwap with hE
  have k1 : Kᴴ = K := by rw [hK, conjTranspose_kronecker, conjTranspose_one, hcomp.hermitian]
  have k2 : K * K = K := by rw [hK, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hcomp.idempotent]
  have hsw := rangeSwap_unitary (X := X) (D := D)
  have cr : c * K = 0 := passOnRange_compl_right hc hQh hQQ
  have cl : cᴴ * ((1 - Q) ⊗ₖ (1 : Matrix D D ℂ)) = 0 := passOnRange_compl_left hc hQh hQQ
  have cr' : K * cᴴ = 0 := by
    have := congrArg conjTranspose cr
    rwa [conjTranspose_mul, k1, conjTranspose_zero] at this
  have hEK : E * K = ((1 - Q) ⊗ₖ (1 : Matrix D D ℂ)) * E := rangeSwap_kron (1 - Q)
  have f2 : cᴴ * (E * K) = 0 := by rw [hEK, ← Matrix.mul_assoc, cl, Matrix.zero_mul]
  have f3 : (E * K)ᴴ * c = 0 := by
    have := congrArg conjTranspose f2
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
  have f4 : (E * K)ᴴ * (E * K) = K := by
    rw [conjTranspose_mul, k1, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hsw.1, Matrix.one_mul, k2]
  have g2 : E * K * cᴴ = 0 := by rw [Matrix.mul_assoc, cr', Matrix.mul_zero]
  have g3 : c * (E * K)ᴴ = 0 := by
    have := congrArg conjTranspose g2
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
  have g4 : E * K * (E * K)ᴴ = (1 - Q) ⊗ₖ (1 : Matrix D D ℂ) := by
    rw [conjTranspose_mul, k1, Matrix.mul_assoc E K, ← Matrix.mul_assoc K K, k2, ← Matrix.mul_assoc, hEK,
      Matrix.mul_assoc, hsw.2, Matrix.mul_one]
  have e1 : (1 : Matrix D D ℂ) ⊗ₖ Q + K = 1 := by
    rw [hK, ← Matrix.kronecker_add, add_sub_cancel, Matrix.one_kronecker_one]
  have e2 : Q ⊗ₖ (1 : Matrix D D ℂ) + (1 - Q) ⊗ₖ (1 : Matrix D D ℂ) = 1 := by
    rw [← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]
  unfold passOnRangeExt
  rw [← hE, ← hK]
  constructor
  · rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hc.1, f2, f3, f4, add_zero, zero_add, e1]
  · rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hc.2.1, g2, g3, g4, add_zero, zero_add,
      e2]

omit hQh hQQ in
theorem passOnRangeExt_anchor {v : X → ℂ} (hQv : Q *ᵥ v = v) (hvt : Transparent c v) (u : D → ℂ) :
    passOnRangeExt Q c *ᵥ tensorVec u v = tensorVec v u := by
  rw [passOnRangeExt, Matrix.add_mulVec, Transparent.anchor hvt, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hQv, sub_self]
  have : tensorVec u (0 : X → ℂ) = 0 := by funext p; simp [tensorVec]
  rw [this, Matrix.mulVec_zero, add_zero]

omit hQh hQQ in
theorem passOnRangeExt_ones (v : X → ℂ) :
    passOnRangeExt Q c *ᵥ tensorVec (fun _ : D => (1 : ℂ)) v = tensorVec v (fun _ : D => (1 : ℂ)) := by
  rw [passOnRangeExt, Matrix.add_mulVec, passOnRange_ones hc, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec,
    Matrix.one_mulVec, rangeSwap_mulVec]
  funext ⟨x, d⟩
  simp only [tensorVec, Pi.add_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  ring

/-- The transported range of a projection under the range is that of the passage on the range. -/
theorem passOnRange_transportedRange_eq {Pr : Matrix X X ℂ} (hP : IsOrthProjection Pr) (hPQ : Pr * Q = Pr) :
    transportedRange (passOnRangeExt Q c) Pr = transportedRange c Pr := by
  have hQP : Q * Pr = Pr := by
    have := congrArg conjTranspose hPQ
    rwa [conjTranspose_mul, hQh, hP.hermitian] at this
  have e : passOnRangeExt Q c * ((1 : Matrix D D ℂ) ⊗ₖ Pr) = c * ((1 : Matrix D D ℂ) ⊗ₖ Pr) := by
    rw [passOnRangeExt, Matrix.add_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.sub_mul, Matrix.one_mul, hQP, sub_self, Matrix.kronecker_zero, Matrix.mul_zero, add_zero]
  have hk : ((1 : Matrix D D ℂ) ⊗ₖ Pr) * ((1 : Matrix D D ℂ) ⊗ₖ Pr) = (1 : Matrix D D ℂ) ⊗ₖ Pr := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP.idempotent]
  have hkh : ((1 : Matrix D D ℂ) ⊗ₖ Pr)ᴴ = (1 : Matrix D D ℂ) ⊗ₖ Pr := by
    rw [conjTranspose_kronecker, conjTranspose_one, hP.hermitian]
  unfold transportedRange
  rw [mul_proj_mul_adj _ hk hkh, e, ← mul_proj_mul_adj _ hk hkh]

/-- The transported projection of a projection under the range is that of the passage on the range. -/
theorem passOnRange_transportedProjection_eq {Pr : Matrix X X ℂ} (hP : IsOrthProjection Pr) (hPQ : Pr * Q = Pr) :
    transportedProjection (passOnRangeExt Q c) Pr = transportedProjection c Pr := by
  unfold transportedProjection
  rw [passOnRange_transportedRange_eq hc hQh hQQ hP hPQ]

/-- **The range lemma for a passage on a range** (Lemma 13.3): a projection `P ≤ Q` whose range contains a
nonzero vector transparent for `c`, and whose transported projection has its powers on finitely many lines,
commutes with the passage: `c (1 ⊗ P) = (P ⊗ 1) c`. -/
theorem passOnRange_proj_comm [Nonempty D] {Pr : Matrix X X ℂ} (hP : IsOrthProjection Pr) (hPQ : Pr * Q = Pr)
    {v : X → ℂ} (hv : v ≠ 0) (hPv : Pr *ᵥ v = v) (hvt : Transparent c v)
    (hfin : FinitePowerRays (transportedProjection c Pr)) :
    c * ((1 : Matrix D D ℂ) ⊗ₖ Pr) = (Pr ⊗ₖ (1 : Matrix D D ℂ)) * c := by
  have hQP : Q * Pr = Pr := by
    have := congrArg conjTranspose hPQ
    rwa [conjTranspose_mul, hQh, hP.hermitian] at this
  have hQv : Q *ᵥ v = v := by rw [← hPv, Matrix.mulVec_mulVec, hQP]
  have hU := passOnRangeExt_unitary hc hQh hQQ
  have T : RangeTransport (passOnRangeExt Q c) v v Pr :=
    ⟨hU.1, hU.2, fun u => passOnRangeExt_anchor hc hQv hvt u, hP, hPv⟩
  rw [← passOnRange_transportedProjection_eq hc hQh hQQ hP hPQ] at hfin
  have hone : (fun _ : D => (1 : ℂ)) ≠ 0 := by
    intro h
    have := congrFun h (Classical.arbitrary D)
    simp at this
  have hP' := T.projection_eq_of_anchor hv hfin hone (fun a => passOnRangeExt_ones hc a)
  have hZ := T.range_eq_kronecker hv hfin
  rw [hP', passOnRange_transportedRange_eq hc hQh hQQ hP hPQ] at hZ
  have hZc : c * ((1 : Matrix D D ℂ) ⊗ₖ Pr) * cᴴ = Pr ⊗ₖ (1 : Matrix D D ℂ) := hZ
  calc c * ((1 : Matrix D D ℂ) ⊗ₖ Pr)
      = c * ((1 : Matrix D D ℂ) ⊗ₖ Pr) * ((1 : Matrix D D ℂ) ⊗ₖ Q) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPQ]
    _ = c * ((1 : Matrix D D ℂ) ⊗ₖ Pr) * (cᴴ * c) := by rw [hc.1]
    _ = (Pr ⊗ₖ (1 : Matrix D D ℂ)) * c := by rw [← Matrix.mul_assoc, hZc]

end RangeOnRange

end SymPlGH.Paper.Section15Steps
