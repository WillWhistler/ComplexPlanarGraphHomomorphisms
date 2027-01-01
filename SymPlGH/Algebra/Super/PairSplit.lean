module

public import SymPlGH.Algebra.Super.PairMinimal

/-!
# A pure state whose two-factor marginal is not scalar: the pair projection

Lemma 15.21.

For a graded factorization of `End(ℂ^n)` and a vector `ψ`, the density `ρ = ψ ψ^*` and its marginals
`ρ_T = expect T ρ`. For two factors `s ≠ s'` with scalar one-factor marginals, whose two-factor
marginal is not scalar, the dichotomy of the flattening `Λ(x) = ρ_{s'}`-contraction (either
`Λ(x) = ntr(x) Λ(1)` or `Λ^*Λ = c` on the factor; in the actual setting it is Lemma 13.1 and the
minimality of the factors for projections) gives equal dimensions `k_s = k_{s'}` and
`‖ρ_T‖² = k N² / n`; with Lemma 13.1 for `ρ_T` its normalisation `P` is an even projection of trace `n/k`,
minimal in the pair algebra, and `P ψ = ψ` (`pairProp_of_nonscalar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-- The density `ψ ψ^*` of a vector. -/
def dens (ψ : n → ℂ) : Matrix n n ℂ := vecMulVec ψ (star ψ)

/-- A scalar matrix. -/
def IsScalar (x : Matrix n n ℂ) : Prop := ∃ c : ℂ, x = c • 1

/-- The trace of the density matrix of `ψ` times `X` is the expectation `ψ* X ψ`. -/
theorem trace_dens_mul (ψ : n → ℂ) (X : Matrix n n ℂ) :
    (dens ψ * X).trace = star ψ ⬝ᵥ (X *ᵥ ψ) := by
  rw [dens, vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]

/-- The density matrix of a vector is Hermitian. -/
theorem dens_herm (ψ : n → ℂ) : (dens ψ)ᴴ = dens ψ := by
  ext a b
  simp [dens, vecMulVec_apply, mul_comm]

/-- The trace of the density of `ψ` is the squared norm `star ψ ⬝ᵥ ψ`. -/
theorem trace_dens (ψ : n → ℂ) : (dens ψ).trace = star ψ ⬝ᵥ ψ := by
  simpa using trace_dens_mul ψ 1

/-- The Hermitian square norm `ψ* ψ` of a nonzero complex vector is nonzero. -/
theorem star_dot_self_ne_zero {ψ : n → ℂ} (hψ : ψ ≠ 0) : star ψ ⬝ᵥ ψ ≠ 0 :=
  fun h => hψ (dotProduct_star_self_eq_zero.1 h)

/-- The squared norm `star ψ ⬝ᵥ ψ` is self-conjugate. -/
theorem star_star_dot_self (ψ : n → ℂ) : star (star ψ ⬝ᵥ ψ) = star ψ ⬝ᵥ ψ := by
  simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply, mul_comm]

namespace Factorization

variable (F : Factorization par) [Nonempty n] (ψ : n → ℂ)

/-- The marginal of the density on a set of factors. -/
def marg (T : Finset (Fin F.m)) : Matrix n n ℂ := F.expect T (dens ψ)

/-- **The pair property**: an even projection of the pair algebra, minimal there, fixing `ψ`. -/
def PairProp (s s' : Fin F.m) : Prop :=
  ∃ P : Matrix n n ℂ, P ∈ F.alg {s, s'} ∧ P * P = P ∧ Pᴴ = P ∧ P ≠ 0 ∧
    P * gradingOp par = gradingOp par * P ∧ (∀ x ∈ F.alg {s, s'}, ∃ c : ℂ, P * x * P = c • P) ∧
    P *ᵥ ψ = ψ

/-- The pair property is symmetric in the two factors. -/
theorem pairProp_symm {s s' : Fin F.m} (h : F.PairProp ψ s s') : F.PairProp ψ s' s := by
  rwa [PairProp, Finset.pair_comm]

/-! ### Traces against the expectation -/

/-- For `X` in the algebra of a set of factors, the trace of `E(Z) X` equals the trace of `Z X`. -/
theorem trace_expect_mul_mem (T : Finset (Fin F.m)) (Z : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : X ∈ F.alg T) : (F.expect T Z * X).trace = (Z * X).trace := by
  rw [← F.expect_mul_right T hX, F.trace_expect]

/-- The trace pairing with the expectation onto a factor-set algebra is unchanged for elements of
    that algebra. -/
theorem trace_mul_expect_mem (T : Finset (Fin F.m)) (Z : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : X ∈ F.alg T) : (X * F.expect T Z).trace = (X * Z).trace := by
  rw [← F.expect_mul_left T hX, F.trace_expect]

/-- Two elements of the algebra of a set of factors are equal if their trace pairings with every
    element of that algebra agree. -/
theorem eq_of_trace_mul (T : Finset (Fin F.m)) {X Y : Matrix n n ℂ} (hX : X ∈ F.alg T)
    (hY : Y ∈ F.alg T) (h : ∀ a ∈ F.alg T, (X * a).trace = (Y * a).trace) : X = Y := by
  have hd : X - Y ∈ F.alg T := (F.alg T).sub_mem hX hY
  have hs : (X - Y)ᴴ ∈ F.alg T := (F.algSub T).star_mem _ hd
  have := h _ hs
  rw [← sub_eq_zero, ← trace_sub, ← Matrix.sub_mul, trace_mul_conjTranspose_self_eq_zero_iff] at this
  exact sub_eq_zero.1 this

/-- The marginal of a state on a factor set is Hermitian. -/
theorem marg_herm (T : Finset (Fin F.m)) : (F.marg ψ T)ᴴ = F.marg ψ T := by
  rw [marg, F.expect_conjTranspose, dens_herm]

/-- The trace of a marginal is the squared norm of the state. -/
theorem trace_marg (T : Finset (Fin F.m)) : (F.marg ψ T).trace = star ψ ⬝ᵥ ψ := by
  rw [marg, F.trace_expect, trace_dens]

/-- A scalar marginal is the squared norm of the state divided by the dimension, times the
    identity. -/
theorem marg_eq_of_scalar {T : Finset (Fin F.m)} (h : IsScalar (F.marg ψ T)) :
    F.marg ψ T = ((star ψ ⬝ᵥ ψ) / Fintype.card n) • 1 := by
  obtain ⟨c, hc⟩ := h
  have ht := F.trace_marg ψ T
  rw [hc, trace_smul, trace_one, smul_eq_mul] at ht
  rw [hc, ← ht, mul_div_assoc, div_self (HomBasis.card_ne_zero' (Classical.arbitrary n)), mul_one]

/-! ### Parseval identities -/

/-- The trace of `Xᴴ * X` for `X` in the joint algebra of two distinct factors, is the dimension
    times the sum of the squared moduli of its trace coordinates against the product basis. -/
theorem trace_star_self_pair {s s' : Fin F.m} (hss : s ≠ s') {X : Matrix n n ℂ}
    (hX : X ∈ F.alg {s, s'}) :
    (Xᴴ * X).trace = (Fintype.card n : ℂ) *
      ∑ γ, star ((F.pairBasis s s' γ)ᴴ * X).trace * ((F.pairBasis s s' γ)ᴴ * X).trace := by
  nth_rewrite 1 [F.pairBasis_expand hss hX]
  rw [conjTranspose_sum, Finset.sum_mul, trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, star_mul', star_natCast]
  ring

/-- The trace of `Yᴴ * Y` for `Y` in a factor is the sum of the squared moduli of its trace
    coordinates against the factor basis. -/
theorem trace_star_self_factor (i : Fin F.m) {Y : Matrix n n ℂ} (hY : Y ∈ (F.factor i).carrier) :
    (Yᴴ * Y).trace = ∑ β, star ((F.basis i).v β * Y).trace * ((F.basis i).v β * Y).trace := by
  nth_rewrite 1 [(F.basis i).expand_star hY]
  rw [conjTranspose_sum, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul, trace_smul, smul_eq_mul]

/-! ### The flattening of a pair -/

/-- The flattening `x ↦ ρ_{B}`-contraction `expect B (ρ x)`. -/
def flat (B : Finset (Fin F.m)) (x : Matrix n n ℂ) : Matrix n n ℂ := F.expect B (dens ψ * x)

/-- The flattening of a state on a set of factors lies in the algebra of that set. -/
theorem flat_mem (B : Finset (Fin F.m)) (x : Matrix n n ℂ) : F.flat ψ B x ∈ F.alg B :=
  F.expect_mem B _

/-- The squared trace norm of the flattening of an element `x` of a factor equals the trace pairing
    of `x` with the expectation of `dens ψ` times the flattening. -/
theorem normsq_flat {s s' : Fin F.m} {x : Matrix n n ℂ}
    (hx : x ∈ (F.factor s).carrier) :
    ((F.flat ψ {s'} x)ᴴ * F.flat ψ {s'} x).trace =
      (xᴴ * F.expect {s} (dens ψ * F.flat ψ {s'} x)).trace := by
  have hxs : xᴴ ∈ F.alg {s} := by rw [alg_singleton]; exact (F.factor s).star_mem _ hx
  rw [trace_mul_expect_mem F {s} _ hxs, flat, F.trace_expect_mul, ← flat,
    F.expect_fix {s'} (F.flat_mem ψ {s'} x), conjTranspose_mul, dens_herm, Matrix.mul_assoc]

/-- The square norm of the marginal of a pair from the isometric flattening. -/
theorem normsq_marg_pair {s s' : Fin F.m} (hss : s ≠ s') {c : ℂ}
    (hc : ∀ x ∈ (F.factor s).carrier, F.expect {s} (dens ψ * F.flat ψ {s'} x) = c • x) :
    ((F.marg ψ {s, s'})ᴴ * F.marg ψ {s, s'}).trace =
      (Fintype.card n : ℂ) * (c * (F.basis s).k) := by
  have hm : F.marg ψ {s, s'} ∈ F.alg {s, s'} := F.expect_mem _ _
  rw [F.trace_star_self_pair hss hm]
  congr 1
  have coef : ∀ γ : Fin (F.basis s).k × Fin (F.basis s').k,
      ((F.pairBasis s s' γ)ᴴ * F.marg ψ {s, s'}).trace =
        ((F.basis s').v γ.2 * F.flat ψ {s'} ((F.basis s).v γ.1)).trace := by
    intro γ
    have hb : (F.pairBasis s s' γ)ᴴ ∈ F.alg {s, s'} :=
      (F.algSub {s, s'}).star_mem _ (F.pairBasis_mem γ)
    have hw : (F.basis s').v γ.2 ∈ F.alg {s'} := by rw [alg_singleton]; exact (F.basis s').mem _
    rw [trace_mul_comm, marg, F.trace_expect_mul_mem _ _ hb, flat, F.trace_mul_expect_mem _ _ hw]
    simp only [pairBasis, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc, trace_mul_comm]
  simp only [coef]
  rw [Fintype.sum_prod_type]
  have inner : ∀ α, ∑ β, star ((F.basis s').v β * F.flat ψ {s'} ((F.basis s).v α)).trace *
      ((F.basis s').v β * F.flat ψ {s'} ((F.basis s).v α)).trace = c := by
    intro α
    have hm : F.flat ψ {s'} ((F.basis s).v α) ∈ (F.factor s').carrier := by
      rw [← alg_singleton]; exact F.flat_mem ψ _ _
    rw [← F.trace_star_self_factor s' hm, F.normsq_flat ψ (s' := s') ((F.basis s).mem α),
      hc _ ((F.basis s).mem α), Matrix.mul_smul, trace_smul, (F.basis s).orth]
    simp
  simp only [inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### The pair projection -/

section Pair

variable {ψ}
variable (hψ : ψ ≠ 0) (hhom : IsHom par 0 (dens ψ))
  (r1 : ∀ T, ∃ l : ℂ, F.marg ψ T * F.marg ψ T = l • F.marg ψ T)

/-- A unit-type flattening makes the pair marginal scalar. -/
theorem scalar_of_unitType {s s' : Fin F.m} (hss : s ≠ s') (h1 : IsScalar (F.marg ψ {s'}))
    (hu : ∀ x ∈ (F.factor s).carrier, F.flat ψ {s'} x = ntr x • F.marg ψ {s'}) :
    IsScalar (F.marg ψ {s, s'}) := by
  set N := star ψ ⬝ᵥ ψ
  have hn := HomBasis.card_ne_zero' (Classical.arbitrary n)
  refine ⟨N / Fintype.card n, F.eq_of_trace_mul {s, s'} (F.expect_mem _ _)
    ((F.alg _).smul_mem (F.alg _).one_mem _) fun a ha => ?_⟩
  have hU : ({s} ∪ {s'} : Finset (Fin F.m)) = {s, s'} := rfl
  have hd : Disjoint ({s} : Finset (Fin F.m)) {s'} := Finset.disjoint_singleton.2 hss
  rw [← hU] at ha
  have hsp := F.mem_span_mul hd ha
  clear ha
  induction hsp using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha', b, hb, rfl⟩ := hz
    have ha'' : a ∈ (F.factor s).carrier := by rw [← alg_singleton]; exact ha'
    have hab : a * b ∈ F.alg {s, s'} := by
      rw [← hU]
      exact (F.alg _).mul_mem
        ((F.alg_mono (Finset.subset_union_left)) ha') ((F.alg_mono Finset.subset_union_right) hb)
    rw [marg, F.trace_expect_mul_mem _ _ hab, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
      Matrix.mul_assoc, ← F.trace_mul_expect_mem {s'} _ hb, ← flat, hu a ha'', F.marg_eq_of_scalar ψ h1,
      smul_smul, Matrix.mul_smul, Matrix.mul_one, trace_smul, Matrix.smul_mul, Matrix.one_mul,
      trace_smul, smul_eq_mul, smul_eq_mul]
    have e := F.ntr_mul_of_disjoint hd ha' hb
    simp only [ntr] at e
    rw [div_eq_iff hn] at e
    rw [e, ntr]
    field_simp
    rw [show star ψ ⬝ᵥ ψ = N from rfl]
    ring
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, hx, hy]
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, hx]

/-- The isometric constant of a flattening is `(N/n)²`. -/
theorem isoConst_eq {s s' : Fin F.m} (h1s : IsScalar (F.marg ψ {s}))
    (h1s' : IsScalar (F.marg ψ {s'})) {c : ℂ}
    (hc : ∀ x ∈ (F.factor s).carrier, F.expect {s} (dens ψ * F.flat ψ {s'} x) = c • x) :
    c = ((star ψ ⬝ᵥ ψ) / Fintype.card n) ^ 2 := by
  have h := hc 1 (F.factor s).carrier.one_mem
  have hf : F.flat ψ {s'} 1 = F.marg ψ {s'} := by rw [flat, Matrix.mul_one]; rfl
  rw [hf, F.marg_eq_of_scalar ψ h1s', Matrix.mul_smul, Matrix.mul_one, map_smul,
    show F.expect {s} (dens ψ) = F.marg ψ {s} from rfl, F.marg_eq_of_scalar ψ h1s, smul_smul] at h
  have a0 := Classical.arbitrary n
  have := congrFun (congrFun h a0) a0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
  rw [← this, sq]

include hψ hhom r1 in
/-- **The pair projection** (Lemma 15.21, the case `|T| = 2`). -/
theorem pairProp_of_nonscalar {s s' : Fin F.m} (hss : s ≠ s') (h1 : ∀ i, IsScalar (F.marg ψ {i}))
    (ds : (∀ x ∈ (F.factor s).carrier, F.flat ψ {s'} x = ntr x • F.marg ψ {s'}) ∨
      ∃ c : ℂ, ∀ x ∈ (F.factor s).carrier, F.expect {s} (dens ψ * F.flat ψ {s'} x) = c • x)
    (ds' : (∀ x ∈ (F.factor s').carrier, F.flat ψ {s} x = ntr x • F.marg ψ {s}) ∨
      ∃ c : ℂ, ∀ x ∈ (F.factor s').carrier, F.expect {s'} (dens ψ * F.flat ψ {s} x) = c • x)
    (hns : ¬ IsScalar (F.marg ψ {s, s'})) : F.PairProp ψ s s' := by
  have hn := HomBasis.card_ne_zero' (Classical.arbitrary n)
  set N := star ψ ⬝ᵥ ψ with hN
  have hN0 : N ≠ 0 := star_dot_self_ne_zero hψ
  have hNs : star N = N := star_star_dot_self ψ
  obtain ⟨c, hc⟩ := ds.resolve_left fun hu => hns (F.scalar_of_unitType hss (h1 s') hu)
  obtain ⟨c', hc'⟩ := ds'.resolve_left fun hu => hns (by
    rw [Finset.pair_comm]; exact F.scalar_of_unitType (Ne.symm hss) (h1 s) hu)
  have ec := F.isoConst_eq (h1 s) (h1 s') hc
  have ec' := F.isoConst_eq (h1 s') (h1 s) hc'
  set κ := (N / Fintype.card n) ^ 2
  have hκ : κ ≠ 0 := pow_ne_zero _ (div_ne_zero hN0 hn)
  set M := F.marg ψ {s, s'}
  have hM : M ∈ F.alg {s, s'} := F.expect_mem _ _
  have nrm := F.normsq_marg_pair ψ hss hc
  have nrm' := F.normsq_marg_pair ψ (Ne.symm hss) hc'
  rw [Finset.pair_comm] at nrm'
  rw [nrm, ec, ec'] at nrm'
  have hk : ((F.basis s).k : ℂ) = (F.basis s').k := by
    have := mul_left_cancel₀ hn nrm'
    exact mul_left_cancel₀ hκ this
  set k : ℂ := ((F.basis s).k : ℂ)
  have hk0 : k ≠ 0 := HomBasis.k_ne_zero _ (Classical.arbitrary n)
  obtain ⟨l, hl⟩ := r1 {s, s'}
  have hMh : Mᴴ = M := F.marg_herm ψ _
  have trM : M.trace = N := F.trace_marg ψ _
  have nrm2 : (Mᴴ * M).trace = (Fintype.card n : ℂ) * (κ * k) := by rw [nrm, ec]
  have hlN : l * N = (Fintype.card n : ℂ) * (κ * k) := by
    rw [← nrm2, hMh, hl, trace_smul, trM, smul_eq_mul]
  have hl_eq : l = k * N / Fintype.card n := by
    have : l * N = k * N / Fintype.card n * N := by
      rw [hlN]; simp only [κ]; field_simp
    exact mul_right_cancel₀ hN0 this
  have hl0 : l ≠ 0 := by rw [hl_eq]; exact div_ne_zero (mul_ne_zero hk0 hN0) hn
  have hls : star l = l := by
    rw [hl_eq, star_div₀, star_mul', hNs, star_natCast]
    simp [k]
  set P := l⁻¹ • M
  have hPmem : P ∈ F.alg {s, s'} := (F.alg _).smul_mem hM _
  have hMP : M * P = M := by
    rw [Matrix.mul_smul, hl, smul_smul, inv_mul_cancel₀ hl0, one_smul]
  have hPP : P * P = P := by
    rw [Matrix.smul_mul, hMP]
  have hPh : Pᴴ = P := by
    simp only [P, conjTranspose_smul, hMh, star_inv₀, hls]
  have trProgram : P.trace = Fintype.card n / k := by
    rw [show P.trace = l⁻¹ * N by simp [P, trace_smul, trM], hl_eq]
    field_simp
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, trace_zero] at trProgram
    exact div_ne_zero hn hk0 trProgram.symm
  have hev : IsHom par 0 P := (F.expect_isHom _ hhom).smul _
  have hcomm : P * gradingOp par = gradingOp par * P := by
    have hc := hev.conj
    rw [sgn_zero, one_smul] at hc
    calc P * gradingOp par = (gradingOp par * P * gradingOp par) * gradingOp par := by rw [hc]
      _ = gradingOp par * P := by rw [Matrix.mul_assoc, gradingOp_mul_self, Matrix.mul_one]
  have hmin : ∀ x ∈ F.alg {s, s'}, ∃ c : ℂ, P * x * P = c • P := by
    intro x hx
    refine F.minimal_of_trace hss hPmem hev hPP ?_ hx
    rw [← hk, trProgram]
    field_simp
    rfl
  have hfix : P *ᵥ ψ = ψ := by
    have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hPh, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
    have hu : star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ) = 0 := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hQ, ← trace_dens_mul, Matrix.mul_sub,
        Matrix.mul_one, trace_sub, ← F.trace_expect_mul_mem {s, s'} (dens ψ) hPmem]
      change (dens ψ).trace - (M * P).trace = 0
      rw [hMP, trM, trace_dens, sub_self]
    have := dotProduct_star_self_eq_zero.1 hu
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact this.symm
  exact ⟨P, hPmem, hPP, hPh, hP0, hcomm, hmin, hfix⟩

end Pair

end Factorization

end SymPlGH.Algebra.Super
