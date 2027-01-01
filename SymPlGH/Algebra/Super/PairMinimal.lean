module

public import SymPlGH.Algebra.Super.FactorAlgebra
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The algebra of two factors: product basis and minimal projections

Lemma 15.21 (the separability
tensor acts by the scalar trace projection).

For two distinct factors `s`, `s'` of a graded factorization of `End(ℂ^n)` with homogeneous
trace-orthonormal bases `v_α`, `w_β` (of sizes `k_s`, `k_{s'}`), the products `w_βᴴ v_αᴴ` are an
orthogonal basis of the algebra of the pair, each of squared norm `1/n` (`pairBasis_orth`,
`pairBasis_expand`), and `∑ b_γᴴ P b_γ = (k_s k_{s'} / n²) ntr(P) 1` for every even `P` of the pair
algebra (`sum_pairBasis_sandwich`). Hence the compression `x ↦ P x P` of the pair algebra by an even
projection `P` has trace `n² ⁻¹ k_s k_{s'} (Tr P)²` (`trace_compress`); when this is `1` the
projection is minimal in the pair algebra: `P x P ∈ ℂ P` (`minimal_of_trace`). No classification
of the factors is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

namespace HomBasis

variable {A : GradedStarSub par} (b : HomBasis A)

/-- Expansion in a trace-orthonormal basis. -/
theorem expand {x : Matrix n n ℂ} (hx : x ∈ A.carrier) : x = ∑ i, ((b.v i)ᴴ * x).trace • b.v i := by
  have hs : x ∈ Submodule.span ℂ (Set.range b.v) := by rw [b.span]; exact hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hs
  refine Finset.sum_congr rfl fun i _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [Matrix.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, b.orth, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Expansion in the adjoint basis. -/
theorem expand_star {x : Matrix n n ℂ} (hx : x ∈ A.carrier) :
    x = ∑ i, (b.v i * x).trace • (b.v i)ᴴ := by
  have h := congrArg conjTranspose (b.expand (A.star_mem x hx))
  rw [conjTranspose_conjTranspose, conjTranspose_sum] at h
  conv_lhs => rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose]
  exact congrArg (· • _) (trace_mul_comm _ _)

/-- The averaged sandwich over the frame basis is a scalar multiple of the commutant expectation. -/
theorem avgL_eq_cexp (a0 : n) : avgL par b.v b.pv = ((b.k : ℂ) / Fintype.card n) • b.cexp := by
  ext1 x
  change _ = ((b.k : ℂ) / Fintype.card n) • (((Fintype.card n : ℂ) / b.k) • avgL par b.v b.pv x)
  have hk := HomBasis.k_ne_zero b a0
  have hn := HomBasis.card_ne_zero' a0
  have e : ((b.k : ℂ) / Fintype.card n) * ((Fintype.card n : ℂ) / b.k) = 1 := by field_simp
  rw [smul_smul, e, one_smul]

/-- For an even matrix `x`, the sum of the sandwiches `v i * x * (v i)ᴴ` is a scalar multiple of
    its commutant expectation. -/
theorem sum_sandwich (a0 : n) {x : Matrix n n ℂ} (hx : IsHom par 0 x) :
    ∑ i, b.v i * x * (b.v i)ᴴ = ((b.k : ℂ) / Fintype.card n) • b.cexp x := by
  rw [← LinearMap.smul_apply, ← b.avgL_eq_cexp a0, avgL_hom b.v b.pv b.hom hx]
  simp [sgn_zero]

end HomBasis

namespace Factorization

variable (F : Factorization par) [Nonempty n]

/-- The algebra of a single factor is that factor. -/
theorem alg_singleton (i : Fin F.m) : F.alg {i} = (F.factor i).carrier := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    simpa using hx
  · exact F.factor_le_alg (Finset.mem_singleton_self i)

/-- The expectation onto factor `i` of an element of that factor is its normalised trace times the
    identity. -/
theorem E_of_mem {i : Fin F.m} {x : Matrix n n ℂ} (hx : x ∈ (F.factor i).carrier) :
    F.E i x = ntr x • 1 := by
  rw [E, HomBasis.cexp_of_mem (F.simple i) (Classical.arbitrary n) hx, ntr]

variable {s s' : Fin F.m}

/-- The union `{s'} ∪ {s}` is the pair `{s, s'}`. -/
theorem pair_union : ({s'} ∪ {s} : Finset (Fin F.m)) = {s, s'} := by
  ext i; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto

/-- For `s ≠ s'` the singletons `{s'}` and `{s}` are disjoint. -/
theorem pair_disjoint (hss : s ≠ s') : Disjoint ({s'} : Finset (Fin F.m)) {s} :=
  Finset.disjoint_singleton.2 (Ne.symm hss)

/-- The product basis of the algebra of a pair. -/
def pairBasis (s s' : Fin F.m) (γ : Fin (F.basis s).k × Fin (F.basis s').k) : Matrix n n ℂ :=
  ((F.basis s').v γ.2)ᴴ * ((F.basis s).v γ.1)ᴴ

/-- Each element of the pair basis lies in the algebra of the two factors. -/
theorem pairBasis_mem (γ : Fin (F.basis s).k × Fin (F.basis s').k) :
    F.pairBasis s s' γ ∈ F.alg {s, s'} :=
  (F.alg {s, s'}).mul_mem
    (F.factor_le_alg (by simp) ((F.factor s').star_mem _ ((F.basis s').mem _)))
    (F.factor_le_alg (by simp) ((F.factor s).star_mem _ ((F.basis s).mem _)))

/-- For distinct factors the products of their basis elements are orthogonal for the trace pairing,
    each of squared trace norm `1 / Fintype.card n`. -/
theorem pairBasis_orth (hss : s ≠ s') (γ δ : Fin (F.basis s).k × Fin (F.basis s').k) :
    ((F.pairBasis s s' γ)ᴴ * F.pairBasis s s' δ).trace =
      (if γ = δ then 1 else 0) / Fintype.card n := by
  simp only [pairBasis, conjTranspose_mul, conjTranspose_conjTranspose]
  have e : ((F.basis s).v γ.1 * (F.basis s').v γ.2 * (((F.basis s').v δ.2)ᴴ * ((F.basis s).v δ.1)ᴴ)).trace
      = ((((F.basis s).v δ.1)ᴴ * (F.basis s).v γ.1) *
          ((F.basis s').v γ.2 * ((F.basis s').v δ.2)ᴴ)).trace := by
    have := trace_mul_comm ((F.basis s).v γ.1 * (F.basis s').v γ.2 * ((F.basis s').v δ.2)ᴴ)
      ((F.basis s).v δ.1)ᴴ
    simp only [Matrix.mul_assoc] at this ⊢
    exact this
  rw [e]
  have hd : Disjoint ({s} : Finset (Fin F.m)) {s'} := Finset.disjoint_singleton.2 hss
  have ha : ((F.basis s).v δ.1)ᴴ * (F.basis s).v γ.1 ∈ F.alg {s} := by
    rw [alg_singleton]
    exact (F.factor s).carrier.mul_mem ((F.factor s).star_mem _ ((F.basis s).mem _))
      ((F.basis s).mem _)
  have hb : (F.basis s').v γ.2 * ((F.basis s').v δ.2)ᴴ ∈ F.alg {s'} := by
    rw [alg_singleton]
    exact (F.factor s').carrier.mul_mem ((F.basis s').mem _)
      ((F.factor s').star_mem _ ((F.basis s').mem _))
  have hn := HomBasis.card_ne_zero' (Classical.arbitrary n)
  have h := F.ntr_mul_of_disjoint hd ha hb
  simp only [ntr] at h
  rw [div_eq_iff hn] at h
  rw [h, (F.basis s).orth, trace_mul_comm, (F.basis s').orth]
  by_cases h1 : δ.1 = γ.1 <;> by_cases h2 : δ.2 = γ.2
  · have : γ = δ := Prod.ext h1.symm h2.symm
    simp only [h1, h2, this, ite_true]
    field_simp
  · have : γ ≠ δ := fun e => h2 (by rw [e])
    simp [h2, this]
  · have : γ ≠ δ := fun e => h1 (by rw [e])
    simp [h1, this]
  · have : γ ≠ δ := fun e => h1 (by rw [e])
    simp [h1, this]

/-- The pair algebra is spanned by the product basis. -/
theorem mem_span_pairBasis (hss : s ≠ s') {x : Matrix n n ℂ} (hx : x ∈ F.alg {s, s'}) :
    x ∈ Submodule.span ℂ (Set.range (F.pairBasis s s')) := by
  rw [← F.pair_union] at hx
  have h := F.mem_span_mul (F.pair_disjoint hss) hx
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [alg_singleton] at ha hb
  rw [(F.basis s').expand_star ha, (F.basis s).expand_star hb, Finset.sum_mul]
  refine Submodule.sum_mem _ fun β _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun α _ => ?_)
  rw [Matrix.mul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α, β), rfl⟩)

/-- **Expansion in the product basis of a pair.** -/
theorem pairBasis_expand (hss : s ≠ s') {x : Matrix n n ℂ} (hx : x ∈ F.alg {s, s'}) :
    x = ∑ γ, ((Fintype.card n : ℂ) * ((F.pairBasis s s' γ)ᴴ * x).trace) • F.pairBasis s s' γ := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (F.mem_span_pairBasis hss hx)
  refine Finset.sum_congr rfl fun γ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [Matrix.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, F.pairBasis_orth hss, smul_eq_mul]
  have hn := HomBasis.card_ne_zero' (Classical.arbitrary n)
  simp only [mul_div_assoc', mul_ite, mul_one, mul_zero, ← Finset.sum_div, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  field_simp

/-- For distinct factors `s, s'`, applying both expectations to an element of their joint algebra
    gives its normalised trace times the identity. -/
theorem E_E_pair (hss : s ≠ s') {x : Matrix n n ℂ} (hx : x ∈ F.alg {s, s'}) :
    F.E s (F.E s' x) = ntr x • 1 := by
  rw [F.pairBasis_expand hss hx]
  simp only [map_sum, map_smul]
  have hn := HomBasis.card_ne_zero' (Classical.arbitrary n)
  have term : ∀ γ, F.E s (F.E s' (F.pairBasis s s' γ)) = ntr (F.pairBasis s s' γ) • 1 := by
    intro γ
    have ha : ((F.basis s').v γ.2)ᴴ ∈ (F.factor s').carrier :=
      (F.factor s').star_mem _ ((F.basis s').mem _)
    have hb : ((F.basis s).v γ.1)ᴴ ∈ (F.factor s).carrier :=
      (F.factor s).star_mem _ ((F.basis s).mem _)
    have hb' : ((F.basis s).v γ.1)ᴴ ∈ gradedCommutant par (F.factor s').carrier :=
      F.mem_gC hss hb
    have ha' : ((F.basis s').v γ.2)ᴴ ∈ gradedCommutant par (F.factor s).carrier :=
      F.mem_gC (Ne.symm hss) ha
    have h1 : F.E s' (((F.basis s').v γ.2)ᴴ * ((F.basis s).v γ.1)ᴴ) =
        F.E s' ((F.basis s').v γ.2)ᴴ * ((F.basis s).v γ.1)ᴴ :=
      (F.basis s').cexp_mul_right _ hb'
    rw [pairBasis, h1, F.E_of_mem ha, Matrix.smul_mul, Matrix.one_mul, map_smul, F.E_of_mem hb,
      smul_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    have hd : Disjoint ({s'} : Finset (Fin F.m)) {s} := F.pair_disjoint hss
    rw [F.ntr_mul_of_disjoint hd (by rw [alg_singleton]; exact ha) (by rw [alg_singleton]; exact hb)]
  simp only [term, smul_smul, ← Finset.sum_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [ntr]
  rw [trace_sum]
  simp only [trace_smul, smul_eq_mul, ntr]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

/-- **The sandwich identity of a pair.** -/
theorem sum_pairBasis_sandwich (hss : s ≠ s') {P : Matrix n n ℂ} (hP : P ∈ F.alg {s, s'})
    (he : IsHom par 0 P) :
    ∑ γ, (F.pairBasis s s' γ)ᴴ * P * F.pairBasis s s' γ =
      (((F.basis s).k : ℂ) * (F.basis s').k / (Fintype.card n : ℂ) ^ 2 * ntr P) • 1 := by
  have a0 := Classical.arbitrary n
  simp only [pairBasis, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [Fintype.sum_prod_type]
  have inner : ∀ α, ∑ β, (F.basis s).v α * (F.basis s').v β * P *
      (((F.basis s').v β)ᴴ * ((F.basis s).v α)ᴴ) =
      (F.basis s).v α * ((((F.basis s').k : ℂ) / Fintype.card n) • (F.basis s').cexp P) *
        ((F.basis s).v α)ᴴ := by
    intro α
    rw [← (F.basis s').sum_sandwich a0 he, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Matrix.mul_assoc]
  simp only [inner]
  have he' : IsHom par 0 ((((F.basis s').k : ℂ) / Fintype.card n) • (F.basis s').cexp P) :=
    ((F.basis s').cexp_isHom he).smul _
  have hEE : (F.basis s).cexp ((F.basis s').cexp P) = ntr P • 1 := F.E_E_pair hss hP
  rw [(F.basis s).sum_sandwich a0 he', map_smul, hEE, smul_smul, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  ring

/-- The compression of the pair algebra by `P`. -/
def compress (P : Matrix n n ℂ) (hP : P ∈ F.alg {s, s'}) :
    Subalgebra.toSubmodule (F.alg {s, s'}) →ₗ[ℂ] Subalgebra.toSubmodule (F.alg {s, s'}) where
  toFun x := ⟨P * x * P, (F.alg {s, s'}).mul_mem ((F.alg {s, s'}).mul_mem hP x.2) hP⟩
  map_add' x y := by ext1; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by ext1; simp

/-- The product basis of the pair algebra, as a basis. -/
def pairBasisB (hss : s ≠ s') :
    Module.Basis (Fin (F.basis s).k × Fin (F.basis s').k) ℂ (Subalgebra.toSubmodule (F.alg {s, s'})) :=
  Module.Basis.mk (v := fun γ => ⟨F.pairBasis s s' γ, F.pairBasis_mem γ⟩)
    (by
      rw [linearIndependent_iff']
      intro t c hc γ hγ
      have h := congrArg (fun x : Subalgebra.toSubmodule (F.alg {s, s'}) =>
        ((F.pairBasis s s' γ)ᴴ * (x : Matrix n n ℂ)).trace) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.mul_sum, Matrix.mul_smul, trace_sum,
        trace_smul, F.pairBasis_orth hss, smul_eq_mul, ZeroMemClass.coe_zero, Matrix.mul_zero,
        trace_zero] at h
      simp only [mul_div_assoc', mul_ite, mul_one, mul_zero, ← Finset.sum_div,
        Finset.sum_ite_eq, hγ, ite_true] at h
      rwa [div_eq_zero_iff, or_iff_left (HomBasis.card_ne_zero' (Classical.arbitrary n))] at h)
    (by
      rintro ⟨x, hx⟩ -
      have h := F.mem_span_pairBasis hss hx
      rw [Submodule.mem_span_range_iff_exists_fun] at h ⊢
      obtain ⟨c, hc⟩ := h
      exact ⟨c, Subtype.ext (by simpa using hc)⟩)

/-- The coordinate at `γ` of an element `x` of the joint algebra of two distinct factors, in the
    product basis, is `Fintype.card n` times the trace of `(pairBasis s s' γ)ᴴ * x`. -/
theorem pairBasisB_repr (hss : s ≠ s') (x : Subalgebra.toSubmodule (F.alg {s, s'}))
    (γ : Fin (F.basis s).k × Fin (F.basis s').k) :
    (F.pairBasisB hss).repr x γ =
      (Fintype.card n : ℂ) * ((F.pairBasis s s' γ)ᴴ * (x : Matrix n n ℂ)).trace := by
  have h := congrArg (fun y : Subalgebra.toSubmodule (F.alg {s, s'}) =>
    ((F.pairBasis s s' γ)ᴴ * (y : Matrix n n ℂ)).trace) ((F.pairBasisB hss).sum_repr x)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.mul_sum, Matrix.mul_smul, trace_sum,
    trace_smul, smul_eq_mul] at h
  have hb : ∀ δ, (((F.pairBasisB hss) δ : Subalgebra.toSubmodule (F.alg {s, s'})) : Matrix n n ℂ) =
      F.pairBasis s s' δ := fun δ => by simp [pairBasisB]
  simp only [hb, F.pairBasis_orth hss, mul_div_assoc', mul_ite, mul_one, mul_zero,
    ← Finset.sum_div, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [← h]
  field_simp [HomBasis.card_ne_zero' (Classical.arbitrary n)]

/-- **The trace of the compression.** -/
theorem trace_compress (hss : s ≠ s') {P : Matrix n n ℂ} (hP : P ∈ F.alg {s, s'})
    (he : IsHom par 0 P) :
    LinearMap.trace ℂ _ (F.compress P hP) =
      ((F.basis s).k : ℂ) * (F.basis s').k / (Fintype.card n : ℂ) ^ 2 * P.trace * P.trace /
        Fintype.card n * Fintype.card n := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (F.pairBasisB hss), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, F.pairBasisB_repr hss]
  have hb : ∀ δ, (((F.pairBasisB hss) δ : Subalgebra.toSubmodule (F.alg {s, s'})) : Matrix n n ℂ) =
      F.pairBasis s s' δ := fun δ => by simp [pairBasisB]
  simp only [compress, LinearMap.coe_mk, AddHom.coe_mk, hb]
  rw [← Finset.mul_sum]
  have e : ∀ γ, ((F.pairBasis s s' γ)ᴴ * (P * F.pairBasis s s' γ * P)).trace =
      ((F.pairBasis s s' γ)ᴴ * P * F.pairBasis s s' γ * P).trace := fun γ => by
    simp only [Matrix.mul_assoc]
  simp only [e]
  rw [← trace_sum, ← Finset.sum_mul, F.sum_pairBasis_sandwich hss hP he, Matrix.smul_mul,
    Matrix.one_mul, trace_smul, smul_eq_mul, ntr]
  ring

/-- **Minimality from the trace of the compression.** An even projection of the pair algebra with
`k_s k_{s'} (Tr P)² = n²` is minimal there. -/
theorem minimal_of_trace (hss : s ≠ s') {P : Matrix n n ℂ} (hP : P ∈ F.alg {s, s'})
    (he : IsHom par 0 P) (idem : P * P = P)
    (htr : ((F.basis s).k : ℂ) * (F.basis s').k * P.trace * P.trace = (Fintype.card n : ℂ) ^ 2)
    {x : Matrix n n ℂ} (hx : x ∈ F.alg {s, s'}) : ∃ c : ℂ, P * x * P = c • P := by
  have hn := HomBasis.card_ne_zero' (Classical.arbitrary n)
  set Φ := F.compress P hP
  have hidem : IsIdempotentElem Φ := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    show P * (P * (y : Matrix n n ℂ) * P) * P = P * y * P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, idem, Matrix.mul_assoc, Matrix.mul_assoc,
      idem, ← Matrix.mul_assoc]
  have hproj := LinearMap.IsIdempotentElem.isProj_range Φ hidem
  have : Module.Free ℂ (LinearMap.range Φ) :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace ℂ (LinearMap.range Φ))
  have : Module.Free ℂ (LinearMap.ker Φ) :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace ℂ (LinearMap.ker Φ))
  have htrace := hproj.trace
  rw [F.trace_compress hss hP he] at htrace
  have h1 : ((F.basis s).k : ℂ) * (F.basis s').k / (Fintype.card n : ℂ) ^ 2 * P.trace * P.trace /
      Fintype.card n * Fintype.card n = 1 := by
    field_simp
    linear_combination htr
  rw [h1] at htrace
  have hrank : Module.finrank ℂ (LinearMap.range Φ) = 1 := by exact_mod_cast htrace.symm
  have hPmem : (⟨P, hP⟩ : Subalgebra.toSubmodule (F.alg {s, s'})) ∈ LinearMap.range Φ :=
    ⟨⟨P, hP⟩, by ext1; change P * P * P = P; rw [idem, idem]⟩
  have hPne : (⟨P, hP⟩ : Subalgebra.toSubmodule (F.alg {s, s'})) ≠ 0 := by
    intro h0
    have : P = 0 := congrArg Subtype.val h0
    rw [this] at htr
    simp at htr
    exact hn (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 htr.symm)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨⟨P, hP⟩, hPmem⟩ : LinearMap.range Φ)
    (fun h => hPne (congrArg Subtype.val h))).1 hrank ⟨Φ ⟨x, hx⟩, LinearMap.mem_range_self _ _⟩
  refine ⟨c, ?_⟩
  exact (congrArg (fun y : LinearMap.range Φ => ((y : Subalgebra.toSubmodule (F.alg {s, s'})) :
    Matrix n n ℂ)) hc).symm

end Factorization

end SymPlGH.Algebra.Super
