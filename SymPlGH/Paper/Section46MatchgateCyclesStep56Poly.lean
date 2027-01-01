module

public import SymPlGH.Paper.Section46MatchgateCyclesStep34
public import SymPlGH.Algorithm.Pfaffian.PrincipalMinorGrassmannPlucker
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Lemma 46.7: the genericity polynomial

The generic members of `𝒢` in the proof of Lemma 46.7 are the invertible `A` whose orthogonal
matrix `Q` (`A γ(v) = γ(Q v) A`) has a separable characteristic polynomial. With
`Q̃(A)_{km} = 2^{-l} tr(γ_k A γ_m adj A)`, so that `Q = (det A)⁻¹ Q̃(A)` (the entry formula),
genericity is the nonvanishing of `Δ(A) = det A · Res(χ_{Q̃(A)}, χ_{Q̃(A)}')`.

* `IsPolyFun`, `IsPolyMat`: functions of one complex variable given by polynomials, and matrices
  of such functions; closed under the ring operations, determinants and adjugates.
* `isPolyFun_pfaffianSet`: principal Pfaffians along a polynomial family of matrices.
* `genericPoly`, `isPolyFun_genericPoly`: `Δ` along a polynomial family.
* `separable_charpoly_smul`: separability of `χ_{sN}` for `s ≠ 0`.
* `IsGenericMG`, `genericPoly_ne_zero_iff`: `Δ(A) ≠ 0` if and only if `A` is generic.
-/

@[expose] public section

namespace SymPlGH.Paper.MatchgateCycles

open Matrix Finset Polynomial SymPlGH.Algorithm.Pfaffian

/-! ## Polynomial functions of one variable -/

/-- A function `ℂ → ℂ` given by a polynomial. -/
def IsPolyFun (f : ℂ → ℂ) : Prop := ∃ p : ℂ[X], ∀ z, f z = p.eval z

namespace IsPolyFun

theorem const (c : ℂ) : IsPolyFun fun _ => c := ⟨C c, fun z => by simp⟩

theorem fun_id : IsPolyFun fun z => z := ⟨X, fun z => by simp⟩

theorem fun_add {f g : ℂ → ℂ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun fun z => f z + g z := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun z => by simp [hp, hq]⟩

theorem fun_mul {f g : ℂ → ℂ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun fun z => f z * g z := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun z => by simp [hp, hq]⟩

theorem fun_sub {f g : ℂ → ℂ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun fun z => f z - g z := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun z => by simp [hp, hq]⟩

theorem fun_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, IsPolyFun (f i)) :
    IsPolyFun fun z => ∑ i ∈ s, f i z := by
  have e : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i :=
    funext fun z => (Finset.sum_apply z s f).symm
  rw [e]
  exact Finset.sum_induction _ IsPolyFun (fun a b ha hb => ha.fun_add hb) (const 0) h

theorem fun_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, IsPolyFun (f i)) :
    IsPolyFun fun z => ∏ i ∈ s, f i z := by
  have e : (fun z => ∏ i ∈ s, f i z) = ∏ i ∈ s, f i :=
    funext fun z => (Finset.prod_apply z s f).symm
  rw [e]
  exact Finset.prod_induction _ IsPolyFun (fun a b ha hb => ha.fun_mul hb) (const 1) h

theorem continuous {f : ℂ → ℂ} (hf : IsPolyFun f) : Continuous f := by
  obtain ⟨p, hp⟩ := hf
  rw [show f = fun z => p.eval z from funext hp]
  exact p.continuous

end IsPolyFun

/-- A matrix of polynomial functions of one complex variable. -/
def IsPolyMat {ι κ : Type*} (A : ℂ → Matrix ι κ ℂ) : Prop := ∀ i j, IsPolyFun fun z => A z i j

namespace IsPolyMat

variable {ι κ μ : Type}

theorem exists_map_eval {ι κ : Type*} {A : ℂ → Matrix ι κ ℂ} (h : IsPolyMat A) :
    ∃ P : Matrix ι κ ℂ[X], ∀ z, A z = P.map (evalRingHom z) := by
  choose p hp using h
  exact ⟨Matrix.of fun i j => p i j, fun z => by ext i j; simp [hp]⟩

theorem of_map_eval {ι κ : Type*} {A : ℂ → Matrix ι κ ℂ} (P : Matrix ι κ ℂ[X])
    (h : ∀ z, A z = P.map (evalRingHom z)) : IsPolyMat A :=
  fun i j => ⟨P i j, fun z => by dsimp only; rw [h z]; simp⟩

theorem const {ι κ : Type*} (M : Matrix ι κ ℂ) : IsPolyMat fun _ => M :=
  fun i j => IsPolyFun.const (M i j)

theorem fun_mul [Fintype κ] {A : ℂ → Matrix μ κ ℂ} {B : ℂ → Matrix κ ι ℂ} (hA : IsPolyMat A)
    (hB : IsPolyMat B) : IsPolyMat fun z => A z * B z := fun i j => by
  simp only [Matrix.mul_apply]
  exact IsPolyFun.fun_sum _ fun k _ => (hA i k).fun_mul (hB k j)

theorem isPolyFun_det [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ} (hA : IsPolyMat A) :
    IsPolyFun fun z => (A z).det := by
  obtain ⟨P, hP⟩ := hA.exists_map_eval
  refine ⟨P.det, fun z => ?_⟩
  dsimp only
  rw [hP z, ← coe_evalRingHom, RingHom.map_det]
  rfl

theorem adjugate [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ} (hA : IsPolyMat A) :
    IsPolyMat fun z => (A z).adjugate := by
  obtain ⟨P, hP⟩ := hA.exists_map_eval
  refine of_map_eval P.adjugate fun z => ?_
  rw [hP z]
  exact (RingHom.map_adjugate (evalRingHom z) P).symm

theorem isPolyFun_trace [Fintype ι] {A : ℂ → Matrix ι ι ℂ} (hA : IsPolyMat A) :
    IsPolyFun fun z => (A z).trace := by
  simp only [Matrix.trace, Matrix.diag]
  exact IsPolyFun.fun_sum _ fun i _ => hA i i

theorem continuous {ι κ : Type*} {A : ℂ → Matrix ι κ ℂ} (hA : IsPolyMat A) : Continuous A :=
  continuous_pi fun i => continuous_pi fun j => (hA i j).continuous

end IsPolyMat

/-! ## Principal Pfaffians along a polynomial family -/

theorem isPolyFun_pfaffianSet {n : ℕ} (M : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hM : IsPolyMat M) (S : Finset (Fin n)) : IsPolyFun fun z => pfaffianSet (M z) S := by
  unfold pfaffianSet
  by_cases hS : Even S.card
  · simp only [hS, ite_true, pfaffianIndexed, pfaffian]
    exact (IsPolyFun.const _).fun_mul (IsPolyFun.fun_sum _ fun σ _ =>
      (IsPolyFun.const _).fun_mul (IsPolyFun.fun_prod _ fun i _ => hM _ _))
  · simp only [hS, ite_false]
    exact IsPolyFun.const 0

/-! ## Separability and the resultant -/

/-- For a matrix of order `d`, `Res(χ, χ') ≠ 0` (with the degrees `d`, `d - 1`) if and only if `χ`
is separable. -/
theorem resultant_charpoly_ne_zero_iff {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ) :
    resultant N.charpoly N.charpoly.derivative (Fintype.card ι) (Fintype.card ι - 1) ≠ 0 ↔
      N.charpoly.Separable := by
  have h1 : N.charpoly.natDegree = Fintype.card ι := charpoly_natDegree_eq_dim N
  have h2 : N.charpoly.derivative.natDegree = Fintype.card ι - 1 := by
    rw [natDegree_derivative, h1]
  rw [← h2, ← h1, Separable, ← isUnit_resultant_iff_isCoprime (charpoly_monic N),
    isUnit_iff_ne_zero]

/-- The characteristic polynomial of `s N` is `∏ (X - s λ)` over the roots `λ` of that of `N`. -/
theorem charpoly_smul_eq {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ) {s : ℂ}
    (hs : s ≠ 0) :
    (s • N).charpoly = ((N.charpoly.roots.map (s * ·)).map (X - C ·)).prod := by
  have hspl := IsAlgClosed.splits N.charpoly
  have hcard : N.charpoly.roots.card = Fintype.card ι := by
    rw [← hspl.natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  refine Polynomial.funext fun x => ?_
  rw [eval_charpoly, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
  have hx : Matrix.scalar ι x - s • N = s • (Matrix.scalar ι (x / s) - N) := by
    rw [smul_sub]
    congr 1
    ext i j
    simp only [Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with h
    · field_simp
    · simp
  rw [hx, det_smul, ← eval_charpoly, hspl.eval_eq_prod_roots_of_monic (charpoly_monic N),
    ← hcard, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
  field_simp

theorem roots_charpoly_smul {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ) {s : ℂ}
    (hs : s ≠ 0) : (s • N).charpoly.roots = N.charpoly.roots.map (s * ·) := by
  rw [charpoly_smul_eq N hs, roots_multiset_prod_X_sub_C]

/-- `χ_{sN}` is separable if and only if `χ_N` is, for `s ≠ 0`. -/
theorem separable_charpoly_smul {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ) {s : ℂ}
    (hs : s ≠ 0) : (s • N).charpoly.Separable ↔ N.charpoly.Separable := by
  rw [← nodup_roots_iff_of_splits (charpoly_monic _).ne_zero (IsAlgClosed.splits _),
    ← nodup_roots_iff_of_splits (charpoly_monic _).ne_zero (IsAlgClosed.splits _),
    roots_charpoly_smul N hs, Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hs)]

/-! ## The genericity polynomial -/

/-- `Q̃(A)_{km} = 2^{-l} tr(γ_k A γ_m adj A)`. -/
noncomputable def qTilde (l : ℕ) (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) :
    Matrix (MajoranaIndex l) (MajoranaIndex l) ℂ :=
  Matrix.of fun k m => (2 ^ l : ℂ)⁻¹ * trace (majorana l k * A * majorana l m * A.adjugate)

/-- `Δ(A) = det A · Res(χ_{Q̃(A)}, χ_{Q̃(A)}')`, with the degrees `2l` and `2l - 1`. -/
noncomputable def genericPoly (l : ℕ) (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) : ℂ :=
  A.det * resultant (qTilde l A).charpoly (qTilde l A).charpoly.derivative
    (Fintype.card (MajoranaIndex l)) (Fintype.card (MajoranaIndex l) - 1)

theorem isPolyMat_qTilde {l : ℕ} {A : ℂ → Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    (hA : IsPolyMat A) : IsPolyMat fun z => qTilde l (A z) := fun k m => by
  simp only [qTilde, Matrix.of_apply]
  exact (IsPolyFun.const _).fun_mul (IsPolyMat.isPolyFun_trace
    ((((IsPolyMat.const _).fun_mul hA).fun_mul (IsPolyMat.const _)).fun_mul hA.adjugate))

/-- `Δ` along a polynomial family of matrices is a polynomial function. -/
theorem isPolyFun_genericPoly {l : ℕ} {A : ℂ → Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    (hA : IsPolyMat A) : IsPolyFun fun z => genericPoly l (A z) := by
  refine hA.isPolyFun_det.fun_mul ?_
  obtain ⟨P, hP⟩ := (isPolyMat_qTilde hA).exists_map_eval
  refine ⟨resultant P.charpoly P.charpoly.derivative (Fintype.card (MajoranaIndex l))
    (Fintype.card (MajoranaIndex l) - 1), fun z => ?_⟩
  dsimp only
  rw [hP z, charpoly_map, derivative_map, resultant_map_map, coe_evalRingHom]

/-! ## Generic members -/

/-- `A` is invertible and its orthogonal matrix `Q` has a separable characteristic polynomial. -/
def IsGenericMG (l : ℕ) (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) : Prop :=
  IsUnit A ∧ ∃ Q : Matrix (MajoranaIndex l) (MajoranaIndex l) ℂ, Qᵀ * Q = 1 ∧
    (∀ v, A * majoranaOf l v = majoranaOf l (Q *ᵥ v) * A) ∧ Q.charpoly.Separable

/-- The entry formula with the adjugate: `Q = (det A)⁻¹ Q̃(A)`. -/
theorem eq_smul_qTilde {l : ℕ} {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ} (hU : IsUnit A)
    {Q : Matrix (MajoranaIndex l) (MajoranaIndex l) ℂ}
    (hAQ : ∀ v, A * majoranaOf l v = majoranaOf l (Q *ᵥ v) * A) :
    Q = (A.det)⁻¹ • qTilde l A := by
  ext k m
  rw [step3_entry hU hAQ k m, Matrix.inv_def, Ring.inverse_eq_inv]
  simp only [qTilde, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.mul_smul,
    Matrix.trace_smul]
  ring

theorem genericPoly_ne_zero_iff {l : ℕ} {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    (hA : A ∈ matchgateClass l) : genericPoly l A ≠ 0 ↔ IsGenericMG l A := by
  unfold genericPoly IsGenericMG
  rw [mul_ne_zero_iff, resultant_charpoly_ne_zero_iff]
  constructor
  · rintro ⟨hdet, hsep⟩
    have hU : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hdet)
    obtain ⟨Q, hQ, hAQ⟩ := step3_orthogonal hA hU
    refine ⟨hU, Q, hQ, hAQ, ?_⟩
    rw [eq_smul_qTilde hU hAQ, separable_charpoly_smul _ (inv_ne_zero hdet)]
    exact hsep
  · rintro ⟨hU, Q, -, hAQ, hsep⟩
    have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det A).1 hU)
    refine ⟨hdet, ?_⟩
    rw [eq_smul_qTilde hU hAQ, separable_charpoly_smul _ (inv_ne_zero hdet)] at hsep
    exact hsep

/-- A nonzero multiple of a generic member is generic, with the same `Q`. -/
theorem IsGenericMG.smul {l : ℕ} {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    (hA : IsGenericMG l A) {s : ℂ} (hs : s ≠ 0) : IsGenericMG l (s • A) := by
  obtain ⟨hU, Q, hQ, hAQ, hsep⟩ := hA
  refine ⟨?_, Q, hQ, fun v => ?_, hsep⟩
  · rw [Matrix.isUnit_iff_isUnit_det, det_smul]
    exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ hs)).mul ((Matrix.isUnit_iff_isUnit_det A).1 hU)
  · rw [Matrix.smul_mul, Matrix.mul_smul, hAQ v]

end SymPlGH.Paper.MatchgateCycles
