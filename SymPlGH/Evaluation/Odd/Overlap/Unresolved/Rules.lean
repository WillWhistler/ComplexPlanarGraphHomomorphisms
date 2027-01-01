module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Statements
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.21 and Corollary 13.2 on an actual collection

See Lemma 15.21.

* `psd_mul_self_of_pow_eq`: a positive semidefinite complex matrix two of whose powers are
  proportional satisfies `F F = δ F` for a real `δ ≥ 0`: its nonzero eigenvalues are one number.
* `ActualCollection.exists_pow_ray`: two distinct powers of an actual endomorphism are proportional,
  by whole finite type.
* `positiveRule` (Lemma 13.1): a nonzero actual endomorphism whose complex reading is positive semidefinite
  is a nonzero multiple of an idempotent.
* `commutingRule` (Corollary 13.2): actual self-adjoint idempotents fixing a common nonzero vector commute.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

section Spectral

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **The nonzero eigenvalues of a positive matrix with two proportional powers are one number.** -/
theorem psd_mul_self_of_pow_eq {F : Matrix n n ℂ} (hF : F.PosSemidef) {j k : ℕ} (hjk : j < k)
    {μ : ℂ} (h : F ^ k = μ • F ^ j) : ∃ δ : ℝ, 0 ≤ δ ∧ F * F = (δ : ℂ) • F := by
  classical
  set Φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hF.1.eigenvectorUnitary
  set d := hF.1.eigenvalues
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ d)
  have hspec : F = Φ D := hF.1.spectral_theorem
  have hD : D ^ k = μ • D ^ j := by
    apply Φ.injective
    have e1 : Φ (D ^ k) = (Φ D) ^ k := map_pow Φ D k
    have e2 : Φ (μ • D ^ j) = μ • (Φ D) ^ j := by rw [map_smul, map_pow]
    show Φ (D ^ k) = Φ (μ • D ^ j)
    rw [e1, e2, ← hspec, h]
  have hd : ∀ i, (d i : ℂ) ^ k = μ * (d i : ℂ) ^ j := by
    intro i
    have := congrFun (congrFun hD i) i
    simpa [D, diagonal_pow] using this
  by_cases hz : ∀ i, d i = 0
  · refine ⟨0, le_rfl, ?_⟩
    have : D = 0 := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [D, hz a]
      · simp [D, hab]
    rw [hspec, this, map_zero, mul_zero, smul_zero]
  · obtain ⟨i0, hi0⟩ := not_forall.mp hz
    have hpos : ∀ i, 0 ≤ d i := fun i => hF.eigenvalues_nonneg i
    have hroot : ∀ i, d i ≠ 0 → (d i : ℂ) ^ (k - j) = μ := by
      intro i hi
      have hne : (d i : ℂ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hi)
      have := hd i
      rw [show k = (k - j) + j by omega, pow_add] at this
      exact mul_right_cancel₀ hne (this.trans (by ring))
    have key : ∀ i, d i * d i = d i0 * d i := by
      intro i
      by_cases hi : d i = 0
      · simp [hi]
      · have e : (d i : ℂ) ^ (k - j) = (d i0 : ℂ) ^ (k - j) := (hroot i hi).trans (hroot i0 hi0).symm
        have e' : d i ^ (k - j) = d i0 ^ (k - j) := by exact_mod_cast e
        have := (pow_left_inj₀ (hpos i) (hpos i0) (by omega : k - j ≠ 0)).mp e'
        rw [this]
    refine ⟨d i0, hpos i0, ?_⟩
    have hDD : D * D = ((d i0 : ℝ) : ℂ) • D := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [D, diagonal_mul_diagonal, diagonal_apply_eq, Function.comp_apply,
          Matrix.smul_apply, smul_eq_mul]
        have hk := congrArg (fun r : ℝ => (r : ℂ)) (key a)
        simpa using hk
      · simp [D, hab]
    rw [hspec, ← map_mul, hDD, map_smul]

end Spectral

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

namespace ActualCollection

variable (C : ActualCollection L S conj)

/-- Powers of actual maps are actual. -/
theorem pow_mem {X : List (Fin S.types)} {f : SiteTensor L S X X} (hf : f ∈ C.actual X X) :
    ∀ k : ℕ, f ^ k ∈ C.actual X X
  | 0 => by rw [pow_zero]; exact C.id_mem X
  | k + 1 => by rw [pow_succ]; exact C.comp_mem f (f ^ k) hf (pow_mem hf k)

/-- **Two powers of an actual endomorphism are proportional** (whole finite type). -/
theorem exists_pow_ray {X : List (Fin S.types)} {f : SiteTensor L S X X} (hf : f ∈ C.actual X X) :
    ∃ j k : ℕ, j < k ∧ ∃ a : L.K, f ^ k = a • f ^ j := by
  obtain ⟨j, k, hjk, heq⟩ := (C.finite X X).exists_lt_map_eq_of_forall_mem
    (f := fun k => SymPlGH.projectiveRay L.K (f ^ k))
    (fun k => (⟨f ^ k, C.pow_mem hf k, rfl⟩ :
      SymPlGH.projectiveRay L.K (f ^ k) ∈ SymPlGH.projectiveRay L.K '' C.actual X X))
  refine ⟨j, k, hjk, ?_⟩
  have hmem : f ^ k ∈ SymPlGH.projectiveRay L.K (f ^ j) := by
    rw [show SymPlGH.projectiveRay L.K (f ^ j) = SymPlGH.projectiveRay L.K (f ^ k) from heq]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨a, ha.symm⟩

end ActualCollection

/-- The complex embedding of a power is the power of the embedding. -/
theorem map_pow_complex {X : List (Fin S.types)} (f : SiteTensor L S X X) (k : ℕ) :
    (f ^ k).map L.complexEmbedding = (f.map L.complexEmbedding) ^ k :=
  map_pow (RingHom.mapMatrix L.complexEmbedding) f k

section Compression

variable {n : Type} [Fintype n]

/-- Two orthogonal projections whose compression `P Q P` is idempotent commute. -/
theorem commute_of_compress_idem {P Q : Matrix n n ℂ} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPh : Pᴴ = P) (hQh : Qᴴ = Q) (hE : P * Q * P * (P * Q * P) = P * Q * P) :
    P * Q = Q * P := by
  have hPP : ∀ Z, P * (P * Z) = P * Z := fun Z => by rw [← Matrix.mul_assoc, hP]
  have hQQ : ∀ Z, Q * (Q * Z) = Q * Z := fun Z => by rw [← Matrix.mul_assoc, hQ]
  have hE' : P * (Q * (P * (Q * P))) = P * (Q * P) := by
    have := hE
    simp only [Matrix.mul_assoc, hPP] at this
    exact this
  set X := Q * P - P * Q * P
  have hXh : Xᴴ = P * Q - P * Q * P := by
    simp only [X, conjTranspose_sub, conjTranspose_mul, hPh, hQh, Matrix.mul_assoc]
  have hX : Xᴴ * X = 0 := by
    rw [hXh]
    simp only [X, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hPP, hQQ, hE']
    abel
  have hX0 : X = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hX
  have hQP : Q * P = P * Q * P := sub_eq_zero.mp hX0
  have hPQ : P * Q = P * Q * P := by
    have := congrArg conjTranspose hQP
    simp only [conjTranspose_mul, hPh, hQh, Matrix.mul_assoc] at this
    rw [Matrix.mul_assoc]
    exact this
  rw [hPQ, hQP]

end Compression

end SymPlGH.Evaluation.Odd.Overlap
