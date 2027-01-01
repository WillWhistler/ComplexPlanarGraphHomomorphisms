module

public import SymPlGH.Evaluation.Odd.Overlap.Collection
public import SymPlGH.Evaluation.Odd.Overlap.Marginal
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Lemma 15.21 for actual positive tensors

Lemmas 13.1 and 15.21 (every actual nonzero positive operator is a positive
multiple of a projection), with the finiteness of rays of the serial powers of one member
(Lemma 15.21).

* `posSemidef_mul_self_of_pow`: a positive matrix `A` over `ℂ` with `A^(b+1) = c A^(a+1)`, `a < b`,
  satisfies `A A = μ A`: every nonzero eigenvalue `λ ≥ 0` has `λ^(b-a) = c`, so all are equal.
* `ActualCollection.mul_self_of_gram`: an actual tensor whose complex image is positive is a multiple
  of a projection, `f f = c f`, with `c` in the record field: its powers are actual, so two of them
  lie on one ray.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

section MatrixR1

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A matrix killing every eigenvector of a Hermitian matrix is zero. -/
theorem IsHermitian.eq_zero_of_mulVec_eigenvectorBasis {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {B : Matrix n n ℂ} (h : ∀ j, B *ᵥ ⇑(hA.eigenvectorBasis j) = 0) : B = 0 := by
  have hBU : B * (hA.eigenvectorUnitary : Matrix n n ℂ) = 0 := by
    ext i j
    have e := congrFun (h j) i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at e
    simp only [Matrix.mul_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.zero_apply]
    exact e
  calc B = B * ((hA.eigenvectorUnitary : Matrix n n ℂ) * star (hA.eigenvectorUnitary : Matrix n n ℂ)) := by
        rw [Unitary.mul_star_self_of_mem (hA.eigenvectorUnitary).2, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, hBU, Matrix.zero_mul]

/-- Powers of a Hermitian matrix act on each eigenvector by the corresponding power of its
    eigenvalue. -/
theorem IsHermitian.pow_mulVec_eigenvectorBasis {A : Matrix n n ℂ} (hA : A.IsHermitian) (j : n) :
    ∀ k : ℕ, (A ^ k) *ᵥ ⇑(hA.eigenvectorBasis j) =
      ((hA.eigenvalues j : ℂ) ^ k) • ⇑(hA.eigenvectorBasis j)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, ← Matrix.mulVec_mulVec, hA.mulVec_eigenvectorBasis,
      RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mulVec_smul,
      IsHermitian.pow_mulVec_eigenvectorBasis hA j k, smul_smul, pow_succ, mul_comm]
    rfl

/-- **(Lemma 15.21) for matrices**: a positive matrix with two proportional powers is a multiple of a
projection. -/
theorem posSemidef_mul_self_of_pow {A : Matrix n n ℂ} (hA : A.PosSemidef) {a b : ℕ} (hab : a < b)
    (c : ℂ) (h : A ^ (b + 1) = c • A ^ (a + 1)) : ∃ μ : ℂ, A * A = μ • A := by
  set H := hA.isHermitian
  set lam := H.eigenvalues
  have hnn : ∀ j, 0 ≤ lam j := fun j => hA.eigenvalues_nonneg j
  have hpow : ∀ j, (lam j : ℂ) ^ (b + 1) = c * (lam j : ℂ) ^ (a + 1) := by
    intro j
    have e := congrArg (fun M => M *ᵥ ⇑(H.eigenvectorBasis j)) h
    simp only at e
    rw [Matrix.smul_mulVec, IsHermitian.pow_mulVec_eigenvectorBasis H j,
      IsHermitian.pow_mulVec_eigenvectorBasis H j, smul_smul] at e
    have hv : (⇑(H.eigenvectorBasis j) : n → ℂ) ≠ 0 := by
      intro h0
      exact (H.eigenvectorBasis).orthonormal.ne_zero j (PiLp.ext fun i => congrFun h0 i)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have e' := congrFun e i
    simp only [Pi.smul_apply, smul_eq_mul] at e'
    exact mul_right_cancel₀ hi e'
  -- all positive eigenvalues are equal
  have key : ∃ μ : ℝ, ∀ j, lam j * lam j = μ * lam j := by
    by_cases hex : ∃ j, lam j ≠ 0
    · obtain ⟨j0, hj0⟩ := hex
      refine ⟨lam j0, fun j => ?_⟩
      by_cases hj : lam j = 0
      · rw [hj]; ring
      · have root : ∀ j, lam j ≠ 0 → (lam j : ℂ) ^ (b - a) = c := by
          intro j hj
          have hz : (lam j : ℂ) ^ (a + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hj)
          have e := hpow j
          rw [show b + 1 = (a + 1) + (b - a) by omega, pow_add] at e
          exact mul_left_cancel₀ hz (by rw [e]; ring)
        have e1 := root j hj
        have e2 := root j0 hj0
        have e3 : (lam j) ^ (b - a) = (lam j0) ^ (b - a) := by
          exact_mod_cast e1.trans e2.symm
        have := (pow_left_inj₀ (hnn j) (hnn j0) (by omega : b - a ≠ 0)).mp e3
        rw [this]
    · push Not at hex
      exact ⟨0, fun j => by simp [hex j]⟩
  obtain ⟨μ, hμ⟩ := key
  refine ⟨μ, ?_⟩
  have hz := IsHermitian.eq_zero_of_mulVec_eigenvectorBasis H (B := A * A - (μ : ℂ) • A) fun j => by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, H.mulVec_eigenvectorBasis,
      Matrix.mulVec_smul, H.mulVec_eigenvectorBasis]
    have e : ((lam j : ℂ) * (lam j : ℂ)) = (μ : ℂ) * (lam j : ℂ) := by exact_mod_cast hμ j
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Complex.real_smul, smul_eq_mul]
    simp only [lam] at e
    linear_combination (⇑(H.eigenvectorBasis j) i) * e
  exact sub_eq_zero.mp hz

end MatrixR1

namespace ActualCollection

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- Positive powers of an actual map are actual. -/
theorem pow_succ_mem (C : ActualCollection L S conj) {X : List (Fin S.types)} {f : SiteTensor L S X X}
    (hf : f ∈ C.actual X X) : ∀ k : ℕ, f ^ (k + 1) ∈ C.actual X X
  | 0 => by simpa using hf
  | k + 1 => by
    rw [pow_succ]
    exact C.comp_mem _ _ hf (pow_succ_mem C hf k)

/-- The trace commutes with the complex embedding. -/
theorem map_trace_embedding {X : List (Fin S.types)} (f : SiteTensor L S X X) :
    (f.map L.complexEmbedding).trace = L.complexEmbedding f.trace := by
  simp [Matrix.trace, map_sum]

/-- **(Lemma 15.21) for actual collections**: an actual tensor whose complex image is positive is a
multiple of a projection. -/
theorem mul_self_of_gram (C : ActualCollection L S conj) {X : List (Fin S.types)}
    {f : SiteTensor L S X X} (hf : f ∈ C.actual X X)
    (hpos : IsGram ((f : Matrix _ _ L.K).map L.complexEmbedding)) :
    ∃ c : L.K, f * f = c • f := by
  classical
  set φ := L.complexEmbedding
  set A : Matrix (WordSiteIdx S X) (WordSiteIdx S X) ℂ := f.map φ
  have hmap : ∀ g : SiteTensor L S X X, g.map φ = φ.mapMatrix g := fun _ => rfl
  have hinj : ∀ g h : SiteTensor L S X X, g.map φ = h.map φ → g = h :=
    fun g h e => Matrix.map_injective φ.injective e
  -- two powers on one ray
  obtain ⟨a, b, hab, hray⟩ := (C.finite X X).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => SymPlGH.projectiveRay L.K (f ^ (k + 1)))
    (fun k => Set.mem_image_of_mem _ (C.pow_succ_mem hf k))
  have hmem : f ^ (b + 1) ∈ SymPlGH.projectiveRay L.K (f ^ (a + 1)) := by
    rw [show SymPlGH.projectiveRay L.K (f ^ (a + 1)) = SymPlGH.projectiveRay L.K (f ^ (b + 1)) from hray]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hpowC : A ^ (b + 1) = φ c • A ^ (a + 1) := by
    have hp : ∀ k : ℕ, (f ^ k).map φ = A ^ k := fun k => map_pow φ.mapMatrix f k
    rw [← hp, ← hp, ← hc]
    ext i j
    simp
  obtain ⟨k, Y, hY⟩ := hpos
  have hpsd : A.PosSemidef := by
    rw [show A = Yᴴ * Y from hY]
    exact Matrix.posSemidef_conjTranspose_mul_self Y
  obtain ⟨μ, hμ⟩ := posSemidef_mul_self_of_pow hpsd hab (φ c) hpowC
  by_cases hA : A = 0
  · refine ⟨0, ?_⟩
    have : f = 0 := hinj f 0 (by rw [show f.map φ = A from rfl, hA]; simp)
    rw [this]; simp
  · have hgram : IsGram A := ⟨k, Y, hY⟩
    have htr : A.trace ≠ 0 := hgram.trace_ne_zero hA
    refine ⟨(f * f).trace / f.trace, hinj _ _ ?_⟩
    have hAA : (f * f).map φ = A * A := by rw [hmap, map_mul]; rfl
    have htrf : φ f.trace = A.trace := (map_trace_embedding f).symm
    have htrff : φ (f * f).trace = (A * A).trace := by rw [← hAA, map_trace_embedding]
    have hsm : ∀ cc : L.K, (cc • f).map φ = φ cc • A := fun cc => by ext; simp [A]
    rw [hAA, hsm, map_div₀, htrf, htrff, hμ, Matrix.trace_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ htr]

end ActualCollection

end SymPlGH.Evaluation.Odd.Overlap
