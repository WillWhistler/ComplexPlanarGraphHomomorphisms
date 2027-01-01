module

public import Mathlib.Analysis.Matrix.Spectrum
public import SymPlGH.Algebra.Super.GoodField
public import SymPlGH.Core.AlgebraicMatrixEntries
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Algebraic entries of kernel and joint eigenspace projections

Lemma 15.21 (the line generators of a factor are joint eigenspace
projections of the coefficient matrices of an actual projection, applied to algebraic vectors).

* `algebraic_of_kernel_projection`: the orthogonal projection onto the kernel of a matrix `N` with
  algebraic entries has algebraic entries. With `G = Nᴴ N` and the nonzero roots `μ` of the
  characteristic polynomial of `G`, the projection is `Π_μ (1 - μ⁻¹ G)` (`kerProj`): in the unitary
  diagonalization of the Hermitian matrix `G` this product is the diagonal indicator of the zero
  eigenvalues (`kerProj_spectral`); its entries are algebraic because the roots are.
* `algebraic_of_jointEigenProjection`: a nonzero orthogonal projection on which every member of a
  finite family of matrices with algebraic entries acts by a scalar, and which is the whole joint
  eigenspace for those scalars, has algebraic entries: the scalars are eigenvalues, hence algebraic,
  and the projection is the kernel projection of the stacked matrix `(T_k - c_k)_k`.
* `algebraic_mul`: products of matrices with algebraic entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The nonzero roots of the characteristic polynomial. -/
def nzRoots (G : Matrix n n ℂ) : Finset ℂ := G.charpoly.roots.toFinset.erase 0

/-- **The kernel projection** `Π_μ (1 - μ⁻¹ G)` over the nonzero roots `μ`. -/
def kerProj (G : Matrix n n ℂ) : Matrix n n ℂ := ((nzRoots G).toList.map fun μ => 1 - μ⁻¹ • G).prod

/-- If `G` has entries in the good field `F`, so does its kernel projection. -/
theorem kerProj_kmat (F : GoodField) {G : Matrix n n ℂ} (hG : KMat F G) :
    KMat F (kerProj G) := by
  have hroots : ∀ μ ∈ (nzRoots G).toList, μ ∈ F.K := by
    intro μ hμ
    rw [Finset.mem_toList, nzRoots, Finset.mem_erase, Multiset.mem_toFinset] at hμ
    exact F.eig_mem G hG μ (Polynomial.isRoot_of_mem_roots hμ.2)
  unfold kerProj
  generalize (nzRoots G).toList = l at hroots
  induction l with
  | nil => exact KMat.one
  | cons μ l ih =>
    rw [List.map_cons, List.prod_cons]
    exact (KMat.sub KMat.one (KMat.smul hG
      (F.K.inv_mem (hroots μ List.mem_cons_self)))).mul
      (ih fun ν h => hroots ν (List.mem_cons_of_mem _ h))

/-- The kernel projection of `G` fixes every vector in the kernel of `G`. -/
theorem kerProj_fix (G : Matrix n n ℂ) {v : n → ℂ} (hv : G *ᵥ v = 0) : kerProj G *ᵥ v = v := by
  unfold kerProj
  induction (nzRoots G).toList with
  | nil => simp
  | cons μ l ih =>
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih, sub_mulVec, one_mulVec, smul_mulVec, hv,
      smul_zero, sub_zero]

/-- A product of terms `1 - μ⁻¹ D` over a list, with `D` diagonal, is the diagonal of the entrywise
    products. -/
theorem prod_diag (d : n → ℂ) (l : List ℂ) :
    (l.map fun μ => 1 - μ⁻¹ • diagonal d).prod = diagonal fun i => (l.map fun μ => 1 - μ⁻¹ * d i).prod := by
  induction l with
  | nil => simp
  | cons μ l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    have e : 1 - μ⁻¹ • diagonal d = diagonal fun i => 1 - μ⁻¹ * d i := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [e, diagonal_mul_diagonal]
    simp

/-- **The kernel projection in the unitary diagonalization**: the indicator of the zero
eigenvalues. -/
theorem kerProj_spectral {G : Matrix n n ℂ} (hG : G.IsHermitian) :
    kerProj G = Unitary.conjStarAlgAut ℂ _ hG.eigenvectorUnitary
      (diagonal fun i => if hG.eigenvalues i = 0 then 1 else 0) := by
  set φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hG.eigenvectorUnitary
  have hspec : G = φ (diagonal (RCLike.ofReal ∘ hG.eigenvalues)) := hG.spectral_theorem
  have key : ∀ l : List ℂ, (l.map fun μ => 1 - μ⁻¹ • G).prod =
      φ ((l.map fun μ => 1 - μ⁻¹ • diagonal (RCLike.ofReal ∘ hG.eigenvalues)).prod) := by
    intro l
    induction l with
    | nil => simp
    | cons μ l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, map_mul, map_sub, map_one,
        map_smul, ← hspec]
  unfold kerProj
  rw [key, prod_diag]
  congr 2
  funext i
  by_cases h : hG.eigenvalues i = 0
  · simp [h]
  · have hmem : ((hG.eigenvalues i : ℝ) : ℂ) ∈ (nzRoots G).toList := by
      rw [Finset.mem_toList, nzRoots, Finset.mem_erase, Multiset.mem_toFinset,
        hG.roots_charpoly_eq_eigenvalues]
      exact ⟨by exact_mod_cast h, Multiset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    simp only [h, ↓reduceIte, Function.comp]
    refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, ?_⟩)
    have : ((hG.eigenvalues i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
    field_simp
    simp

/-- The kernel projection of a Hermitian matrix is self-adjoint. -/
theorem kerProj_herm {G : Matrix n n ℂ} (hG : G.IsHermitian) : (kerProj G)ᴴ = kerProj G := by
  rw [kerProj_spectral hG, ← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 2
  funext i
  by_cases h : hG.eigenvalues i = 0 <;> simp [h]

/-- A Hermitian matrix annihilates its kernel projection. -/
theorem mul_kerProj {G : Matrix n n ℂ} (hG : G.IsHermitian) : G * kerProj G = 0 := by
  rw [kerProj_spectral hG]
  have hspec := hG.spectral_theorem
  have e : G * (Unitary.conjStarAlgAut ℂ _ hG.eigenvectorUnitary)
      (diagonal fun i => if hG.eigenvalues i = 0 then (1 : ℂ) else 0) =
      (Unitary.conjStarAlgAut ℂ _ hG.eigenvectorUnitary) (diagonal (RCLike.ofReal ∘ hG.eigenvalues)) *
      (Unitary.conjStarAlgAut ℂ _ hG.eigenvectorUnitary)
        (diagonal fun i => if hG.eigenvalues i = 0 then (1 : ℂ) else 0) := by
    rw [← hspec]
  rw [e, ← map_mul, diagonal_mul_diagonal]
  have : (fun i => (RCLike.ofReal ∘ hG.eigenvalues) i * if hG.eigenvalues i = 0 then (1 : ℂ) else 0) = 0 := by
    funext i
    by_cases h : hG.eigenvalues i = 0 <;> simp [h]
  rw [this, show (diagonal (0 : n → ℂ)) = 0 from diagonal_zero, map_zero]

/-- Two square matrices that agree on every vector are equal. -/
theorem ext_mulVec {A B : Matrix n n ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa [Matrix.toLin'_apply] using h v)

/-- **The orthogonal projection onto the kernel of an algebraic matrix is algebraic.** -/
theorem algebraic_of_kernel_projection {m : Type} [Fintype m]
    (N : Matrix m n ℂ) (hN : ∀ i j, IsAlgebraic ℚ (N i j))
    {P : Matrix n n ℂ} (idem : P * P = P) (herm : Pᴴ = P)
    (range : ∀ v : n → ℂ, P *ᵥ v = v ↔ N *ᵥ v = 0) :
    ∀ i j, IsAlgebraic ℚ (P i j) := by
  set G := Nᴴ * N
  have hG : G.IsHermitian := isHermitian_conjTranspose_mul_self N
  have kerG : ∀ v, G *ᵥ v = 0 → N *ᵥ v = 0 := by
    intro v hv
    have e : star v ⬝ᵥ (G *ᵥ v) = star (N *ᵥ v) ⬝ᵥ (N *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
    rw [hv, dotProduct_zero] at e
    exact dotProduct_star_self_eq_zero.mp e.symm
  set Q := kerProj G
  have hPQ : P * Q = Q := ext_mulVec fun v => by
    rw [← mulVec_mulVec]
    refine (range _).mpr (kerG _ ?_)
    rw [mulVec_mulVec, mul_kerProj hG, zero_mulVec]
  have hQP : Q * P = P := ext_mulVec fun v => by
    rw [← mulVec_mulVec]
    apply kerProj_fix
    have hN : N *ᵥ (P *ᵥ v) = 0 := (range _).mp (by rw [mulVec_mulVec, idem])
    rw [← mulVec_mulVec, hN, mulVec_zero]
  have hEq : P = Q := by
    calc P = Pᴴ := herm.symm
      _ = (Q * P)ᴴ := by rw [hQP]
      _ = P * Q := by rw [conjTranspose_mul, herm, kerProj_herm hG]
      _ = Q := hPQ
  have hK : KMat GoodField.algebraic Q :=
    kerProj_kmat _ ((KMat.conjTranspose fun i j => GoodField.mem_algebraic_iff.mpr (hN i j)).mul
      fun i j => GoodField.mem_algebraic_iff.mpr (hN i j))
  intro i j
  rw [hEq]
  exact GoodField.mem_algebraic_iff.mp (hK i j)

/-- **Joint eigenspace projections are algebraic.** -/
theorem algebraic_of_jointEigenProjection {ι : Type} [Fintype ι]
    (T : ι → Matrix n n ℂ) (hT : ∀ k i j, IsAlgebraic ℚ (T k i j))
    {P : Matrix n n ℂ} (idem : P * P = P) (herm : Pᴴ = P) (ne : P ≠ 0)
    (c : ι → ℂ) (scalar : ∀ k, T k * P = c k • P)
    (full : ∀ v : n → ℂ, (∀ k, T k *ᵥ v = c k • v) → P *ᵥ v = v) :
    ∀ i j, IsAlgebraic ℚ (P i j) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, (fun i => P i j) ≠ 0 := by
    by_contra h
    push Not at h
    exact ne (Matrix.ext fun i j => congrFun (h j) i)
  have hc : ∀ k, IsAlgebraic ℚ (c k) := by
    intro k
    have hTv : T k *ᵥ (fun i => P i j₀) = c k • (fun i => P i j₀) := by
      funext i
      have e := congrFun (congrFun (scalar k) i) j₀
      simpa [Matrix.mul_apply, mulVec, dotProduct] using e
    have hs : Matrix.scalar n (c k) = c k • (1 : Matrix n n ℂ) := by
      ext i j; simp [Matrix.one_apply, diagonal_apply]
    have hv : (Matrix.scalar n (c k) - T k) *ᵥ (fun i => P i j₀) = 0 := by
      rw [hs, sub_mulVec, smul_mulVec, one_mulVec, hTv, sub_self]
    have hdet : (Matrix.scalar n (c k) - T k).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hj₀, hv⟩
    rw [← Matrix.eval_charpoly] at hdet
    exact GoodField.mem_algebraic_iff.mp (GoodField.algebraic.eig_mem (T k)
      (fun i j => GoodField.mem_algebraic_iff.mpr (hT k i j)) (c k) hdet)
  let N : Matrix (ι × n) n ℂ := fun p j => (T p.1 - c p.1 • 1) p.2 j
  have hN : ∀ p j, IsAlgebraic ℚ (N p j) := by
    intro p j
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hT p.1 p.2 j).sub ((hc p.1).mul (AlgEntries.one p.2 j))
  have hNv : ∀ v, N *ᵥ v = 0 ↔ ∀ k, T k *ᵥ v = c k • v := by
    intro v
    have e : ∀ k i, (N *ᵥ v) (k, i) = (T k *ᵥ v - c k • v) i := by
      intro k i
      simp [N, mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]
    constructor
    · intro h k
      funext i
      have := e k i
      rw [h] at this
      exact (sub_eq_zero.mp this.symm)
    · intro h
      funext p
      rw [show p = (p.1, p.2) from rfl, e, h p.1, sub_self]
      rfl
  refine algebraic_of_kernel_projection N hN idem herm fun v => ?_
  rw [hNv]
  constructor
  · intro hv k
    rw [← hv, mulVec_mulVec, scalar k, smul_mulVec, hv]
  · exact full v

end SymPlGH.Evaluation.Odd.Matching
