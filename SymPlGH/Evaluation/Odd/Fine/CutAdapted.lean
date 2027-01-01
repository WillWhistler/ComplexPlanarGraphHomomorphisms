module

public import SymPlGH.Evaluation.Odd.Fine.CutParity
public import SymPlGH.Algebra.SuperStar.FibreGrading

@[expose] public section

attribute [local simp] Function.swap

/-!
# The parity of the host in adapted coordinates (Section 15)

Lemma 15.16 (at a component the column is a full matrix algebra),
Lemma 15.17 and its proof: an involution of the host that is self-adjoint, keeps the grades and is multiplicative
for the twisted product and unital is, read in the reduced blocks of the chart, a family of involutive
automorphisms of the blocks (`HostBlockChart.parityBlocks_fibreInvolution`); in coordinates adapted to
it, fibre by fibre, it is the sign of parities of the reduced coordinates.

* `vecR X`: the reduced vector of a rectangular matrix; `(A ⊗ₖ B) *ᵥ vecR X = vecR (A X Bᵀ)`.
* `HostBlockChart.conj K W`: the chart re-chosen in every reduced block by the unitaries
  `W α ⊗ conj (W β)` (`X ↦ W α X (W β)ᴴ`); it is again a chart of the host, the contraction of the
  reduced blocks being invariant (`contrMat_conj`).
* `HostBlockChart.exists_conj_hostParity`: there are unitaries `W α` such that the re-chosen chart
  carries a `HostParity` with the given `ε`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Selection
  SymPlGH.Algebra.Super
open scoped Kronecker

universe u v

section Vec

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z]

/-- The reduced vector of a rectangular matrix. -/
def vecR (A : Matrix X Y ℂ) : X × Y → ℂ := fun p => A p.1 p.2

/-- The rectangular matrix of a reduced vector. -/
def unvecR (v : X × Y → ℂ) : Matrix X Y ℂ := Matrix.of fun a b => v (a, b)

/-- Row vectorization undoes row unvectorization. -/
theorem vecR_unvecR (v : X × Y → ℂ) : vecR (unvecR v) = v := rfl

/-- `A ⊗ₖ B` acts on the row vectorization of `M` as `A * M * Bᵀ`. -/
theorem kronecker_mulVec_vecR (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) (M : Matrix X Y ℂ) :
    (A ⊗ₖ B) *ᵥ vecR M = vecR (A * M * Bᵀ) := by
  funext p
  simp only [vecR, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- The contraction matrix on row vectorizations is the matrix product. -/
theorem contrMat_mulVec_vecR {P : Type} [Fintype P] [DecidableEq P] {F : P → Type}
    [∀ α, Fintype (F α)] [∀ α, DecidableEq (F α)] (α γ β : P) (A : Matrix (F α) (F γ) ℂ)
    (B : Matrix (F γ) (F β) ℂ) : contrMat F α γ β *ᵥ kvec (vecR A) (vecR B) = vecR (A * B) := by
  funext p
  rw [contrMat_mulVec_kvec]
  rfl

/-- Matrices agreeing on all vectors are equal. -/
theorem mulVec_ext {U V : Type} [Fintype U] [DecidableEq U] {A B : Matrix V U ℂ}
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

/-- The tensor of indicators is an indicator. -/
theorem kvec_single {U V : Type} [DecidableEq U] [DecidableEq V] (p : U) (q : V) :
    kvec (Pi.single p (1 : ℂ)) (Pi.single q 1) = Pi.single (p, q) 1 := by
  funext r
  by_cases h1 : r.1 = p <;> by_cases h2 : r.2 = q <;>
    simp [kvec, Pi.single_apply, h1, h2, Prod.ext_iff]

/-- Matrices agreeing on all product vectors are equal. -/
theorem mulVec_kvec_ext {U V W' : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {A B : Matrix W' (U × V) ℂ} (h : ∀ u v, A *ᵥ kvec u v = B *ᵥ kvec u v) : A = B := by
  apply mulVec_ext
  intro w
  have hw : w = ∑ p : U × V, w p • Pi.single p (1 : ℂ) := by
    funext r
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hw, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← kvec_single, h]

/-- The conjugate transpose of the entrywise conjugate is the transpose. -/
theorem conjTranspose_map_star (W' : Matrix X X ℂ) : (W'.map star)ᴴ = W'ᵀ := by
  ext i j; simp [Matrix.conjTranspose_apply]

/-- The entrywise conjugate of a unitary is unitary. -/
theorem map_star_unitary {W' : Matrix X X ℂ} (hW : W' ∈ unitaryGroup X ℂ) :
    (W'.map star)ᴴ * W'.map star = 1 ∧ W'.map star * (W'.map star)ᴴ = 1 := by
  have h1 : W'ᴴ * W' = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').mp hW
  have h2 : W' * W'ᴴ = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff).mp hW
  have hm : W'.map star = W'ᴴᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [conjTranspose_map_star, hm]
  constructor
  · have := congrArg Matrix.transpose h1
    rwa [Matrix.transpose_mul, Matrix.transpose_one] at this
  · have := congrArg Matrix.transpose h2
    rwa [Matrix.transpose_mul, Matrix.transpose_one] at this

end Vec

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {B : Codes.BlockReading D}
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {Hs : GradedHost D G}

namespace HostBlockChart

variable (K : HostBlockChart B Hs)

/-- The reduced coordinate change `X ↦ W α X (W β)ᴴ` of a block. -/
abbrev blockUnitary (W : ∀ α, Matrix (K.F α) (K.F α) ℂ) (α β : B.Pt) :
    Matrix (K.F α × K.F β) (K.F α × K.F β) ℂ :=
  W α ⊗ₖ (W β).map star

/-- The block unitary acts on vectorized blocks by conjugation. -/
theorem blockUnitary_mulVec (W : ∀ α, Matrix (K.F α) (K.F α) ℂ) (α β : B.Pt)
    (M : Matrix (K.F α) (K.F β) ℂ) :
    K.blockUnitary W α β *ᵥ vecR M = vecR (W α * M * (W β)ᴴ) := by
  rw [kronecker_mulVec_vecR]
  congr 2

/-- The adjoint block unitary acts on vectorized blocks by the inverse conjugation. -/
theorem blockUnitary_adj_mulVec (W : ∀ α, Matrix (K.F α) (K.F α) ℂ) (α β : B.Pt)
    (M : Matrix (K.F α) (K.F β) ℂ) :
    (K.blockUnitary W α β)ᴴ *ᵥ vecR M = vecR ((W α)ᴴ * M * W β) := by
  rw [conjTranspose_kronecker, conjTranspose_map_star, kronecker_mulVec_vecR, Matrix.transpose_transpose]

/-- For unitary `W`, the block unitary is an isometry. -/
theorem blockUnitary_iso (W : ∀ α, Matrix (K.F α) (K.F α) ℂ) (hW : ∀ α, W α ∈ unitaryGroup (K.F α) ℂ)
    (α β : B.Pt) : (K.blockUnitary W α β)ᴴ * K.blockUnitary W α β = 1 := by
  have h1 : (W α)ᴴ * W α = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').mp (hW α)
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, h1, (map_star_unitary (hW β)).1, one_kronecker_one]

/-- For unitary `W`, the block unitary is a coisometry. -/
theorem blockUnitary_coiso (W : ∀ α, Matrix (K.F α) (K.F α) ℂ)
    (hW : ∀ α, W α ∈ unitaryGroup (K.F α) ℂ) (α β : B.Pt) :
    K.blockUnitary W α β * (K.blockUnitary W α β)ᴴ = 1 := by
  have h2 : W α * (W α)ᴴ = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff).mp (hW α)
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, h2, (map_star_unitary (hW β)).2, one_kronecker_one]

/-- **The contraction of the reduced blocks is invariant under the coordinate changes.** -/
theorem contrMat_conj (W : ∀ α, Matrix (K.F α) (K.F α) ℂ) (hW : ∀ α, W α ∈ unitaryGroup (K.F α) ℂ)
    (α γ β : B.Pt) :
    (K.blockUnitary W α β)ᴴ * contrMat K.F α γ β * (K.blockUnitary W α γ ⊗ₖ K.blockUnitary W γ β) =
      contrMat K.F α γ β := by
  have h1 : (W γ)ᴴ * W γ = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').mp (hW γ)
  apply mulVec_kvec_ext
  intro u v
  rw [← vecR_unvecR u, ← vecR_unvecR v]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kronecker_mulVec_kvec, K.blockUnitary_mulVec,
    K.blockUnitary_mulVec, contrMat_mulVec_vecR, K.blockUnitary_adj_mulVec, contrMat_mulVec_vecR]
  congr 1
  calc (W α)ᴴ * (W α * unvecR u * (W γ)ᴴ * (W γ * unvecR v * (W β)ᴴ)) * W β
      = ((W α)ᴴ * W α) * unvecR u * ((W γ)ᴴ * W γ) * unvecR v * ((W β)ᴴ * W β) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        have hα : (W α)ᴴ * W α = 1 := by
          rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').mp (hW α)
        have hβ : (W β)ᴴ * W β = 1 := by
          rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').mp (hW β)
        rw [hα, h1, hβ, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]

/-- For unitary `W`, the adjoint block unitary fixes the identity column. -/
theorem oneColumn_conj (W : ∀ α, Matrix (K.F α) (K.F α) ℂ) (hW : ∀ α, W α ∈ unitaryGroup (K.F α) ℂ)
    (α : B.Pt) : (K.blockUnitary W α α)ᴴ * (oneColumn : Matrix (K.F α × K.F α) Unit ℂ) = oneColumn := by
  have hα : (W α)ᴴ * W α = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').mp (hW α)
  have e : (oneColumn : Matrix (K.F α × K.F α) Unit ℂ) =
      Matrix.of fun y (_ : Unit) => vecR (1 : Matrix (K.F α) (K.F α) ℂ) y := by
    ext q u; simp [oneColumn, vecR, Matrix.one_apply]
  rw [e]
  ext p u
  rw [mul_column_apply, K.blockUnitary_adj_mulVec, Matrix.mul_one, hα]
  rfl

/-- **The chart re-chosen fibre by fibre** by unitaries `W α`. -/
def conj (W : ∀ α, Matrix (K.F α) (K.F α) ℂ) (hW : ∀ α, W α ∈ unitaryGroup (K.F α) ℂ) :
    HostBlockChart B Hs where
  d := K.d
  F := K.F
  V α β := K.V α β * K.blockUnitary W α β
  V_iso α β := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (K.V α β)ᴴ, K.V_iso, Matrix.one_mul,
      K.blockUnitary_iso W hW]
  V_coiso α β := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (K.blockUnitary W α β),
      K.blockUnitary_coiso W hW, Matrix.one_mul, K.V_coiso]
  w := K.w
  w_ne := K.w_ne
  ρ := K.ρ
  ρ_pos := K.ρ_pos
  w_norm := K.w_norm
  chart_mul α γ β := by
    rw [conjTranspose_mul, mul_kronecker_mul]
    calc (K.blockUnitary W α β)ᴴ * (K.V α β)ᴴ * (B.read Hs.mul α β * B.cmp Hs.H Hs.H α γ β) *
          ((K.V α γ ⊗ₖ K.V γ β) * (K.blockUnitary W α γ ⊗ₖ K.blockUnitary W γ β))
        = (K.blockUnitary W α β)ᴴ * ((K.V α β)ᴴ * (B.read Hs.mul α β * B.cmp Hs.H Hs.H α γ β) *
            (K.V α γ ⊗ₖ K.V γ β)) * (K.blockUnitary W α γ ⊗ₖ K.blockUnitary W γ β) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [K.chart_mul, Matrix.mul_smul, Matrix.smul_mul, K.contrMat_conj W hW]
  ν₁ := K.ν₁
  ν₁_ne := K.ν₁_ne
  chart_one α := by
    have e : (K.blockUnitary W α α)ᴴ * (K.V α α)ᴴ * B.read Hs.unit α α * unitColumn B α =
        (K.blockUnitary W α α)ᴴ * ((K.V α α)ᴴ * B.read Hs.unit α α * unitColumn B α) := by
      simp only [Matrix.mul_assoc]
    rw [conjTranspose_mul, e, K.chart_one, Matrix.mul_smul, K.oneColumn_conj W hW]

/-! ### The parity of the host read in the reduced blocks -/

variable {ε : Hs.H ⟶ Hs.H}

/-- The parity read in the reduced block `(α, β)`. -/
def parityBlock (ε : Hs.H ⟶ Hs.H) (α β : B.Pt) : Matrix (K.F α × K.F β) (K.F α × K.F β) ℂ :=
  (K.V α β)ᴴ * B.read ε α β * K.V α β

/-- The parity on the rectangular matrices of a reduced block. -/
def parityMap (ε : Hs.H ⟶ Hs.H) (α β : B.Pt) : Matrix (K.F α) (K.F β) ℂ →ₗ[ℂ] Matrix (K.F α) (K.F β) ℂ where
  toFun M := unvecR (K.parityBlock ε α β *ᵥ vecR M)
  map_add' M N := by
    have e : vecR (M + N) = vecR M + vecR N := rfl
    ext a b
    simp only [unvecR, Matrix.of_apply, Matrix.add_apply, e, Matrix.mulVec_add, Pi.add_apply]
  map_smul' c M := by
    have e : vecR (c • M) = c • vecR M := rfl
    ext a b
    simp only [unvecR, Matrix.of_apply, Matrix.smul_apply, e, Matrix.mulVec_smul, Pi.smul_apply,
      RingHom.id_apply]

end HostBlockChart

end SymPlGH.Evaluation.Odd.Fine
