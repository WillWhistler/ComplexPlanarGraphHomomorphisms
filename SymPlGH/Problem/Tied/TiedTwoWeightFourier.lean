module

public import SymPlGH.Problem.Tied.TiedGridProductMaps
public import SymPlGH.Problem.Tied.TiedProductDiagonalClosure
public import PlanarHom.BooleanTensorSpectral

/-!
# Walsh transform of a tied two-entry tensor

The two exact eigenvalues on one bit are the sum and difference
of the same- and different-bit weights. Tensoring keeps that
weight pair at every axis of its group, even when a weight vanishes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open SymPlGH.Core SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube)
open PlanarHom.BooleanTensorSpectral (tensor tensor_mul tensor_scalar)
open scoped Classical Matrix BigOperators

variable {d : ℕ} {G K : Type} [Field K] [NeZero (2 : K)]

/-- The scalar and the equal/unequal table of each tie group. -/
def tiedTwoWeightMatrix (group : Fin d → G) (c : K) (w : G × Bool → K) : CubeMatrix d K :=
  Matrix.of fun x y => c * tiedBinaryWeight group w x y

/-- The Fourier transform of a tied two-weight matrix is diagonal with entries `c` times the
    product of the differences or sums of the two weights. -/
theorem binaryFourier_tiedTwoWeightMatrix (group : Fin d → G) (c : K) (w : G × Bool → K) :
    binaryFourier (tiedTwoWeightMatrix group c w) =
      Matrix.diagonal (fun x => c * ∏ i, if x i then w (group i,true) - w (group i,false)
        else w (group i,true) + w (group i,false)) := by
  let H : Matrix Bool Bool K := fun x y => if y then (if x then -1 else 1) else 1
  let W (i : Fin d) : Matrix Bool Bool K := fun x y => w (group i,decide (x = y))
  let b (i : Fin d) (x : Bool) : K :=
    if x then w (group i,true) - w (group i,false) else w (group i,true) + w (group i,false)
  let Q (i : Fin d) := Matrix.diagonal (b i)
  let eig (x : Cube d) := ∏ i, b i (x i)
  have walsh : cubeWalsh (K := K) d = tensor (fun _ : Fin d => H) := rfl
  have matrix : tiedTwoWeightMatrix group c w = c • tensor W := rfl
  have single (i : Fin d) : H * W i * H = (2 : K) • Q i := by
    apply Matrix.ext
    intro x y
    change (∑ v : Bool, (∑ u : Bool, H x u * W i u v) * H v y) =
      (2 : K) * Matrix.diagonal (b i) x y
    simp only [Fintype.sum_bool]
    cases x <;> cases y <;> simp [H,W,b] <;> ring
  have split : tensor Q = Matrix.diagonal eig := by
    ext x y
    by_cases same : x = y
    · subst y
      simp only [tensor,Q,eig,Matrix.diagonal_apply_eq]
    · obtain ⟨i,unequal⟩ := Function.ne_iff.mp same
      rw [Matrix.diagonal_apply_ne _ same]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ unequal)
  have scalar : (∏ _ : Fin d, (2 : K)) = (2 : K)^d := by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have live : (2 : K)^d ≠ 0 := pow_ne_zero _ (NeZero.ne (2 : K))
  have cancel : ((2 : K)^d)⁻¹ • ((2 : K)^d • tensor Q) = tensor Q := by
    rw [smul_smul,inv_mul_cancel₀ live,one_smul]
  rw [binaryFourier,walsh,matrix,Matrix.mul_smul,Matrix.smul_mul,tensor_mul,tensor_mul,
    show (fun i => H * W i * H) = (fun i => (2 : K) • Q i) from funext single,
    tensor_scalar,scalar,smul_comm ((2 : K)^d)⁻¹ c,cancel,split]
  ext x y
  by_cases same : x = y
  · subst y
    simp only [Matrix.smul_apply,Matrix.diagonal_apply_eq,smul_eq_mul,eig,b]
  · simp only [Matrix.smul_apply,Matrix.diagonal_apply_ne _ same,smul_zero]

/-- The Fourier transform of a tied two-weight matrix is a tied product diagonal. -/
theorem isTiedProductDiagonal_binaryFourier_tiedTwoWeightMatrix
    (group : Fin d → G) (c : K) (w : G × Bool → K) :
    IsTiedProductDiagonal group (binaryFourier (tiedTwoWeightMatrix group c w)) :=
  ⟨c,fun g x => if x then w (g,true) - w (g,false) else w (g,true) + w (g,false),
    binaryFourier_tiedTwoWeightMatrix group c w⟩

/-- The inverse transform of any tied product diagonal has
two entries per tie in the same physical bit coordinates. -/
theorem exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier
    (group : Fin d → G) (A : CubeMatrix d K) (member : IsTiedProductDiagonal group (binaryFourier A)) :
    ∃ (c : K) (w : G × Bool → K), A = tiedTwoWeightMatrix group c w := by
  obtain ⟨c,v,diag⟩ := member
  let w (p : G × Bool) : K := if p.2 then (v p.1 false + v p.1 true) / 2
    else (v p.1 false - v p.1 true) / 2
  have weights (g : G) (b : Bool) :
      (if b then w (g,true) - w (g,false) else w (g,true) + w (g,false)) = v g b := by
    cases b <;> simp only [w, Bool.false_eq_true, ↓reduceIte] <;>
      field_simp [NeZero.ne (2 : K)] <;> ring
  refine ⟨c,w,?_⟩
  apply (Function.LeftInverse.injective (f := binaryFourier) (g := binaryFourier) binaryFourier_involution)
  rw [diag,binaryFourier_tiedTwoWeightMatrix]
  simp only [weights]

end SymPlGH.IsingProbes
