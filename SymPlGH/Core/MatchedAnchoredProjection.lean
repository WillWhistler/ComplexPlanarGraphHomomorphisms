module

public import SymPlGH.Core.Finite.FiniteAnchoredRangeTransport

/-!
# An anchored projection identified by its matched class columns

Finite rays give a tensor factor after transport. One nonzero
matching test for each class fixes every original class column.
The two transported projections have equal trace.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Matrix
open scoped Matrix Classical Kronecker ComplexOrder

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [DecidableEq X] [Nonempty X]

local notation "vec[" u "," v "]" => (fun z => u (Prod.fst z) * v (Prod.snd z))

omit [DecidableEq I] [DecidableEq J] [DecidableEq X] [Nonempty X] in
private theorem mulVec_tensored {A B C D : Type} [Fintype B] [Fintype D]
    (S : Matrix A B ℂ) (T : Matrix C D ℂ) (v : B → ℂ) (w : D → ℂ) :
    (S ⊗ₖ T) *ᵥ vec[v,w] = vec[S *ᵥ v,T *ᵥ w] := by
  funext ⟨i,j⟩
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun l k => S i k * v k * (T j l * w l))]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- A matched test for every isometric column identifies the
transported support with the same original class projection. -/
theorem anchoredProjection_commute_of_matchedColumns
    (h : Matrix (I × X) (X × I) ℂ) (iso : hᴴ * h = 1)
    (V : Matrix I J ℂ) (vIso : Vᴴ * V = 1)
    (η : I → ℂ) (live : η ≠ 0)
    (anchor : (V * Vᴴ) *ᵥ η = η)
    (flip : ∀ x : X → ℂ, h *ᵥ vec[x,η] = vec[η,x])
    (matchAt : ∀ j, ∃ w : X → ℂ, w ≠ 0 ∧
      h *ᵥ vec[w,V.col j] = vec[V.col j,w])
    (finite : (Set.range fun n : ℕ => projectiveRay ℂ ((anchoredProjectionMarginal h (V * Vᴴ))^(n+1))).Finite) :
    h * ((1 : Matrix X X ℂ) ⊗ₖ (V * Vᴴ)) =
      ((V * Vᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * h := by
  let P := V * Vᴴ
  let M := (1 : Matrix X X ℂ) ⊗ₖ P
  let E := P ⊗ₖ (1 : Matrix X X ℂ)
  let Z := h * M * hᴴ
  let T := anchoredProjectionMarginal h P
  have pAdj : Pᴴ = P := by simp [P,Matrix.conjTranspose_mul]
  have pSq : P * P = P := by
    change (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ
    rw [Matrix.mul_assoc V Vᴴ,← Matrix.mul_assoc Vᴴ V,vIso,Matrix.one_mul]
  have eqTensor : Z = T ⊗ₖ (1 : Matrix X X ℂ) :=
    anchoredProjection_eq_tensor h P iso pAdj pSq η η live anchor flip finite
  have fixes (j : J) : T *ᵥ V.col j = V.col j := by
    obtain ⟨w,nonzero,matched⟩ := matchAt j
    have pFix : P *ᵥ V.col j = V.col j := by
      rw [← Matrix.col_mul_eq_mulVec_col, Matrix.mul_assoc V Vᴴ V, vIso, Matrix.mul_one]
    have fixed : Z *ᵥ vec[V.col j,w] = vec[V.col j,w] := by
      rw [← matched]
      change (h * M * hᴴ) *ᵥ (h *ᵥ vec[w,V.col j]) = _
      rw [Matrix.mulVec_mulVec,Matrix.mul_assoc (h*M) hᴴ h,iso,Matrix.mul_one,
        ← Matrix.mulVec_mulVec, show M = _ from rfl, mulVec_tensored, Matrix.one_mulVec, pFix]
    rw [eqTensor, mulVec_tensored, Matrix.one_mulVec] at fixed
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nonzero
    funext u
    exact mul_right_cancel₀ hi (congrFun fixed (u,i))
  have tV : T * V = V := by
    ext i j
    exact congrFun (fixes j) i
  have contain : Z * E = E := by
    rw [eqTensor, show E = P ⊗ₖ (1 : Matrix X X ℂ) from rfl, ← Matrix.mul_kronecker_mul,
      show T * P = P from by rw [← Matrix.mul_assoc, tV], Matrix.one_mul]
  have zAdj : Zᴴ = Z := by
    simp only [Z,M, Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose,pAdj,Matrix.mul_assoc]
  have eAdj : Eᴴ = E := by simp [E, Matrix.conjTranspose_kronecker, pAdj]
  have reverse : E * Z = E := by
    simpa only [Matrix.conjTranspose_mul,zAdj,eAdj] using congrArg Matrix.conjTranspose contain
  have eSq : E * E = E := by dsimp only [E]; rw [← Matrix.mul_kronecker_mul,pSq,Matrix.one_mul]
  have zSq : Z * Z = Z := by
    dsimp only [Z]
    have mSq : M * M = M := by dsimp only [M]; rw [← Matrix.mul_kronecker_mul,pSq,Matrix.one_mul]
    calc
      _ = h * (M * (hᴴ * h) * M) * hᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso,Matrix.mul_one,mSq]
  have sameTrace : Z.trace = E.trace := by
    dsimp only [Z, M, E]
    rw [Matrix.trace_mul_comm _ hᴴ, ← Matrix.mul_assoc hᴴ h, iso, Matrix.one_mul]
    simp only [Matrix.trace_kronecker, mul_comm]
  have gram : (Z-E)ᴴ * (Z-E) = Z-E := by
    rw [Matrix.conjTranspose_sub,zAdj,eAdj,sub_mul,mul_sub,mul_sub,zSq,contain,
      reverse,eSq,sub_self,sub_zero]
  have positive : (Z-E).PosSemidef := gram ▸ Matrix.posSemidef_conjTranspose_mul_self _
  have zero : (Z-E).trace = 0 := by rw [Matrix.trace_sub,sameTrace,sub_self]
  have equal : Z = E := sub_eq_zero.mp (positive.trace_eq_zero_iff.mp zero)
  change h * M = E * h
  rw [← equal, show Z = h*M*hᴴ from rfl, Matrix.mul_assoc (h*M) hᴴ h, iso, Matrix.mul_one]

end SymPlGH
