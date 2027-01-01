module

public import SymPlGH.Evaluation.Odd.Fine.BalancedStates
public import SymPlGH.Evaluation.Odd.Chains.BalancedIso
public import SymPlGH.Evaluation.Odd.Chains.BalancedCoherence

/-!
# A state tensored with a bimodule, read through a balanced map

For a state `u : 𝟙 ⟶ N` of a bimodule over a reference with value `û` at the unit, and a balanced map `T` out of
`M ⊗ N` (resp. `N ⊗ M`) carrying the outer actions, the composite of the unitor, the state tensored with `M` and the
map `T E` out of the balanced product is `m ↦ T (m ⊗ û)` (`BimCat.mat_rightUnitor_whisker`), resp. `m ↦ T (û ⊗ m)`
(`BimCat.mat_leftUnitor_whisker`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix MulOpposite
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The value at the unit of a state, as a column. -/
def stateCol {N : BimCat F} (u : 𝟙_ (BimCat F) ⟶ N) : Matrix N.bim.ι Unit ℂ :=
  Matrix.of fun n _ => (mat u *ᵥ unitVec F) n

/-- The coordinates `m ↦ (m, ())`. -/
def unitRightCol (ι : Type) [DecidableEq ι] : Matrix (ι × Unit) ι ℂ :=
  Matrix.of fun p m => if p.1 = m then 1 else 0

/-- The coordinates `m ↦ ((), m)`. -/
def unitLeftCol (ι : Type) [DecidableEq ι] : Matrix (Unit × ι) ι ℂ :=
  Matrix.of fun p m => if p.2 = m then 1 else 0

/-- **The columns of a state**: the column `i` is the left action of the basis element `b_i` on the value. -/
theorem state_mat_apply {N : BimCat F} (u : 𝟙_ (BimCat F) ⟶ N) (n : N.bim.ι) (i : Fin F.k) :
    mat u n i = (N.bim.left (F.b i) * stateCol u) n () := by
  have h : mat u *ᵥ Pi.single i (1 : ℂ) = N.bim.left (F.b i) *ᵥ (mat u *ᵥ unitVec F) := by
    rw [← leftMat_b_unitVec i, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hc : mat u * F.leftMat (F.b i) = N.bim.left (F.b i) * mat u := u.left_comm (F.b i)
    rw [hc]
  have e := congrFun h n
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e
  rw [e, Matrix.mul_apply]
  rfl

/-- The value of a state is balanced: `û · b = b · û`. -/
theorem stateCol_balanced {N : BimCat F} (u : 𝟙_ (BimCat F) ⟶ N) (b : K) :
    N.bim.right (op b) * stateCol u = N.bim.left b * stateCol u := by
  have h := state_unitVec_balanced u b
  ext n x
  have e := congrFun h n
  simpa [stateCol, Matrix.mul_apply, Matrix.mulVec, dotProduct] using e

variable {M N P : BimCat F}

/-- **A state tensored on the right of `M`, through a balanced map**: `m ↦ T (m ⊗ û)`. -/
theorem mat_rightUnitor_whisker (u : 𝟙_ (BimCat F) ⟶ N) (T : Matrix P.bim.ι (M.bim.ι × N.bim.ι) ℂ)
    (hb : ∀ a, T * (M.bim.right (op a) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) =
      T * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.left a))
    (φ : tensorObj M N ⟶ P) (hφ : mat φ = T * (bc M N).E) :
    mat ((ρ_ M).inv ≫ (M ◁ u) ≫ φ) =
      T * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ stateCol u) * unitRightCol M.bim.ι := by
  have hTP : T * M.bim.balancing N.bim F.toSeparability = T :=
    M.bim.mul_balancing_of_balanced N.bim F.toSeparability T hb
  have e1 : mat ((ρ_ M).inv ≫ (M ◁ u) ≫ φ) =
      T * (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ mat u) * (actR M)ᴴ) := by
    rw [mat_comp, mat_comp, hφ]
    change T * (bc M N).E * ((bc M N).Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ mat u) * (bc M (unitObj F)).E) *
      (actR M * (bc M (unitObj F)).E)ᴴ = _
    rw [conjTranspose_mul]
    have hR : (bc M (unitObj F)).E * (bc M (unitObj F)).Eᴴ * (actR M)ᴴ = (actR M)ᴴ := by
      rw [(bc M (unitObj F)).range, ← actR_adj_mul, Matrix.mul_assoc, actR_mul_adj, Matrix.mul_one]
    calc T * (bc M N).E * ((bc M N).Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ mat u) * (bc M (unitObj F)).E) *
          ((bc M (unitObj F)).Eᴴ * (actR M)ᴴ)
        = T * ((bc M N).E * (bc M N).Eᴴ) * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ mat u) *
            ((bc M (unitObj F)).E * (bc M (unitObj F)).Eᴴ * (actR M)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR, (bc M N).range, hTP, Matrix.mul_assoc]
  have e2 : ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ mat u) * (actR M)ᴴ =
      ∑ i, (M.bim.right (op (F.b i)) ⊗ₖ N.bim.left (F.b i)) *
        (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ stateCol u) * unitRightCol M.bim.ι) := by
    ext ⟨m, n⟩ m'
    simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      conjTranspose_apply, actR, Matrix.of_apply, unitRightCol, stateCol, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Fintype.univ_punit, Finset.sum_singleton]
    rw [Finset.sum_eq_single m (fun b _ hb => Finset.sum_eq_zero fun _ _ => ite_eq_right (Ne.symm hb)) (by simp)]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single m' (fun b _ hb => Finset.sum_eq_zero fun _ _ => ite_eq_right hb) (by simp)]
    simp only [ite_true]
    have hs : star (M.bim.right (op (F.b i)) m' m) = M.bim.right (op (F.b i)) m m' := by
      have := congrFun (congrFun (right_b_adj M i) m) m'
      rw [conjTranspose_apply] at this
      exact this
    rw [state_mat_apply u n i, hs, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n' _ => ?_
    simp only [stateCol, Matrix.of_apply]
    ring
  have e3 : ∀ i, T * (M.bim.right (op (F.b i)) ⊗ₖ N.bim.left (F.b i)) =
      T * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (N.bim.left (F.b i) * N.bim.left (F.b i))) := by
    intro i
    have split : M.bim.right (op (F.b i)) ⊗ₖ N.bim.left (F.b i) =
        (M.bim.right (op (F.b i)) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) *
          ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.left (F.b i)) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [split, ← Matrix.mul_assoc, hb, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  have e4 : ∑ i, N.bim.left (F.b i) * N.bim.left (F.b i) = 1 := by
    simp only [← map_mul, ← map_sum, F.sum_sq, map_one]
  have e5 : ∑ i, (1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (N.bim.left (F.b i) * N.bim.left (F.b i)) =
      (1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ) := by
    rw [← e4]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
  rw [e1, e2, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc, e3]
  rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, e5, one_kronecker_one, Matrix.mul_one]

/-- **A state tensored on the left of `M`, through a balanced map**: `m ↦ T (û ⊗ m)`. -/
theorem mat_leftUnitor_whisker (u : 𝟙_ (BimCat F) ⟶ N) (T : Matrix P.bim.ι (N.bim.ι × M.bim.ι) ℂ)
    (hb : ∀ a, T * (N.bim.right (op a) ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) =
      T * ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ M.bim.left a))
    (φ : tensorObj N M ⟶ P) (hφ : mat φ = T * (bc N M).E) :
    mat ((λ_ M).inv ≫ (u ▷ M) ≫ φ) =
      T * (stateCol u ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * unitLeftCol M.bim.ι := by
  have hTP : T * N.bim.balancing M.bim F.toSeparability = T :=
    N.bim.mul_balancing_of_balanced M.bim F.toSeparability T hb
  have e1 : mat ((λ_ M).inv ≫ (u ▷ M) ≫ φ) =
      T * ((mat u ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * (actL M)ᴴ) := by
    rw [mat_comp, mat_comp, hφ]
    change T * (bc N M).E * ((bc N M).Eᴴ * (mat u ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * (bc (unitObj F) M).E) *
      (actL M * (bc (unitObj F) M).E)ᴴ = _
    rw [conjTranspose_mul]
    have hR : (bc (unitObj F) M).E * (bc (unitObj F) M).Eᴴ * (actL M)ᴴ = (actL M)ᴴ := by
      rw [(bc (unitObj F) M).range, ← actL_adj_mul, Matrix.mul_assoc, actL_mul_adj, Matrix.mul_one]
    calc T * (bc N M).E * ((bc N M).Eᴴ * (mat u ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * (bc (unitObj F) M).E) *
          ((bc (unitObj F) M).Eᴴ * (actL M)ᴴ)
        = T * ((bc N M).E * (bc N M).Eᴴ) * (mat u ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) *
            ((bc (unitObj F) M).E * (bc (unitObj F) M).Eᴴ * (actL M)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR, (bc N M).range, hTP, Matrix.mul_assoc]
  have e2 : (mat u ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * (actL M)ᴴ =
      ∑ i, (N.bim.left (F.b i) ⊗ₖ M.bim.left (F.b i)) *
        ((stateCol u ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * unitLeftCol M.bim.ι) := by
    ext ⟨n, m⟩ m'
    simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      conjTranspose_apply, actL, Matrix.of_apply, unitLeftCol, ite_mul, zero_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Fintype.univ_punit, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single m (fun b _ hb => ite_eq_right (Ne.symm hb)) (by simp)]
    simp only [ite_true]
    have hs : star (M.bim.left (F.b i) m' m) = M.bim.left (F.b i) m m' := by
      have := congrFun (congrFun (left_b_adj M i) m) m'
      rw [conjTranspose_apply] at this
      exact this
    rw [state_mat_apply u n i, hs, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n' _ => ?_
    ring
  have e3 : ∀ i, T * (N.bim.left (F.b i) ⊗ₖ M.bim.left (F.b i)) * (stateCol u ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) =
      T * ((N.bim.left (F.b i) * N.bim.left (F.b i) * stateCol u) ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) := by
    intro i
    have split : N.bim.left (F.b i) ⊗ₖ M.bim.left (F.b i) =
        ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ M.bim.left (F.b i)) *
          (N.bim.left (F.b i) ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hc : N.bim.right (op (F.b i)) * (N.bim.left (F.b i) * stateCol u) =
        N.bim.left (F.b i) * N.bim.left (F.b i) * stateCol u := by
      rw [← Matrix.mul_assoc, ← N.bim.commute, Matrix.mul_assoc, stateCol_balanced, Matrix.mul_assoc]
    rw [split, ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hc]
  have e4 : ∑ i, N.bim.left (F.b i) * N.bim.left (F.b i) = 1 := by
    simp only [← map_mul, ← map_sum, F.sum_sq, map_one]
  have e5 : ∑ i, (N.bim.left (F.b i) * N.bim.left (F.b i) * stateCol u) ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ) =
      stateCol u ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ) := by
    have h : ∑ i, N.bim.left (F.b i) * N.bim.left (F.b i) * stateCol u = stateCol u := by
      rw [← Matrix.sum_mul, e4, Matrix.one_mul]
    conv_rhs => rw [← h]
    ext ⟨a, b⟩ ⟨x, b'⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  rw [e1, e2, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc, e3]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, e5]

end SymPlGH.Evaluation.Odd.Chains.BimCat
