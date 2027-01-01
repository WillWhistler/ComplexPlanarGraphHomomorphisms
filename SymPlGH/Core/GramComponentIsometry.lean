module

public import SymPlGH.Core.GramComponentWeightedProjector

/-!
# Orthonormal columns of the top Gram space

Each column is the gauge vector on one component, divided by
its norm. The columns give the top projection and a fixed-size
compression of a rectangular interaction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core.GramComponentRowSumChart

open scoped Classical Matrix

variable {X I : Type} [Fintype X] {H : Matrix X X ℂ} (C : GramComponentRowSumChart H I)

def radius (i : I) : ℂ := Real.sqrt (C.energy i)

private theorem radius_square (i : I) : C.radius i * C.radius i = (C.energy i : ℂ) := by
  change ((Real.sqrt (C.energy i) : ℝ) : ℂ) * ((Real.sqrt (C.energy i) : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (C.energy_pos i).le]

private theorem radius_star (i : I) : star (C.radius i) = C.radius i :=
  Complex.conj_ofReal _

/-- The physical normalized component vectors, in the component order. -/
def componentColumns : Matrix X I ℂ := fun x i =>
  if C.component x = i then C.gauge x / C.radius i else 0

private theorem columnProduct (x y : X) (i : I) :
    (C.gauge x / C.radius i) * star (C.gauge y / C.radius i) =
      C.gauge x * star (C.gauge y) / (C.energy i : ℂ) := by
  rw [star_div₀,C.radius_star,div_mul_div_comm,C.radius_square]

private theorem mem_component_fibre (x : X) (i : I) :
    x ∈ C.fibre i ↔ C.component x = i := by simp [fibre]

/-- The component columns form an isometry. -/
theorem componentColumns_isometry [DecidableEq I] : C.componentColumnsᴴ * C.componentColumns = 1 := by
  ext i j
  by_cases same : i = j
  · subst j
    rw [Matrix.one_apply_eq]
    change (∑ x : X, star (C.componentColumns x i) * C.componentColumns x i) = 1
    let S := C.fibre i
    let term (x : X) := star (C.componentColumns x i) * C.componentColumns x i
    have read (x : X) (member : x ∈ S) :
        term x = ((‖C.gauge x‖ ^ 2 : ℝ) : ℂ) / (C.energy i : ℂ) := by
      have same := (C.mem_component_fibre x i).mp member
      unfold term componentColumns
      rw [ite_eq_left same,mul_comm,C.columnProduct,Complex.star_def,Complex.mul_conj',Complex.ofReal_pow]
    have sumRead : (∑ x ∈ S, ((‖C.gauge x‖ ^ 2 : ℝ) : ℂ)) = (C.energy i : ℂ) :=
      (Complex.ofReal_sum _ _).symm
    change (∑ x : X, term x) = 1
    calc
      _ = ∑ x ∈ S, term x := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro x _ h
        have different : C.component x ≠ i :=
          fun eq => h ((C.mem_component_fibre x i).mpr eq)
        simp [term,componentColumns,different]
      _ = ∑ x ∈ S, ((‖C.gauge x‖ ^ 2 : ℝ) : ℂ) / (C.energy i : ℂ) := Finset.sum_congr rfl read
      _ = _ := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, sumRead,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (C.energy_pos i).ne')]
  · rw [Matrix.one_apply_ne same]
    change (∑ x : X, star (C.componentColumns x i) * C.componentColumns x j) = 0
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : C.component x = i
    · have different : C.component x ≠ j := h.trans_ne same
      simp [componentColumns,different]
    · simp [componentColumns,h]

/-- The component columns times their adjoint is the weighted top projection. -/
theorem componentColumns_projector [Fintype I] :
    C.componentColumns * C.componentColumnsᴴ = C.weightedTopProjection := by
  ext x y
  change (∑ i, C.componentColumns x i * star (C.componentColumns y i)) =
    if C.component y = C.component x then
      C.gauge x * star (C.gauge y) / (C.energy (C.component x) : ℂ) else 0
  by_cases same : C.component y = C.component x
  · rw [ite_eq_left same, Finset.sum_eq_single (C.component x)]
    · simp only [componentColumns, same, ite_true]
      exact C.columnProduct x y _
    · intro i _ different
      simp [componentColumns, Ne.symm different]
    · simp
  · rw [ite_eq_right same]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : C.component x = i
    · have different : C.component y ≠ i := fun e => same (e.trans h.symm)
      simp [componentColumns,different]
    · simp [componentColumns,h]

/-- The Gram matrix acts on the component columns by the cap. -/
theorem gram_mul_componentColumns : H * C.componentColumns = (C.cap : ℂ) • C.componentColumns := by
  ext x i
  let v : X → ℂ := fun y => C.componentColumns y i
  have eigen : H.mulVec v = (C.cap : ℂ) • v := by
    apply (C.atCap_iff v).mpr
    intro a b same
    by_cases h : C.component a = i
    · have k : C.component b = i := same.symm.trans h
      change (C.gauge a)⁻¹ * C.componentColumns a i =
        (C.gauge b)⁻¹ * C.componentColumns b i
      rw [componentColumns,ite_eq_left h,componentColumns,ite_eq_left k,← mul_div_assoc,
        ← mul_div_assoc,inv_mul_cancel₀ (C.gaugeLive a),inv_mul_cancel₀ (C.gaugeLive b)]
    · have k : C.component b ≠ i := fun t => h (same.trans t)
      simp [v,componentColumns,h,k]
  exact congrFun eigen x

end SymPlGH.Core.GramComponentRowSumChart
