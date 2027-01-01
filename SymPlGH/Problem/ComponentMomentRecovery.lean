module

public import Mathlib.LinearAlgebra.Lagrange
public import PlanarHom.LagrangeRecoveryListSemantics
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Data.Multiset.Fintype

/-!
# Recovery from fixed component probe moments

The Lagrange basis on each probe coordinate is one at the target
value and zero at the other distinct values. Their product reads
the target profile class. Its positive cardinality divides out the
contribution of equal profiles.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open scoped BigOperators Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Field K]

/-- Every probe is used between zero and the number of components
times. The empty set of probes has one sampling index. -/
abbrev ComponentMomentGrid (I J : Type) [Fintype I] :=
  J → Fin (Fintype.card I + 1)

/-- The unnormalized answer at one fixed tuple of probe counts. -/
def componentProbeMoment (y : I → J → K) (z : I → K) (t : ComponentMomentGrid I J) : K :=
  ∑ i, z i * ∏ j, (y i j) ^ (t j).val

def coordinateNodes (y : I → J → K) (j : J) : Finset K :=
  Finset.univ.image (fun i => y i j)

omit [Fintype J] [Field K] in
private theorem coordinate_mem (y : I → J → K) (i : I) (j : J) :
    y i j ∈ coordinateNodes y j :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

def coordinateIndicator (y : I → J → K) (i₀ : I) (j : J) : Polynomial K :=
  Lagrange.basis (coordinateNodes y j) id (y i₀ j)

omit [Fintype J] in
private theorem coordinateIndicator_degree_le (y : I → J → K) (i₀ : I) (j : J) :
    (coordinateIndicator y i₀ j).natDegree ≤ Fintype.card I := by
  rw [coordinateIndicator, Lagrange.natDegree_basis (v := id) (fun _ _ _ _ same => same) (coordinate_mem y i₀ j)]
  have bound : (coordinateNodes y j).card ≤ Fintype.card I := by
    simpa [coordinateNodes] using (Finset.card_image_le (s := (Finset.univ : Finset I)) (f := fun i => y i j))
  exact (Nat.sub_le _ _).trans bound

omit [Fintype J] in
private theorem coordinateIndicator_eval (y : I → J → K) (i₀ i : I) (j : J) :
    (coordinateIndicator y i₀ j).eval (y i j) =
      ∑ b : Fin (Fintype.card I + 1), (coordinateIndicator y i₀ j).coeff b.val * (y i j) ^ b.val := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (coordinateIndicator_degree_le y i₀ j))]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

def productCoefficient (y : I → J → K) (i₀ : I) (t : ComponentMomentGrid I J) : K :=
  ∏ j, (coordinateIndicator y i₀ j).coeff (t j).val

private theorem productCoefficient_indicator (y : I → J → K) (i₀ i : I) :
    (∑ t : ComponentMomentGrid I J, productCoefficient y i₀ t * ∏ j, (y i j) ^ (t j).val) =
      if y i = y i₀ then 1 else 0 := by
  calc
    _ = ∑ t : ComponentMomentGrid I J, ∏ j,
        (coordinateIndicator y i₀ j).coeff (t j).val * (y i j) ^ (t j).val := by
      simp only [productCoefficient, Finset.prod_mul_distrib]
    _ = ∏ j, ∑ b : Fin (Fintype.card I + 1),
        (coordinateIndicator y i₀ j).coeff b.val * (y i j) ^ b.val := by
      exact (Fintype.prod_sum (fun (j : J) (b : Fin (Fintype.card I + 1)) =>
        (coordinateIndicator y i₀ j).coeff b.val * (y i j) ^ b.val)).symm
    _ = _ := by
      simp_rw [← coordinateIndicator_eval]
      by_cases same : y i = y i₀
      · rw [ite_eq_left same]
        apply Finset.prod_eq_one
        intro j _
        rw [show y i j = y i₀ j from congrFun same j]
        exact Lagrange.eval_basis_self (v := id) (fun _ _ _ _ eq => eq) (coordinate_mem y i₀ j)
      · rw [ite_eq_right same]
        obtain ⟨j, differs⟩ : ∃ j, y i j ≠ y i₀ j := by
          contrapose! same
          exact funext same
        exact Finset.prod_eq_zero (Finset.mem_univ j)
          (Lagrange.eval_basis_of_ne (v := id) differs.symm (coordinate_mem y i j))

def targetProfile (y : I → J → K) (i₀ : I) : Finset I :=
  Finset.univ.filter (fun i => y i = y i₀)

/-- The fixed coefficient of an ordered moment answer. Each probe
basis polynomial has degree at most `Fintype.card I`, and the inverse
cardinality averages the target class. -/
def componentMomentCoefficient (y : I → J → K) (i₀ : I) (t : ComponentMomentGrid I J) : K :=
  ((targetProfile y i₀).card : K)⁻¹ * productCoefficient y i₀ t

/-- The fixed grid recovers the named component when all components
in its probe class have the same coefficient. -/
theorem componentMomentCoefficient_recovers [CharZero K]
    (y : I → J → K) (i₀ : I) (z : I → K) (constant : ∀ i, y i = y i₀ → z i = z i₀) :
    (∑ t : ComponentMomentGrid I J, componentMomentCoefficient y i₀ t * componentProbeMoment y z t) = z i₀ := by
  let count : K := (targetProfile y i₀).card
  have positive : 0 < (targetProfile y i₀).card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have countNonzero : count ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  calc
    _ = count⁻¹ * ∑ t : ComponentMomentGrid I J, productCoefficient y i₀ t * componentProbeMoment y z t := by
      simp only [Finset.mul_sum, componentMomentCoefficient, count, mul_assoc]
    _ = count⁻¹ * ∑ i : I, z i *
        ∑ t : ComponentMomentGrid I J, productCoefficient y i₀ t * ∏ j, (y i j) ^ (t j).val := by
      apply congrArg (fun x => count⁻¹ * x)
      simp only [componentProbeMoment, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = count⁻¹ * ∑ i : I, if y i = y i₀ then z i else 0 := by
      apply congrArg (fun x => count⁻¹ * x)
      apply Finset.sum_congr rfl
      intro i _
      rw [productCoefficient_indicator y i₀ i]
      split <;> simp
    _ = count⁻¹ * (count * z i₀) := by
      apply congrArg (fun x => count⁻¹ * x)
      rw [← Finset.sum_filter]
      change (∑ i ∈ targetProfile y i₀, z i) = _
      calc
        _ = ∑ _i ∈ targetProfile y i₀, z i₀ :=
          Finset.sum_congr rfl (fun i hi => constant i (Finset.mem_filter.mp hi).2)
        _ = _ := by simp [count, nsmul_eq_mul]
    _ = z i₀ := by rw [← mul_assoc, inv_mul_cancel₀ countNonzero, one_mul]

/-- Multiply the fixed ordered coefficient row by the oracle answers. -/
def componentMomentRecover {n : ℕ} (y : I → J → K) (i₀ : I)
    (order : Fin n ≃ ComponentMomentGrid I J) (answers : List K) : K :=
  (List.zipWith (· * ·) (List.ofFn (fun k => componentMomentCoefficient y i₀ (order k))) answers).sum

/-- The complete fixed ordered answer row recovers the named component. -/
theorem componentMomentRecover_ofFn [CharZero K] {n : ℕ}
    (y : I → J → K) (i₀ : I) (order : Fin n ≃ ComponentMomentGrid I J)
    (z : I → K) (constant : ∀ i, y i = y i₀ → z i = z i₀) :
    componentMomentRecover y i₀ order (List.ofFn fun k => componentProbeMoment y z (order k)) = z i₀ := by
  rw [componentMomentRecover, PlanarHom.LagrangeRecoveryListSemantics.zipWith_ofFn, List.sum_ofFn]
  exact (Fintype.sum_equiv order _ _ (fun _ => rfl)).trans (componentMomentCoefficient_recovers y i₀ z constant)

/-- The basis-encoded answer row uses the standard-TM2
in-field dot product with the literal fixed coefficient list. -/
theorem fp_componentMomentRecover [Algebra ℚ K] {dimension n : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (y : I → J → K) (i₀ : I)
    (order : Fin n ≃ ComponentMomentGrid I J) :
    FP (numberFieldEncoding basis).list (numberFieldEncoding basis) (componentMomentRecover y i₀ order) := by
  let e := numberFieldEncoding basis
  let coefficients := List.ofFn fun k => componentMomentCoefficient y i₀ (order k)
  exact ((fp_const e.list e.list coefficients).pair (fp_id e.list)).comp
    (PlanarHom.FieldDotProductMachines.fp_dot basis)

end SymPlGH.GHStatement
