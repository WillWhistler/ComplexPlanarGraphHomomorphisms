module

public import SymPlGH.Problem.GridActualClosureOperations

/-!
# Independent positive Ising parameters in the actual grid closure

A strict positive actual probe supplies a nowhere-zero logarithmic
parameter. The component identities are then determined by the
whole positive parameter space, with one freely chosen parameter
for each tie.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Boolean (Cube tensor)
open SymPlGH
open scoped Classical Matrix

variable {d n : ℕ}

/-- For a strict actual grid probe there is a grouping of coordinates, constant on equal `ρ`, such
    that a positive tensor lies in the polynomial closure exactly when it is constant on each
    group. -/
theorem exists_ties_for_strictActualGridProbe
    (F : ExactFieldPresentation) (Y : Fin n → Matrix (Cube d) (Cube d) F.K)
    (R : Matrix (Cube d) (Cube d) F.K) (actual : PlanarBinaryGraphValue (Set.range Y) R)
    (c : ℝ) (scalePositive : 0 < c) (ρ : Fin d → ℝ)
    (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (read : ∀ x y, F.complexEmbedding (R x y) = (c * tensor ρ x y : ℝ)) :
    ∃ (a : ℕ) (group : Fin d → Fin a),
      (∀ i j, group i = group j → ρ i = ρ j) ∧
      ∀ r : Fin d → ℝ, (∀ i, 0 < r i) →
        ((fun p : Cube d × Cube d => (tensor r p.1 p.2 : ℂ)) ∈
          polynomialClosure (embeddedGridActualCoordinates F Y) ↔
        ∀ i j, group i = group j → r i = r j) := by
  let S := embeddedGridActualCoordinates F Y
  have rActual : (fun p : Cube d × Cube d => F.complexEmbedding (R p.1 p.2)) ∈ S :=
    ⟨fun p => R p.1 p.2,⟨⟨R,actual⟩,rfl⟩,rfl⟩
  have readLog (r : Fin d → ℝ) (positive : ∀ j, 0 < r j) :
      expIsingTable (fun j => Real.log (r j)) =
        fun p : Cube d × Cube d => (tensor r p.1 p.2 : ℂ) := by
    have recovery : Real.exp ∘ (fun j => Real.log (r j)) = r := by
      funext j
      exact Real.exp_log (positive j)
    funext p
    rw [expIsingTable,recovery]
  have uMem : expIsingTable (fun j => Real.log (ρ j)) ∈ polynomialClosure S := by
    have normalized := scaled_mem_gridActualClosure F Y (subset_polynomialClosure S rActual) (c : ℂ)⁻¹
    rw [readLog ρ (fun j => (strict j).1)]
    have factor (p : Cube d × Cube d) :
        (c : ℂ)⁻¹ * F.complexEmbedding (R p.1 p.2) = (tensor ρ p.1 p.2 : ℂ) := by
      rw [read,Complex.ofReal_mul,← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr scalePositive.ne'),one_mul]
    simpa only [factor] using normalized
  obtain ⟨a,group,tied⟩ := exists_ties_for_expIsingClosure_core S
    (subset_polynomialClosure S (constOne_mem_embeddedGridActualCoordinates F Y))
    (fun _ hA _ hB => mul_mem_gridActualClosure F Y hA hB)
    (fun _ hA _ hB => series_mem_gridActualClosure F Y hA hB)
    (fun _ hA c _ => scaled_mem_gridActualClosure F Y hA c)
    (fun j => Real.log (ρ j)) uMem (fun j => (Real.log_neg (strict j).1 (strict j).2).ne)
  refine ⟨a,group,fun i j eq => ?_,fun r positive => ?_⟩
  · have h := (tied _).mp uMem i j eq
    exact (Real.exp_log (strict i).1).symm.trans
      ((congrArg Real.exp h).trans (Real.exp_log (strict j).1))
  · rw [← readLog r positive,tied]
    constructor
    · intro h i j eq
      exact (Real.exp_log (positive i)).symm.trans
        ((congrArg Real.exp (h i j eq)).trans (Real.exp_log (positive j)))
    · exact fun h i j eq => congrArg Real.log (h i j eq)

end SymPlGH.TwoSorted
