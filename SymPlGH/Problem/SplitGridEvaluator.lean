module

public import SymPlGH.Problem.SplitPoweredTables
public import SymPlGH.Problem.Ising.IsingSheetForwardProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedReduction

/-!
# Exact evaluation of an unmarked Ising grid on two shores

The ordinary plane copy has one vertex for every vertex on either
shore, including isolates. Summing over its independent two-state
layers therefore evaluates the two-shore grid with the same edges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.IsingGrid

open PlanarCounting.Statement SymPlGH.GHStatement PlanarHom.Complexity
open scoped BigOperators

/-- The unmarked two-shore sum with one common grid colour type. -/
def value {K : Type} [CommSemiring K] {layers : ℕ} (ρ : Fin layers → K)
    (input : PlaneInput) : K :=
  edgeTableValue input.val (Classical.choose input.property)
    (fun _ => kernel ρ)

/-- The grid value is a layered Ising sum with unit vertex weights. -/
theorem value_eq_layeredIsingSum {layers : ℕ} (F : ExactFieldPresentation)
    (ρ : Fin layers → F.K) (input : PlaneInput) :
    value ρ input =
      layeredIsingSum F
        (input.toOrdinaryInput.val.toGraph (Classical.choose input.toOrdinaryInput.property))
        ρ (fun _ => 1) (fun _ _ => false) := by
  let g := input.val
  let h : g.Valid := Classical.choose input.property
  let ordinary := input.toOrdinaryInput.val.toGraph (Classical.choose input.toOrdinaryInput.property)
  let assignment :
      (Fin input.toOrdinaryInput.val.vertices → Fin layers → Fin 2) ≃
        ((Fin g.leftVertices → Fin layers → Fin 2) ×
          (Fin g.rightVertices → Fin layers → Fin 2)) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let weight (pair : (Fin g.leftVertices → Fin layers → Fin 2) ×
      (Fin g.rightVertices → Fin layers → Fin 2)) :=
    ∏ e : Fin g.edges.length,
      kernel ρ (pair.1 ⟨(g.edges.get e).1, (h e).1⟩)
        (pair.2 ⟨(g.edges.get e).2, (h e).2⟩)
  let ordinaryWeight (σ : Fin input.toOrdinaryInput.val.vertices → Fin layers → Fin 2) :=
    ∏ e : Fin input.toOrdinaryInput.val.edges.length, kernel ρ (σ (ordinary.src e)) (σ (ordinary.dst e))
  calc
    _ = ∑ pair, weight pair := by
      rw [Fintype.sum_prod_type weight]
      simp only [value, edgeTableValue, weightedEdgeTableValue, weight, Finset.prod_const_one, mul_one]
      rfl
    _ = ∑ σ, ordinaryWeight σ := by
      symm
      refine Fintype.sum_equiv assignment ordinaryWeight weight (fun σ => ?_)
      refine Fintype.prod_equiv g.edgeEquiv.symm _ _ (fun e => ?_)
      obtain ⟨original, rfl⟩ := g.edgeEquiv.surjective e
      simp only [Equiv.symm_apply_apply]
      have hsrc : ordinary.src (g.edgeEquiv original) = (g.numberedGraph h).src original :=
        g.toOrdinaryCode_src h original
      have hdst : ordinary.dst (g.edgeEquiv original) = (g.numberedGraph h).dst original :=
        g.toOrdinaryCode_dst h original
      rw [hsrc, hdst]
      rfl
    _ = _ := by
      unfold layeredIsingSum
      apply Finset.sum_bij
        (fun (σ : Fin input.toOrdinaryInput.val.vertices → Fin layers → Fin 2) _ => σ)
      · intro _ _
        simp only [Finset.mem_univ]
      · intro _ _ _ _ same
        exact same
      · intro σ _
        exact ⟨σ, by simp only [Finset.mem_univ], rfl⟩
      · intro σ _
        simp only [ordinaryWeight, kernel, Bool.false_eq_true, ite_false, pow_zero,
          Finset.prod_const_one, mul_one, one_mul]
        apply Finset.prod_congr rfl
        intro edge _
        apply Finset.prod_congr rfl
        intro j _
        by_cases equal : σ (ordinary.src edge) j = σ (ordinary.dst edge) j
        · dsimp only [ordinary] at equal
          simp only [ordinary, ite_eq_left equal]
        · dsimp only [ordinary] at equal
          simp only [ordinary, ite_eq_right equal]

/-- The grid value is the Ising sheet scale. -/
theorem value_eq_scale {layers : ℕ} (F : ExactFieldPresentation)
    (ρ : Fin layers → F.K) (input : PlaneInput) :
    value ρ input = SymPlGH.IsingSheet.scale F ρ (fun _ => false) input.toOrdinaryInput := by
  rw [value_eq_layeredIsingSum F ρ input,
    layeredIsingSum_public_factor F input.toOrdinaryInput ρ (fun _ => 1) (fun _ _ => false)]
  simp only [Finset.prod_const_one, one_mul, SymPlGH.IsingSheet.scale,
    SymPlGH.IsingSheet.sites, Bool.false_and]

/-- The split grid value with fixed layer parameters is polynomial-time computable. -/
theorem fp_value {layers : ℕ} (F : ExactFieldPresentation) (ρ : Fin layers → F.K) :
    FP (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits) (numberFieldEncoding F.planarHomBasis)
      (value ρ) := by
  have hgraph : FP (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits) SymPlGH.GHStatement.publicInputBits
      PlaneInput.toOrdinaryInput := PlaneInput.toOrdinaryBitized_polytime
  exact (hgraph.comp (SymPlGH.IsingSheet.fp_scale F ρ (fun _ => false))).congr
    (fun input => (value_eq_scale F ρ input).symm)

/-- The split grid value commutes with ring homomorphisms. -/
theorem map_value {K L : Type} [CommSemiring K] [CommSemiring L] (f : K →+* L)
    {layers : ℕ} (ρ : Fin layers → K) (input : PlaneInput) :
    f (value ρ input) = value (f ∘ ρ) input := by
  classical
  simp only [value, edgeTableValue, weightedEdgeTableValue, kernel, map_sum, map_mul,
    map_prod, map_one, Function.comp_apply, apply_ite f]

/-- With positive layer parameters, the split grid value is positive. -/
theorem value_pos {layers : ℕ} (ρ : Fin layers → ℚ) (positive : ∀ j, 0 < ρ j)
    (input : PlaneInput) : 0 < value ρ input := by
  classical
  simp only [value, edgeTableValue, weightedEdgeTableValue, Finset.prod_const_one, mul_one]
  apply Finset.sum_pos
  · intro left _
    apply Finset.sum_pos
    · intro right _
      apply Finset.prod_pos
      intro edge _
      apply Finset.prod_pos
      intro j _
      split
      · exact zero_lt_one
      · exact positive j
    · exact Finset.univ_nonempty
  · exact Finset.univ_nonempty

end SymPlGH.TwoSorted.IsingGrid
