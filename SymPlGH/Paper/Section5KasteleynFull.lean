module

public import PlanarHom.FKTIsingTractability
public import SymPlGH.Problem.Ising.IsingSpinSiteExpansion

/-!
# Theorem 5.5 in full

Theorem 5.5 (the Ising sum at coupling two; Kasteleyn, Fisher): for a planar graph `G` the sum
`I(G, ∅; 2)` is computable in time polynomial in `|V| + |E|`. The input is a planar graph,
written with a unary vertex count and its list of edges; the output is the rational number
`I(G, ∅; 2)`.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.FKTIsingMachines

open Complexity
open scoped BigOperators

/-- The multigraph of a planar input, read as a graph of the paper. -/
def paperGraph (g : {g : MixedCode // g.PlanarValid 1 0}) :
    PlanarCounting.Statement.MultiGraph (Fin g.val.vertices) (Fin g.val.edges.length) :=
  ⟨(g.val.toMultiGraph g.property.1).src, (g.val.toMultiGraph g.property.1).dst⟩

/-- On every graph the partition function of the Ising matrix `matrix κ` is the Ising sum
`I(G, ∅; κ)`. -/
theorem partition_matrix_eq_siteInsertedIsingSum {K : Type} [Field K] {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : PlanarHom.MultiGraph V E)
    (κ : K) :
    G.partition (matrix κ) (fun _ => 1) =
      SymPlGH.GHStatement.siteInsertedIsingSum
        (⟨G.src, G.dst⟩ : PlanarCounting.Statement.MultiGraph V E) (fun _ => κ) (fun _ => false) := by
  unfold PlanarHom.MultiGraph.partition PlanarHom.MultiGraph.assignmentWeight
    SymPlGH.GHStatement.siteInsertedIsingSum
  refine Eq.trans ?_ (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) finTwoEquiv.symm)
    (fun σ : V → Bool => (∏ _v : V, (1 : K)) * ∏ e : E, matrix κ (σ (G.src e)) (σ (G.dst e)))
    (fun a : V → Fin 2 => (∏ v : V, (SymPlGH.GHStatement.spinValue (a v) : K) ^
      (if (fun _ : V => false) v then 1 else 0)) *
      ∏ e : E, if a (G.src e) = a (G.dst e) then 1 else κ) (fun σ => ?_))
  · convert rfl
  simp only [Finset.prod_const_one, one_mul, Bool.false_eq_true, ite_false, pow_zero, matrix,
    Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id_eq,
    finTwoEquiv.symm.injective.eq_iff]

/-- **Theorem 5.5** (the Ising sum at coupling two; Kasteleyn, Fisher). For a planar graph `G`
the sum `I(G, ∅; 2)` is computable in time polynomial in `|V| + |E|`. -/
theorem fp_value_full :
    FP (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0))
      (numberFieldEncoding (Module.Basis.singleton (Fin 1) ℚ))
      (fun g => SymPlGH.GHStatement.siteInsertedIsingSum (paperGraph g) (fun _ => (2 : ℚ))
        (fun _ => false)) := by
  have h := (fp_value_core (Module.Basis.singleton (Fin 1) ℚ) (2 : ℚ)).transportInput
    (ea := MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0)) Subtype.val (fun _ => rfl)
  apply h.congr
  intro g
  have three : (1 : ℝ) + (Rat.castHom ℝ) 2 ≠ 0 := by norm_num
  exact (value_eq_partition (Module.Basis.singleton (Fin 1) ℚ) (Rat.castHom ℝ) g.property 2
    three).trans (partition_matrix_eq_siteInsertedIsingSum _ _)

/-- **Theorem 5.5 (the Ising sum at coupling two; Kasteleyn; Fisher).** The printed statement: `fp_value_full`. -/
alias fp_value := fp_value_full

end PlanarHom.FKTIsingMachines
