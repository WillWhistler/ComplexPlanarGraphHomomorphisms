module

public import SymPlGH.Problem.Planar.PlanarHomComparison
public import PlanarHom.MixedPlanarCode
public import PlanarHom.MixedEvaluationSemantics

/-!
# The GH graph as a one-label PlanarHom mixed instance

The copied PlanarHom evaluator consumes mixed binary/unary codes. A GH
edge becomes a binary occurrence with label zero; there are no unary
occurrences. This module proves the exact value and planar-promise
comparison. A word-writing machine and oracle-model transport are
separate cost obligations.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- A public graph code as a one-label PlanarHom mixed code with no unary rows. -/
def GraphCode.toPlanarHomMixedCode (g : GraphCode) :
    PlanarHom.Complexity.MixedCode :=
  ⟨g.vertices, g.edges.map (fun ends =>
    (ends.1, (ends.2, 0))), []⟩

/-- The underlying code of the mixed code is the planar homomorphism code. -/
theorem GraphCode.toPlanarHomMixedCode_underlying
    (g : GraphCode) :
    g.toPlanarHomMixedCode.underlying = g.toPlanarHomCode := by
  cases g with
  | mk vertices edges =>
    simp [GraphCode.toPlanarHomMixedCode,
      PlanarHom.Complexity.MixedCode.underlying,
      GraphCode.toPlanarHomCode, List.map_map, Function.comp_def]

/-- The mixed code of a valid graph code is valid. -/
theorem GraphCode.toPlanarHomMixedCode_valid
    (g : GraphCode) (h : g.Valid) :
    g.toPlanarHomMixedCode.Valid 1 0 := by
  constructor
  · intro edge hedge
    obtain ⟨ends, hends, rfl⟩ := List.mem_map.mp hedge
    have hv := g.to_planar_hom_valid h ends hends
    exact ⟨hv.1, hv.2, Nat.zero_lt_one⟩
  · intro unary hunary
    cases hunary

/-- For a valid graph code, the mixed code is planar valid exactly when the graph is plane. -/
theorem GraphCode.toPlanarHomMixedCode_planarValid_iff
    (g : GraphCode) (h : g.Valid) :
    g.toPlanarHomMixedCode.PlanarValid 1 0 ↔
      (g.toGraph h).IsPlane := by
  rw [PlanarHom.Complexity.MixedCode.PlanarValid,
    and_iff_right (g.toPlanarHomMixedCode_valid h),
    g.toPlanarHomMixedCode_underlying]
  constructor
  · intro hp
    obtain ⟨_, hplane⟩ :=
      (g.toPlanarHomCode_planarValid_iff).mp hp
    exact hplane
  · intro hp
    exact (g.toPlanarHomCode_planarValid_iff).mpr ⟨h, hp⟩

/-- The mixed code of a plane graph input is planar valid. -/
theorem PlaneGraphInput.to_planar_hom_mixed_planar_valid
    (input : PlaneGraphInput) :
    input.val.toPlanarHomMixedCode.PlanarValid 1 0 := by
  obtain ⟨h, hp⟩ := input.property
  exact (input.val.toPlanarHomMixedCode_planarValid_iff h).mpr hp

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

private theorem univ_eq_univ_of_fintype {α : Type}
    (F₁ F₂ : Fintype α) :
    @Finset.univ α F₁ = @Finset.univ α F₂ := by
  apply Finset.ext
  intro x
  exact iff_of_true (@Finset.mem_univ α F₁ x)
    (@Finset.mem_univ α F₂ x)

/-- The value of a plane graph input equals the value of its mixed code. -/
theorem value_eq_planarHomMixed
    {q : ℕ} (P : Presentation q)
    (input : PlaneGraphInput) :
    value P input =
      PlanarHom.Complexity.MixedCode.evaluate
        input.val.toPlanarHomMixedCode
        (input.val.toPlanarHomMixedCode_valid
          (Classical.choose input.property))
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1) := by
  classical
  rw [value_eq_planarHom]
  unfold PlanarHom.Complexity.GraphCode.evaluate
    PlanarHom.MultiGraph.partition
    PlanarHom.MultiGraph.assignmentWeight
    PlanarHom.Complexity.MixedCode.evaluate
  simp only [Finset.prod_const_one, one_mul,
    GraphCode.toPlanarHomMixedCode, List.map_nil,
    List.prod_nil, mul_one]
  apply Finset.sum_congr (univ_eq_univ_of_fintype _ _)
  intro σ _
  conv_rhs =>
    rw [← List.ofFn_get input.val.edges]
  simp only [List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro edge _
  have hv := input.val.to_planar_hom_valid
    (Classical.choose input.property)
      (input.val.edges.get edge) (List.get_mem _ _)
  have hEdge : (input.val.edges.get edge).1 < input.val.vertices ∧
      (input.val.edges.get edge).2 < input.val.vertices := by
    simpa [GraphCode.toPlanarHomCode] using hv
  simp [PlanarHom.Complexity.MixedCode.binaryValue,
    GraphCode.toPlanarHomCode,
    PlanarHom.Complexity.GraphCode.toMultiGraph,
    Function.comp_def]
  intro hbad
  exact False.elim (Nat.not_le_of_gt hEdge.2 (hbad hEdge.1))

end SymPlGH.GHStatement
