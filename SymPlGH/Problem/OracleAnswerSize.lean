module

public import SymPlGH.Problem.Planar.PlanarHomFPFinal
public import SymPlGH.Problem.Planar.PlanarHomMixedEncodingSize
public import PlanarHom.RawPartitionOutputBounds

/-!
# Exact public GH oracle answer size

The public value word has polynomial length in the public graph word for
each fixed field presentation and interaction. The bound is obtained from
the fixed-field partition bound, the concrete graph-code comparison, and
the physical binary-to-public answer writer.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- The exact public GH answer has polynomial length in the encoded plane
graph, including loops, parallel edges and isolated vertices. -/
theorem exists_polynomial_answer_length_bound
    {q : ℕ} (P : Presentation q) :
    ∃ bound : Polynomial ℕ, ∀ input : PlaneGraphInput,
      (encodeValue P.field (value P input)).length ≤
        bound.eval (encodePlaneGraphInput input).length := by
  obtain ⟨sourceBound, hsourceBound⟩ :=
    PlanarHom.PartitionOutputBounds.exists_polynomial_mixed_evaluation_length_bound
      P.field.planarHomBasis
      (fun _ : Fin 1 => P.interaction.table)
      (fun u : Fin 0 => Fin.elim0 u)
      (fun _ => 1)
  obtain ⟨writer⟩ := P.field.planar_hom_answer_writer
  let resized : Polynomial ℕ :=
    sourceBound.comp (Polynomial.C 64 * Polynomial.X)
  let budget := SymPlGH.Complexity.TM2OutputSize.machinePushBudget writer.tm
  refine ⟨resized + writer.time.comp resized * Polynomial.C budget, ?_⟩
  intro input
  let mixed := input.val.toPlanarHomMixedCode
  have hsource :
      ((numberFieldEncoding P.field.planarHomBasis).encode
        (value P input)).length ≤
        sourceBound.eval (MixedCode.encoding.encode mixed).length := by
    rw [value_eq_planarHomMixed P input]
    exact hsourceBound mixed
      (input.val.toPlanarHomMixedCode_valid
        (Classical.choose input.property))
  have hinput := planeGraphInput_planarHomMixed_length_le input
  have hresized :
      ((numberFieldEncoding P.field.planarHomBasis).encode
        (value P input)).length ≤
        resized.eval (encodePlaneGraphInput input).length := by
    apply hsource.trans
    simpa only [resized, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] using
      PlanarHom.MachineComposition.natPolynomial_monotone
        sourceBound hinput
  have hwriter :=
    SymPlGH.Complexity.TM2OutputSize.witness_output_length_le
      writer (value P input)
  have htime :=
    PlanarHom.MachineComposition.natPolynomial_monotone
      writer.time hresized
  have hmul := Nat.mul_le_mul_right budget htime
  have htotal :
      (encodeValue P.field (value P input)).length ≤
        resized.eval (encodePlaneGraphInput input).length +
          writer.time.eval
            (resized.eval (encodePlaneGraphInput input).length) * budget := by
    simpa only [id_eq] using
      hwriter.trans (Nat.add_le_add hresized hmul)
  simpa only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_C] using htotal

end SymPlGH.GHStatement
