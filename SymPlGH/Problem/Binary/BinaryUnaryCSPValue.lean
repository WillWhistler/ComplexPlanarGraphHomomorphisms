module

public import SymPlGH.Problem.Binary.BinaryUnaryCSPFactors

/-!
# Partition equality for the checked binary/unary CSP code

The CSP variable count includes every declared graph vertex. Binary
constraints come before unary constraints and retain their order and
multiplicity. Their local factor equations yield equality of complete
partition sums, including loops and isolated vertices.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Problem
open SymPlGH.Problem.CSP
noncomputable section
variable {q labels : ℕ} {P : Presentation q}
  {weight : Fin q → ℕ → P.field.K}
  (D : FiniteDegreeWeightPalette P weight labels)
/-- The checked binary/unary CSP partition sum agrees exactly with the
mixed-code evaluator. The split is over ordered constraint occurrences;
no simple-graph or nonempty-graph assumption is needed. -/
theorem mixedToBinaryUnaryRaw_partition (g : MixedCode) (hg : g.Valid 1 labels) :
    ((mixedToBinaryUnaryRaw g).denoteWeighted
      (binaryUnaryLanguage D)
      (mixedToBinaryUnaryRaw_wellFormed g hg)).partitionFunction =
    g.evaluate hg (fun _ : Fin 1 => P.interaction.table)
      D.unary (fun _ => 1) := by
  classical
  unfold MixedCode.evaluate
  simp only [Finset.prod_const_one, one_mul]
  change (∑ σ : Fin g.vertices → Fin q,
    ∏ index : Fin (mixedToBinaryUnaryRaw g).constraints.length,
      (binaryUnaryLanguage D).signature
        ((mixedToBinaryUnaryRaw g).labelAt
          (mixedToBinaryUnaryRaw_wellFormed g hg) index)
        (fun port => σ ((mixedToBinaryUnaryRaw g).variableAt
          (mixedToBinaryUnaryRaw_wellFormed g hg) index port))) = _
  apply Finset.sum_congr rfl
  intro σ _
  let factor : Fin (mixedToBinaryUnaryRaw g).constraints.length → P.field.K :=
    fun index => (binaryUnaryLanguage D).signature
      ((mixedToBinaryUnaryRaw g).labelAt
        (mixedToBinaryUnaryRaw_wellFormed g hg) index)
      (fun port => σ ((mixedToBinaryUnaryRaw g).variableAt
        (mixedToBinaryUnaryRaw_wellFormed g hg) index port))
  change (∏ index, factor index) = _
  have hcount : (mixedToBinaryUnaryRaw g).constraints.length =
      g.edges.length + g.unaries.length := by
    simp [mixedToBinaryUnaryRaw]
  have hsplit :
      (∏ index, factor index) =
      (∏ i : Fin g.edges.length, factor (binaryUnaryEdgeIndex g i)) *
        (∏ i : Fin g.unaries.length,
          factor (binaryUnaryUnaryIndex g i)) := by
    rw [← Fin.prod_congr' factor hcount.symm]
    rw [Fin.prod_univ_add]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro i _
      congr 1
    · apply Finset.prod_congr rfl
      intro i _
      congr 1
  rw [hsplit]
  have hedge :
      (g.edges.map (MixedCode.binaryValue g.vertices 1
        (fun _ : Fin 1 => P.interaction.table) σ)).prod =
      ∏ i : Fin g.edges.length,
        MixedCode.binaryValue g.vertices 1
          (fun _ : Fin 1 => P.interaction.table) σ (g.edges.get i) := by
    conv_lhs => rw [← List.ofFn_get g.edges]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
  have hunary :
      (g.unaries.map (MixedCode.unaryValue g.vertices labels
        D.unary σ)).prod =
      ∏ i : Fin g.unaries.length,
        MixedCode.unaryValue g.vertices labels D.unary σ
          (g.unaries.get i) := by
    conv_lhs => rw [← List.ofFn_get g.unaries]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
  rw [hedge, hunary]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i _
    exact mixedToBinaryUnaryRaw_edgeFactor D g hg σ i
  · apply Finset.prod_congr rfl
    intro i _
    exact mixedToBinaryUnaryRaw_unaryFactor D g hg σ i

end
end SymPlGH.GHStatement
