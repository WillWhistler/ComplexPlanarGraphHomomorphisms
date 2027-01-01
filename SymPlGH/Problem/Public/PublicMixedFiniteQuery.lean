module

public import SymPlGH.Problem.Source.SourceMixedPublicFiniteQuery
public import SymPlGH.Problem.ParallelWordProgram
public import SymPlGH.Problem.Planar.PlanarHomMixedInverse
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Problem.StructuredOracleOutputSize
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-! The public plane graph has a costed one-label mixed-code query.
The physical writer supplies the query program; exact value equality
supplies its recovery equation. -/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Reduction.Exact

abbrev mixedInputBits' :=
  SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0)

abbrev fieldBits' {q : ℕ} (P : Presentation q) :=
  (numberFieldEncoding P.field.planarHomBasis).toFinEncoding

theorem fp_publicToMixedSubtype :
    FP publicInputBits (BitEncoding.ofLocal mixedInputBits')
      PlaneGraphInput.toPlanarHomMixedInput := by
  have h : FP publicInputBits
      (MixedCode.encoding.restrict (PlanarValid 1 0))
      PlaneGraphInput.toPlanarHomMixedInput :=
    PlanarCounting.Statement.fp_publicToMixedCode.transportOutput
      (by intro input; rfl)
  exact h.transportOutput (by intro _; rfl)

/-- One certified planar mixed-code query evaluates the original public
GH instance in the same exact-field basis. -/
def publicToOneLabelMixedFiniteQuery {q : ℕ} (P : Presentation q) :
    StructuredFiniteQuery publicInputBits.toFinEncoding mixedInputBits'
      (fieldBits' P) (fieldBits' P) (value P)
      (fun input : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation
          (fun _ : Fin 1 => P.interaction.table)
          (fun u : Fin 0 => Fin.elim0 u)
          (fun _ => 1) input.val) := by
  let transform := fp_publicToMixedSubtype.toLocalProgram
    mixedInputBits' (by intro _; rfl)
  let reduction : ProgramRecovery publicInputBits.toFinEncoding
      mixedInputBits' (fieldBits' P) (fieldBits' P) (value P)
      (fun input : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation
          (fun _ : Fin 1 => P.interaction.table)
          (fun u : Fin 0 => Fin.elim0 u)
          (fun _ => 1) input.val) := {
    transformProgram := transform
    recoverProgram := projectSecond publicInputBits.toFinEncoding (fieldBits' P)
    correct := by
      intro input
      change totalEvaluation
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1)
        input.val.toPlanarHomMixedCode = value P input
      unfold totalEvaluation
      rw [dite_eq_left input.to_planar_hom_mixed_planar_valid.1]
      exact (value_eq_planarHomMixed P input).symm
  }
  exact reduction.toStructuredFiniteQuery 0

end SymPlGH.GHStatement
