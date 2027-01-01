module

public import SymPlGH.Problem.Source.SourceMixedPublicFiniteQuery
public import SymPlGH.Problem.Source.SourceFieldBatch
public import PlanarHom.RealLanguageCore

/-! A generated algebraic real language reaches a compatible public GH
presentation by a certified field-descent batch and the physical
one-label graph writer. The source field answer is recovered by a
fixed-coordinate program. -/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.AlgebraicProductInterpolation
open SymPlGH.Reduction.Exact

/-- Exact mixed-language evaluation in its generated real field reduces
to the challenge's public plane graph and fixed-field answer encodings. -/
def realLanguageToPublicFiniteQuery
    {q : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      publicInputBits.toFinEncoding
      (numberFieldEncoding L.basis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun input : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation L.matricesK L.unariesK L.weightsK input.val)
      (value P) := by
  let first := fieldDescentStructuredFiniteQuery L.basis
    P.field.planarHomBasis φ L.matricesK L.unariesK L.weightsK
  have hm : (fun label i j => φ (L.matricesK label i j)) =
      (fun _ : Fin 1 => P.interaction.table) := by
    funext label i j
    simpa only [Fin.eq_zero label] using hM i j
  have hu : (fun label i => φ (L.unariesK label i)) =
      (fun u : Fin 0 => Fin.elim0 u) := by
    funext label
    exact label.elim0
  have hw' : (fun i => φ (L.weightsK i)) = (fun _ => 1) := by
    funext i
    exact hw i
  have first' : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (numberFieldEncoding L.basis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun input : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation L.matricesK L.unariesK L.weightsK input.val)
      (fun input : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation
          (fun _ : Fin 1 => P.interaction.table)
          (fun u : Fin 0 => Fin.elim0 u)
          (fun _ => 1) input.val) := by
    simpa only [hm, hu, hw'] using first
  exact (oneLabelMixedToPublicFiniteQuery P).comp first'

end SymPlGH.GHStatement
