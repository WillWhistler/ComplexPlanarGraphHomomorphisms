module

public import SymPlGH.Problem.Ordinary.OrdinaryCostedPublicFiniteQuery
public import SymPlGH.Problem.RealLanguagePublicSource
public import SymPlGH.Problem.Public.PublicMixedFiniteQuery
public import SymPlGH.Problem.Source.SourceFieldBatch
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Problem.StructuredOracleOutputSize
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-! Hardness transport from a selected matrix in the ordinary costed
closed family. A matching exact public presentation for the selected
matrix supplies the starting problem. The finite-query chain uses the
physical public/mixed writers, field map, contextual access and typed
side-tag erasure. The guarded adaptive compiler charges all answers. -/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.TypedBipartiteContext
open PlanarHom.TypedBipartiteSpectral
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.TypedSideSourceAccess
open SymPlGH.Reduction.Exact

/-- Generated real number field of the selected one-sided matrix. -/
noncomputable abbrev ordinaryCostedUnitLanguage
    {q : ℕ} (L : RealLanguage q 1 0)
    (N : Matrix (Fin q) (Fin q) ℝ)
    (hN : N ∈ L.ordinaryCostedFamily) : RealLanguage q 1 0 :=
  unitLanguage (fun _ : Fin 1 => N)
    (fun _ => costed_xFamily_algebraic (x := q) (y := 0)
      L.matrices (fun _ : Fin 1 => sameX) N hN.2)

end SymPlGH.GHStatement
