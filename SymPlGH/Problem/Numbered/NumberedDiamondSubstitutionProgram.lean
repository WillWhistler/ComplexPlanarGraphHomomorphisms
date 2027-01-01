module

public import SymPlGH.Problem.DoubleDiamondNumberedProgram
public import SymPlGH.Problem.MaterializedTemplateProgram
public import PlanarHom.GraphInterpolationQueries

/-!
# Uniform native double-diamond sample words

The unary query depth generates the entire annular body. Every
occurrence of the last label gets one copy, with the fixed
companion templates on the other labels.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.FixedGadgetNetwork

/-- Apply the literal iterate to the last template label. -/
def numberedDoubleDiamondSample (period ordinaryMarks : ℕ) (oldTag : Fin 2)
    (body : MixedCode) (companions : List Template) (n : ℕ) (g : MixedCode) : MixedCode :=
  PlanarHom.EdgeSubstitution.substitute
    (companions ++ [twoPortTemplate (numberedDoubleDiamondIterate period ordinaryMarks oldTag body n)]) g

/-- For a valid body with at least two vertices, computing the double diamond interpolation sample
    from a query is in polynomial time. -/
theorem fp_numberedDoubleDiamondSample_palette {b : ℕ} (period ordinaryMarks : ℕ) (oldTag : Fin 2)
    (body : MixedCode) (companions : List Template) (positive : 0 < period)
    (ports : 2 ≤ body.vertices) (valid : body.Valid (b+1) (ordinaryMarks+2)) :
    FP PlanarHom.GraphInterpolationQueries.inputEncoding MixedCode.encoding
      (fun p => numberedDoubleDiamondSample period ordinaryMarks oldTag body companions p.1 p.2) := by
  have depth := fp_fst BitEncoding.unaryNat MixedCode.encoding
  have host := fp_snd BitEncoding.unaryNat MixedCode.encoding
  have materialize := depth.comp (fp_numberedDoubleDiamondIterate_palette period ordinaryMarks oldTag body positive ports valid)
  exact (materialize.pair host).comp (fp_substituteMaterialized companions)

end SymPlGH.TwoSorted
