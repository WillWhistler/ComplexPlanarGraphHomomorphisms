module

public import SymPlGH.Core.AffinePolynomialFieldMap
public import SymPlGH.Core.PositivePowerPolynomialIrreducible
public import SymPlGH.Problem.SymmetricPositiveBinaryPayment
public import SymPlGH.Problem.Graph.GraphConjugateTables
public import SymPlGH.Problem.AllOnesFrameComponent
public import SymPlGH.Problem.AllOnesComponentGenerators

/-!
# Field maps of ordinary binary components

Apply a coefficient embedding to the actual source and then to
its closure. Its all-ones component maps to the component of the
same ordinary planar graph frame in complex coefficients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical Matrix

variable {X K L : Type} [Field K] [Field L]

/-- Coefficient maps are continuous for the matrix frame topology. -/
theorem matrixFrame_coefficientMapContinuous (f : K →+* L) :
    @Continuous _ _ (matrixFrameTopology X K) (matrixFrameTopology X L)
      (fun A : Matrix X X K => A.map f) := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let : TopologicalSpace (Matrix X X L) := matrixFrameTopology X L
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology (X × X) K
  let : TopologicalSpace (X × X → L) := affinePolynomialTopology (X × X) L
  let E := matrixFrameCoordinatesHomeomorph (X := X) (K := K)
  let E' := matrixFrameCoordinatesHomeomorph (X := X) (K := L)
  exact (E'.symm.continuous.comp
    ((coefficientMap_affinePolynomialContinuous (I := X × X) f).comp E.continuous)).congr (fun _ => rfl)

end SymPlGH.TwoSorted

namespace SymPlGH.GHStatement

open SymPlGH SymPlGH.TwoSorted
open scoped Classical Matrix

variable {q : ℕ} (P : Presentation q)

end SymPlGH.GHStatement
