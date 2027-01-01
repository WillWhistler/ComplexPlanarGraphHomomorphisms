module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCorrectedAssembly
public import SymPlGH.Problem.HolographicComplexity

/-!
# Holographic transport of the ordinary matchgate evaluator

The bordered-Pfaffian theorem is stated in one common Boolean basis.
A fixed invertible holographic change may supply that basis while
leaving the public input and output encodings unchanged.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open scoped Matrix

/-- If the palette becomes bordered-matchgate after one fixed
invertible basis change, its original planar Holant problem is in
polynomial time through the public fixed-field encoding. -/
theorem holographicallyBorderedMatchgate_hasPolynomialTimeAlgorithm
    (P : Presentation 2)
    (A : Matrix (Fin 2) (Fin 2) P.K)
    (hunit : IsUnit A.det)
    (tables : OrdinaryBorderedMatchgatePalette
      (SymPlGH.Problem.Holographic.presentation P A)) :
    HasPolynomialTimeAlgorithm P :=
  SymPlGH.Problem.Holographic.hasPolynomialTimeAlgorithm_original
    P A hunit
    (ordinaryBorderedMatchgate_hasPolynomialTimeAlgorithm tables)

end SymPlGH.Bridge.Gaussian
