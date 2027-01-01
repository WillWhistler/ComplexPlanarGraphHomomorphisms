module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialPinnedSolverClient
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTAllModuli

/-!
# Direct fixed-product supported-word coset on official inputs

The fixed finite-product certificate supplies a positive common
modulus. The checked Smith/CRT solver therefore removes the solver
premise from the official costed supported-word endpoint. Exact
palette tables, cup success and row presence remain stated resources.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap
open FiniteNetworkCyclicSmith

abbrev QL_finiteNetworkAffineProductOfficialPinnedDirect := listBitEncoding ratBitEncoding

/-- Direct source-paid fixed-product coset program. -/
noncomputable def FixedAffineProductPaletteCertificate.officialPinnedSolveDirectProgram
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P × List ℚ) (Option CosetWord)
      (prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkAffineProductOfficialPinnedDirect)
      (optionBitEncoding cosetEncoding) :=
  C.officialPinnedSolveProgram P G nonAffine tables
    leftMask rightMask
    (cyclicSizedAllPositiveSolver C.product.commonModulus
      C.product.commonPositive)

end SymPlGH.Bridge
