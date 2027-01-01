module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialPinnedSystemProgram
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductPinnedSystemExact
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupNonAffinePresenceProgram
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineOccurrenceGroupRow
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairTriangleMap
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSmithResource
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialNonAffineWireEquationsProgram
public import SymPlGH.Core.Finite.FiniteNetworkBasicLP
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairForce
/-!
# Fixed-product supported-word solver on official cup inputs

A fixed common-modulus `SizedSolver` consumes the source-paid official
system with affine rows and physical non-affine pins. Under the exact
palette certificate, successful cup witness, row-presence guard and
cup criterion, its numeric coset is exactly the supported physical
edge-label set. The solver uses a fixed palette presentation; it does
not select or recognize that presentation from variable palette data.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap
open FiniteNetworkCyclicSmith

private abbrev N := natBitEncoding
abbrev QL_finiteNetworkAffineProductOfficialPinnedSolverClient := listBitEncoding ratBitEncoding

/-- Compose the costed official product system with any fixed-modulus
sized solver. -/
noncomputable def FixedAffineProductPaletteCertificate.officialPinnedSolveProgram
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (solver : SizedSolver C.product.commonModulus) :
    Program (PlaneInput P × List ℚ) (Option CosetWord)
      (prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkAffineProductOfficialPinnedSolverClient)
      (optionBitEncoding cosetEncoding) :=
  solver.solve.comp
    (C.officialPinnedSystemProgram P G nonAffine tables
      leftMask rightMask)

/-- The pinned solve program runs the sized solver on the pinned system built from the input and
    its non-affine wire equations. -/
@[simp] theorem FixedAffineProductPaletteCertificate.officialPinnedSolveProgram_run
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : Coupon P → Prop)
    (C : FixedAffineProductPaletteCertificate P G nonAffine)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (solver : SizedSolver C.product.commonModulus)
    (input : PlaneInput P × List ℚ) :
    (C.officialPinnedSolveProgram P G nonAffine tables
      leftMask rightMask solver).run input =
      solver.solve.run
        (C.officialPinnedSystem leftMask rightMask input.1
          ((finiteNetworkOfficialCupNonAffineWireEquationsProgram
            P tables leftMask rightMask).run input)) := by
  simp [officialPinnedSolveProgram]

end SymPlGH.Bridge
