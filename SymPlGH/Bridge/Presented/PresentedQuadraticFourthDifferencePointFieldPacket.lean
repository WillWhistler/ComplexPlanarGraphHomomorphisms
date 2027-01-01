module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFourthDifferenceConstantFieldPacket
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductLabelDecode

/-!
# A nonconstant coset field with one supported colour

The point field at a fixed colour is a nonconstant
coset-quadratic field. Fixed common-modulus affine rows pin each
coordinate of its product-presentation label word. The source-paid
fixed-palette packet printer pulls those rows through any physical
scope, including repeated IDs; the phase and polarization tables are
empty because the normalized phase is one.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity
open FiniteNetworkCyclicSmith
open scoped Classical

/-- Sparse unit equations pin every coordinate of one fixed numeric
word. The common modulus is required to exceed one so coefficient
`1` is a canonical nonzero residue. -/
def numericPointRows (target : List ℕ) :
    List FiniteNetworkCyclicSmith.NumericRow :=
  List.ofFn fun i : Fin target.length =>
    ([(i.val, 1)], target[i.val])

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- A fixed source colour determines a fixed affine pin system. At
runtime the printer only reads the paid global width and physical
scope; every row and field cell is construction-time palette data. -/
noncomputable def pointFieldScopedPacketProgram
    {d : ℕ} (P : Presentation d)
    (point : G) (scalar : P.K) :=
  fixedPaletteScopedFieldPacketProgram P
    (numericPointRows (C.stateRow point)) scalar [] []

/-- The point field packet program computes the local packet of the point. -/
@[simp] theorem pointFieldScopedPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (point : G) (scalar : P.K)
    (width : ℕ) (scope : List ℕ) :
    (C.pointFieldScopedPacketProgram P point scalar).run
      (width, scope) =
    (fixedProductScopedLocalPacketProgram P).run
      (width, (scope,
        (numericPointRows (C.stateRow point),
          (scalar, ([], []))))) := by
  simp [pointFieldScopedPacketProgram]

end FixedAffineProductPresentation

end SymPlGH.Bridge
