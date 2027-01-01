module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWBinaryModelHardnessTransport
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandRightRows
public import SymPlGH.Bridge.Palette.PaletteFormalBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNandSymbolObstruction
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# A physical obstruction to replacing the signed NAND pin

Guo–Williams' one-binary EQ₃/EQ₄ model with the rational NAND table
has only nonnegative vertex weights. Every finite open gadget made of
those rows therefore has a nonnegative boundary table. In particular,
the signed unary `[1,-1]` in the planar signed-NAND
hard source cannot be produced as a scaled actual gadget. This does
not obstruct interpolation or a different hard source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- The exact rational one-binary EQ₃/EQ₄ palette used for the
NAND instance of the Guo–Williams bounded-degree source. -/
def caiFuGWNandDegree34Palette : Palette ℚ 2 :=
  caiFuBoundedCopyPalette
    [⟨2, fun bits =>
      caiFuSymmetricBinaryMatrix (1 : ℚ) 1 0 (bits 0) (bits 1)⟩] 4

end SymPlGH.Bridge
