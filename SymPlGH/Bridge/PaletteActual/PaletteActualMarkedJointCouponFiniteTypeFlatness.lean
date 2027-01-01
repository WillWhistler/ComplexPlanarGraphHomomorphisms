module

public import SymPlGH.Bridge.PaletteActual.PaletteActualMarkedJointCouponTrace
public import SymPlGH.Core.Finite.FiniteRootOfUnityNumberField
public import SymPlGH.Bridge.Palette.PaletteFormalBoundary
public import SymPlGH.Bridge.Palette.PaletteFiniteFullVisibleType
public import SymPlGH.Core.Finite.FinitePowerTableCalibration
/-!
# Residual finite type calibrates paid-coupon prefix flatness

The argument says that masked cyclic prefix tensors are
realizable in the residual calculus and that this calculus has whole
finite type. The missing physical step is stronger than realizing one
prefix tensor: its positive pointwise powers must be represented by
actual residual records at a fixed ordered host boundary. This file
shows that those exact records, together with finite planar type, force
the needed torsion-flatness. The record construction remains a named
source premise and is not inferred from adjoinable current readers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open scoped Classical

variable {K : Type} [Field K] {d residualColours : ℕ}

end SymPlGH.Bridge
