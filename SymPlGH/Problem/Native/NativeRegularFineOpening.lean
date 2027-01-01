module

public import SymPlGH.Problem.Native.NativeOccupiedCoringUnit
public import SymPlGH.Core.AlgebraicRegularReferenceCoordinates
public import SymPlGH.Core.RegularReferenceSplitPoint

/-!
# Exact opening on the original physical output pins

The fixed matrix-unit columns are first read in the original
occupied chart. The resulting field vectors on its fine word
give the write map for the split algebra and a linear read on
the projected state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.CopyPartition.EmbeddedRegularMatrixUnits

open Matrix
open scoped Classical Matrix

variable {K X : Type*} [Field K] [Fintype X] {emb : K →+* ℂ}
  {O : Matrix X X ℂ} {mul : Matrix X (X × X) ℂ} {eta : Matrix X Unit ℂ}
  (U : EmbeddedRegularMatrixUnits emb O mul eta)

local notation "Split" => (∀ a : Fin U.blocks, Matrix (Fin (U.width a)) (Fin (U.width a)) K)

end SymPlGH.CopyPartition.EmbeddedRegularMatrixUnits

namespace SymPlGH.TwoSorted.NativeReferenceProjection

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {A : NativeReferenceChart R emb} (O : NativeReferenceProjection A)
  {mul : Matrix A.Label (A.Label × A.Label) ℂ} {eta : Matrix A.Label Unit ℂ}
  (U : EmbeddedRegularMatrixUnits emb O.operator mul eta)

local notation "K" => P.field.K
local notation "Split" => (∀ a : Fin U.blocks, Matrix (Fin (U.width a)) (Fin (U.width a)) K)
local notation "Pins" => (Fin A.width → Fin l ⊕ Fin r)
local notation "Out" => PortState P A.width

variable (basis : Matrix (Fin A.width → Fin l ⊕ Fin r) A.Label P.field.K)
  (basisRead : basis.map emb = (A.cut.gauge : ℂ) • A.cut.chart)

end SymPlGH.TwoSorted.NativeReferenceProjection
