module

public import SymPlGH.Problem.Native.NativeCounterAnchorWord
public import SymPlGH.Problem.BoundaryFrameCoefficientExtension
public import SymPlGH.Problem.ComplexMatrixCharpolyAlgebraicity
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Algebraic field columns on the original paid COPY chart
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {X : Type} [Fintype X] [DecidableEq X]
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativePacketCut R emb u p X}

local notation "K" => P.field.K
local notation "Pins" => (Fin n → Fin l ⊕ Fin r)
local notation "J" => A.chart

end SymPlGH.TwoSorted.NativePacketCut
