module

public import SymPlGH.Problem.Native.NativeCounterAnchorWord
public import SymPlGH.Problem.Native.NativeReferenceLinearFieldRead

/-!
# Exact occupied coordinates of an original field table
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {emb : P.field.K →+* ℂ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {A : NativePacketCut R emb u p X} {B : NativePacketCut R emb v q Y}

local notation "K" => P.field.K
local notation "Colour" => Fin l ⊕ Fin r

/-- The original field basis, in the same fine port order as the
marked table. Each column already includes the cut gauge. -/
def FieldBasisColumns.fieldMatrix (columns : A.FieldBasisColumns) :
    Matrix (Fin a → Colour) X K :=
  fun pins i => columns.column i pins

variable (conjugate : P.field.K →+* P.field.K)
  (compatible : ∀ z : P.field.K, emb (conjugate z) = star (emb z))

namespace PaidMap

variable {f : Matrix Y X ℂ} (paid : A.PaidMap B f)

end PaidMap
end SymPlGH.TwoSorted.NativePacketCut
