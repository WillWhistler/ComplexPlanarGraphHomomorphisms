module

public import SymPlGH.Problem.Native.NativeBodyBankTransport

/-!
# Bring the two occupied slots to the printed graft

The right slot crosses the old suffix first. The left slot uses the
same suffix after that crossing. Each occurrence is paid once in the
forward direction toward the child's original chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBodyPort

open SymPlGH.CopyPartition SymPlGH.TwoSorted.NativeSourceOneSegment
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}

local notation "Port" => NativeBodyPort R embed I

namespace Paid

/-- Retype the original paid input and both of its passage squares. -/
def inputAlong {A B Y : Port} (F : A.Paid Y) (r : Reindex A B) : B.Paid Y where
  matrix := F.matrix.submatrix id r.chart.labels
  payment := r.chart.input F.payment
  natural side := by
    rw [r.inverse]
    exact (F.natural side).reindex r.chart.labels (Equiv.refl Y.Index)

/-- Transporting along the input keeps the payment scale. -/
@[simp] theorem inputAlong_scale {A B Y : Port} (F : A.Paid Y) (r : Reindex A B) :
    (F.inputAlong r).payment.scale = F.payment.scale := rfl

end Paid

variable [Nonempty I] {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData CL) (right : NativeBankShoreData CR) (S : NativeSourceOneSegment sources one)
  {a a' : left.Label} {b b' : right.Label}

local notation "L[" x "]" => leftBankPort (sources := sources) (one := one) left right x
local notation "R[" x "]" => rightBankPort (sources := sources) (one := one) left right x
local notation "Bank[" x "," y "]" => tensor (R[x]) (L[y])
local notation "Suffix" => atPacket S

end SymPlGH.TwoSorted.NativeBodyPort
