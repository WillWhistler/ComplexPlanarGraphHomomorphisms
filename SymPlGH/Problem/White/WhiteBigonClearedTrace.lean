module

public import SymPlGH.Problem.Native.NativeCurrentTransportInterface
public import SymPlGH.Core.Checkerboard.CheckerboardHostCorners
public import SymPlGH.Problem.Marked.MarkedOwnerNaturality
public import SymPlGH.Core.OldCarrierDiagonalNaturality

/-!
# Open contraction of the cleared white-bigon trace

A natural old network intertwines the two measured left-shore
passages block by block. COPY gives orthogonality at the retained
input colour. The two open host traces contract on the remaining
diagonal with the single Hadamard factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {n m : ℕ} {incoming : Fin n → Bool} {outgoing : Fin m → Bool}
  (before : NativeOldWordPassage R side colour embed incoming X)
  (after : NativeOldWordPassage R side colour embed outgoing Y)

local notation "Id" => (1 : Matrix I I ℂ)
local notation "P[" x "]" => checkerboardRowProjection (K := ℂ) x
local notation "A" => oldCarrierPassageBlock before.passage
local notation "B" => oldCarrierPassageBlock after.passage

theorem corner_trace {H : Matrix I I ℂ} (hadamard : H.IsHadamard)
    (z y : I) (L U : Matrix I I ℂ) :
    let Q := checkerboardColumnProjection H y
    (Q * L * P[z]).trace * (P[z] * U * Q).trace =
      (Fintype.card I : ℂ)⁻¹ * (Q * L * P[z] * U).trace := by
  intro Q
  rw [Matrix.trace_mul_comm (Q * L),Matrix.trace_mul_comm (P[z] * U)]
  simpa only [Matrix.mul_assoc] using checkerboardBigonTrace hadamard z y L U

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut

variable {W₀ W₁ A₀ : MarkedOwnerCut.Category R embed}
  (J : Chart R embed W₀) (K : Chart R embed W₁) (L : Chart R embed A₀)

end SymPlGH.TwoSorted
