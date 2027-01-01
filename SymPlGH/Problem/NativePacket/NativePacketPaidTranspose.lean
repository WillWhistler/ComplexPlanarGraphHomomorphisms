module

public import SymPlGH.Problem.NativePacket.NativePacketPaidBend
public import SymPlGH.Problem.NativeSource.NativeSourceOneSegmentRoster

@[expose] public section

attribute [local simp] Function.swap

/-!
# Keep the marked graph and field charge when taking the native mate
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

namespace NativePacketCut.PaidMap

variable {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y}
  {f : Matrix Y X ℂ} (F : A.PaidMap B f)

/-- The native mate uses the rotated original tensor. Both signed
gauges invert, so the actual field payment is the same. -/
def dualTranspose : B.dual.PaidMap A.dual fᵀ where
  placed := F.placed.dualTranspose
  scale := F.scale
  read := by
    let gain := A.multiplier B F.scale
    have gauge : A.gauge⁻¹ / B.gauge⁻¹ = B.gauge / A.gauge := by
      rw [div_eq_mul_inv,inv_inv,mul_comm A.gauge⁻¹ B.gauge,← div_eq_mul_inv]
    have same : B.dual.multiplier A.dual F.scale = gain := by
      change embed (F.scale : P.field.K) * (↑(A.gauge⁻¹ / B.gauge⁻¹) : ℂ) = _
      rw [gauge]
      rfl
    rw [same]
    ext x y
    let oldX := x ∘ Fin.rev
    let oldY := y ∘ Fin.rev
    have revX : oldX ∘ Fin.rev = x := by funext i; simp only [oldX,Function.comp_apply,Fin.rev_rev]
    have revY : oldY ∘ Fin.rev = y := by funext i; simp only [oldY,Function.comp_apply,Fin.rev_rev]
    have mark := F.placed.table_dualTranspose oldX oldY
    rw [revX,revY] at mark
    change embed (F.placed.dualTranspose.table x y) = _
    rw [mark]
    have read := congrFun (congrFun F.read oldY) oldX
    change embed (F.placed.table oldY oldX) = _ at read
    rw [read]
    simp only [Matrix.smul_apply,smul_eq_mul]
    apply congrArg (gain * ·)
    change (B.chart * f * A.chartᴴ) oldY oldX =
      (reverseDualProbeChart A.chart * fᵀ * (reverseDualProbeChart B.chart)ᴴ) x y
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,reverseDualProbeChart,Matrix.of_apply,
      Matrix.transpose_apply,star_star,oldX,oldY,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    ring

end NativePacketCut.PaidMap

namespace NativeSourceOneEncoding

variable {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {s t one : U}
  {A : NativeMarkedSourcePacket source s t u p X}

end NativeSourceOneEncoding

end SymPlGH.TwoSorted
