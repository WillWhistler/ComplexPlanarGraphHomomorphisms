module

public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint

/-!
# Reflect an occupied packet map in its original field

The marked reflection swaps the two original ordered cuts.
The ratio of the chart lengths is reversed, so its squared
modulus is the extra field factor for the occupied adjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open scoped Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y} {f : Matrix Y X ℂ}

/-- The same paid rectangle, reflected on its original cuts.
The fixed scalar for the squared gauge ratio is supplied in
the coefficient field. -/
def adjointOfGauge (F : A.PaidMap B f) (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ k, embed (conjugate k) = star (embed k))
    (edge : ∀ i j, embed (P.block i j ^ (mirror.period-1)) = star (embed (P.block i j)))
    (left : ∀ m i, embed (P.leftFields.get (mirror.leftLabel m) i) = star (embed (P.leftFields.get m i)))
    (right : ∀ m j, embed (P.rightFields.get (mirror.rightLabel m) j) = star (embed (P.rightFields.get m j)))
    (squaredGauge : P.field.Kˣ)
    (gaugeRead : embed (squaredGauge : P.field.K) =
      star (((B.gauge / A.gauge : ℂˣ) : ℂ)) * (((B.gauge / A.gauge : ℂˣ) : ℂ))) :
    B.PaidMap A fᴴ where
  placed := F.placed.adjoint mirror
  scale := Units.map conjugate.toMonoidHom F.scale * squaredGauge
  read := by
    rw [F.placed.table_map_adjoint mirror embed edge left right,F.read,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    let ρ := B.gauge / A.gauge
    have reciprocal : A.gauge / B.gauge = ρ⁻¹ := by simp [ρ]
    have paid : B.multiplier A (Units.map conjugate.toMonoidHom F.scale * squaredGauge) =
        star (A.multiplier B F.scale) := by
      change embed (conjugate (F.scale : P.field.K) * (squaredGauge : P.field.K)) *
        ((A.gauge / B.gauge : ℂˣ) : ℂ) = star (embed (F.scale : P.field.K) * (ρ : ℂ))
      rw [map_mul,compatible,gaugeRead,reciprocal,Units.val_inv_eq_inv_val,star_mul]
      change _ * (star (ρ : ℂ) * (ρ : ℂ)) * (ρ : ℂ)⁻¹ = _
      calc
        _ = (star (ρ : ℂ) * star (embed (F.scale : P.field.K))) * ((ρ : ℂ) * (ρ : ℂ)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ ρ.ne_zero,mul_one]
    rw [paid,Matrix.mul_assoc]

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
