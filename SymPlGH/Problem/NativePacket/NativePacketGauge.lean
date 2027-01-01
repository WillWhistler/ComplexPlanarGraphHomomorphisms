module

public import SymPlGH.Problem.NativePacket.NativePacketTracePair

/-!
# Read squared packet gauges in the fixed field

An original bank packet uses its atom cardinality. Tensoring
cuts multiplies their squared gauges, including the empty cut.
Reflection uses the ratio of the two recorded field factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y}

/-- The exact field unit for the squared length of the occupied chart. -/
structure SquaredGauge (A : NativePacketCut R embed u p X) where
  factor : P.field.Kˣ
  read : embed (factor : P.field.K) = star (A.gauge : ℂ) * (A.gauge : ℂ)

namespace SquaredGauge

/-- The empty chart has unit squared length. -/
def unit : SquaredGauge (empty R embed) := ⟨1,by simp [NativePacketCut.empty]⟩

/-- Keep the exact squared length when two original cuts are joined. -/
def tensor (G : A.SquaredGauge) (H : B.SquaredGauge) : (A.tensor B).SquaredGauge where
  factor := G.factor * H.factor
  read := by
    change embed ((G.factor : P.field.K) * (H.factor : P.field.K)) =
      star ((A.gauge : ℂ) * (B.gauge : ℂ)) * ((A.gauge : ℂ) * (B.gauge : ℂ))
    rw [map_mul,G.read,H.read,star_mul]
    ring

/-- The squared output-to-input gauge ratio is the quotient of
the two field units. -/
theorem ratio_read (G : A.SquaredGauge) (H : B.SquaredGauge) :
    embed ((H.factor / G.factor : P.field.Kˣ) : P.field.K) =
      star (((B.gauge / A.gauge : ℂˣ) : ℂ)) * (((B.gauge / A.gauge : ℂˣ) : ℂ)) := by
  rw [Units.val_div_eq_div_val,map_div₀,H.read,G.read,Units.val_div_eq_div_val,star_div₀,div_mul_div_comm]

end SquaredGauge
end SymPlGH.TwoSorted.NativePacketCut

namespace SymPlGH.TwoSorted.NativeBankShoreData

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

end SymPlGH.TwoSorted.NativeBankShoreData
