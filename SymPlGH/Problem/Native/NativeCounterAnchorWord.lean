module

public import SymPlGH.Problem.Native.NativeCoringFineRead
public import SymPlGH.Problem.NativePacket.NativePacketGauge
public import SymPlGH.Problem.Marked.MarkedParallelColumnAction

/-!
# Carry the original field anchor columns across a signed word

A product juxtaposes the two placed basis states. A genuine
dual reverses their physical ports and conjugates their field
coefficients, dividing the original squared chart length.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y}

local notation "K" => P.field.K

/-- Exact basis states on the given original signed cut. -/
structure FieldBasisColumns (A : NativePacketCut R embed u p X) where
  column : X → PortState P a
  read : ∀ i, (embed ∘ column i) = (A.gauge : ℂ) • A.chart.col i

namespace FieldBasisColumns

/-- The empty ordered word has its original one-dimensional column. -/
def empty : (NativePacketCut.empty R embed).FieldBasisColumns where
  column _ := 1
  read _ := by
    funext pins
    change embed (1 : K) = 1 * (1 : ℂ)
    rw [map_one,mul_one]

/-- The original Cat instruction juxtaposes the two physical
field columns and multiplies their chart lengths. -/
def tensor (F : A.FieldBasisColumns) (G : B.FieldBasisColumns) : (A.tensor B).FieldBasisColumns where
  column i := appendState (F.column i.1) (G.column i.2)
  read i := by
    funext pins
    let colours := (Fin.appendEquiv a b).symm pins
    have left := congrFun (F.read i.1) colours.1
    have right := congrFun (G.read i.2) colours.2
    change embed (F.column i.1 colours.1) = (A.gauge : ℂ) * A.chart colours.1 i.1 at left
    change embed (G.column i.2 colours.2) = (B.gauge : ℂ) * B.chart colours.2 i.2 at right
    change embed (F.column i.1 colours.1 * G.column i.2 colours.2) =
      ((A.gauge : ℂ) * (B.gauge : ℂ)) * (A.chart colours.1 i.1 * B.chart colours.2 i.2)
    rw [map_mul,left,right]
    ring

/-- The genuine Dual instruction uses the reversed original
basis column and the reciprocal gauge on the same physical
ports. Its only field correction is the stored squared gauge. -/
def dual (F : A.FieldBasisColumns) (G : A.SquaredGauge)
    (conjugate : K →+* K) (compatible : ∀ x, embed (conjugate x) = star (embed x)) :
    A.dual.FieldBasisColumns where
  column i pins := (G.factor : K)⁻¹ * conjugate (F.column i (pins ∘ Fin.rev))
  read i := by
    funext pins
    let initial := pins ∘ Fin.rev
    have source := congrFun (F.read i) initial
    change embed (F.column i initial) = (A.gauge : ℂ) * A.chart initial i at source
    change embed ((G.factor : K)⁻¹ * conjugate (F.column i initial)) =
      (↑(A.gauge⁻¹ : ℂˣ) : ℂ) * star (A.chart initial i)
    rw [Units.val_inv_eq_inv_val]
    have reciprocal : (star (A.gauge : ℂ) * (A.gauge : ℂ))⁻¹ * star (A.gauge : ℂ) = (A.gauge : ℂ)⁻¹ := by
      rw [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ (star_ne_zero.mpr A.gauge.ne_zero),mul_one]
    rw [map_mul,map_inv₀,compatible,G.read,source,star_mul,
      mul_comm (star (A.chart initial i)) (star (A.gauge : ℂ)),← mul_assoc,reciprocal]

end FieldBasisColumns

/-- Bending the cut preserves the exact field description of
the gauge, with the original squared field unit inverted. -/
def SquaredGauge.dual (G : A.SquaredGauge) : A.dual.SquaredGauge where
  factor := G.factor⁻¹
  read := by
    change embed (↑(G.factor⁻¹ : Kˣ) : K) =
      star (↑(A.gauge⁻¹ : ℂˣ) : ℂ) * (↑(A.gauge⁻¹ : ℂˣ) : ℂ)
    simp only [Units.val_inv_eq_inv_val]
    rw [map_inv₀,G.read,star_inv₀,_root_.mul_inv_rev,mul_comm]

end SymPlGH.TwoSorted.NativePacketCut
