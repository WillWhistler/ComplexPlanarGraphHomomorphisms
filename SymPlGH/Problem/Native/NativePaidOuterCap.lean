module

public import SymPlGH.Problem.Native.NativePaidNormalizedColumn
public import SymPlGH.Problem.NativePacket.NativePacketPaidBend

/-!
# Pay an outer cap after the occupied read

The paid read projects onto the original occupied chart before
applying the physical cap. The original cap keeps its exact
normalized coefficients on that chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent} {t : Fin m → R.PortCurrent}
  {emb : P.field.K →+* ℂ} {A : NativePacketCut R emb u p X} (B : NativePacketCut R emb v t Y)
  (C : MarkedRectangularOperator R v (Fin.elim0 : Fin 0 → Bool) t 0)

local notation "Colour" => Fin l ⊕ Fin r

/-- The actual cap read on the original occupied coordinates,
including the original chart length. -/
def occupiedOuterCap : Matrix Unit Y ℂ :=
  Matrix.of fun _ j => (B.gauge : ℂ) * (C.table.map emb * B.chart) (Fin.elim0 : Fin 0 → Colour) j

theorem occupiedOuterCap_full :
    (emptyPacketChart * occupiedOuterCap B C) = (B.gauge : ℂ) • (C.table.map emb * B.chart) := by
  ext x j
  have pin : x = (Fin.elim0 : Fin 0 → Colour) := Subsingleton.elim _ _
  subst x
  rw [Matrix.mul_apply,Fintype.sum_unique]
  simp only [emptyPacketChart,Matrix.of_apply,occupiedOuterCap,one_mul,Matrix.smul_apply,smul_eq_mul]

variable {B}

/-- Restrict the actual outer cap by the paid incoming read. Its
field multiplier is precisely that of the original paid read. -/
def PaidMap.finishWithOuterCap {f : Matrix Y X ℂ} (F : A.PaidMap B f) :
    A.PaidMap (empty R emb) (occupiedOuterCap B C * f) where
  placed := F.placed.series C
  scale := F.scale
  read := by
    rw [table_map_series,F.read,Matrix.mul_smul]
    change (emb (F.scale : P.field.K) * (↑(B.gauge/A.gauge : ℂˣ) : ℂ)) •
        (C.table.map emb * (B.chart * f * A.chartᴴ)) =
      (emb (F.scale : P.field.K) * (↑(1/A.gauge : ℂˣ) : ℂ)) •
        (emptyPacketChart * (occupiedOuterCap B C * f) * A.chartᴴ)
    rw [← Matrix.mul_assoc emptyPacketChart,occupiedOuterCap_full,Matrix.smul_mul,Matrix.smul_mul,smul_smul]
    have unit : (emb (F.scale : P.field.K) * (↑(1/A.gauge : ℂˣ) : ℂ)) * (B.gauge : ℂ) =
        emb (F.scale : P.field.K) * (↑(B.gauge/A.gauge : ℂˣ) : ℂ) := by
      rw [one_div,Units.val_inv_eq_inv_val,Units.val_div_eq_div_val,div_eq_mul_inv]
      ring
    rw [unit]
    simp only [Matrix.mul_assoc]

end SymPlGH.TwoSorted.NativePacketCut
