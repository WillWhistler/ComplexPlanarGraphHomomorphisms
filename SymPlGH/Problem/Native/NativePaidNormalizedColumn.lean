module

public import SymPlGH.Problem.NativeSource.NativeSourceOneSegmentRoster

/-!
# Column read of a paid occupied map with both physical gauges

The occupied isometry cancels the source read. The exact field
payment remains together with the target chart length.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r m n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin m → Bool} {v : Fin n → Bool} {p : Fin m → R.PortCurrent} {q : Fin n → R.PortCurrent}
  {emb : P.field.K →+* ℂ} {A : NativePacketCut R emb u p X} {B : NativePacketCut R emb v q Y}
  {f : Matrix Y X ℂ} (F : A.PaidMap B f)

/-- The field receipt times the normalized target column, for
an actual source coordinate on the occupied cut. -/
theorem normalized_column (i : X) :
    F.placed.table.map emb *ᵥ ((A.gauge : ℂ) • A.chart.col i) =
      emb (F.scale : P.field.K) • ((B.gauge : ℂ) • (B.chart * f).col i) := by
  have dual : A.chartᴴ *ᵥ A.chart.col i = Pi.single i 1 := by
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,A.isometry,Matrix.one_mulVec]
  have gain : (A.gauge : ℂ) * (A.multiplier B F.scale) = emb (F.scale : P.field.K) * (B.gauge : ℂ) := by
    change (A.gauge : ℂ) * (emb (F.scale : P.field.K) * (↑(B.gauge / A.gauge : ℂˣ) : ℂ)) = _
    calc
      _ = emb (F.scale : P.field.K) * (↑((B.gauge / A.gauge) * A.gauge : ℂˣ) : ℂ) := by
        rw [Units.val_mul]
        ring
      _ = _ := by rw [div_mul_cancel]
  rw [Matrix.mulVec_smul,F.read,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,dual,Matrix.mulVec_single_one,
    smul_smul,smul_smul,gain]

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
