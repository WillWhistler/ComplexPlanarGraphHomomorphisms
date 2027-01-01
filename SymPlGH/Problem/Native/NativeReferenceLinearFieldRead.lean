module

public import SymPlGH.Problem.Native.NativeTypedReferencePath

/-!
# Fixed linear comparison of two original reference tables

The before and after placements use the original field tables.
The endpoint comparisons act on these tables as fixed linear
maps, including the case of an outer regular projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
local notation "Colour" => Fin l ⊕ Fin r

namespace NativePacketCut

variable {a b c : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {t : Fin c → R.PortCurrent}
  {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  (A : NativePacketCut R emb u p X) (B : NativePacketCut R emb v q Y) (C : NativePacketCut R emb w t Z)

/-- A fixed linear read in the original physical coordinates,
with the exact unit ratio from the two chart gauges. -/
def linearTable (f : Matrix Y X ℂ) : Matrix (Fin b → Colour) (Fin a → Colour) ℂ :=
  ((B.gauge / A.gauge : ℂˣ) : ℂ) • (B.chart * f * A.chartᴴ)

/-- Composing fixed linear reads uses the shared occupied chart
once and the two outside field gauges. -/
theorem linearTable_mul (f : Matrix Y X ℂ) (g : Matrix Z Y ℂ) :
    (B.linearTable C g) * (A.linearTable B f) = A.linearTable C (g*f) := by
  unfold linearTable
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have gauges := congrArg (fun a : ℂˣ => (a : ℂ)) (div_mul_div_cancel C.gauge B.gauge A.gauge)
  rw [Units.val_mul] at gauges
  rw [gauges]
  apply congrArg ((↑(C.gauge / A.gauge) : ℂ) • ·)
  calc
    _ = C.chart * (g * ((B.chartᴴ * B.chart) * (f * A.chartᴴ))) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [B.isometry,Matrix.one_mul]; simp only [Matrix.mul_assoc]

variable {A B}

/-- The original palette realizes this linear table with the
given nonzero field multiplier. -/
theorem PaidMap.table_eq_scale_linearTable {f : Matrix Y X ℂ} (G : A.PaidMap B f) :
    G.placed.table.map emb = emb (G.scale : P.field.K) • A.linearTable B f := by
  rw [G.read,linearTable,smul_smul]
  rfl

end NativePacketCut

namespace TypedMarkedReferenceComparison

variable {Source : Type*} {A B : Source → NativeReferenceChart R emb}
  {compare : ∀ s, Matrix (B s).Label (A s).Label ℂ} {start stop : Source}

end TypedMarkedReferenceComparison

end SymPlGH.TwoSorted
