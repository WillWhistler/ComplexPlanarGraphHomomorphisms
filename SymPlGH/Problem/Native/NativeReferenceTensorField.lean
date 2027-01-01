module

public import SymPlGH.Problem.Native.NativeJointReferencePassage
public import SymPlGH.Problem.Native.NativeReferenceLinearFieldRead

/-!
# Fixed field coordinates of a joint reference read

Each component read has a fixed exact table on the original
fine word. The occupied carrier contributes its original field
projector, and the whole read retains the physical seam order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Kronecker

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
local notation "Colour" => Fin l ⊕ Fin r

/-- The field tensor uses the original order of both fine port intervals. -/
def orderedFieldTensor {F : Type*} [Mul F] (first : Matrix (Fin b → Colour) (Fin a → Colour) F)
    (second : Matrix (Fin d → Colour) (Fin c → Colour) F) :
    Matrix (Fin (b+d) → Colour) (Fin (a+c) → Colour) F :=
  (first ⊗ₖ second).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm

/-- Tensoring the ordered charts retains the same field embedding. -/
theorem orderedFieldTensor_map (first : Matrix (Fin b → Colour) (Fin a → Colour) P.field.K)
    (second : Matrix (Fin d → Colour) (Fin c → Colour) P.field.K) :
    (orderedFieldTensor first second).map emb = orderedFieldTensor (first.map emb) (second.map emb) := by
  ext y x
  exact map_mul emb _ _

namespace NativePacketCut

variable {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {z : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
  {U V W Z : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]

/-- Multiplying the two endpoint gauge ratios gives the gauge ratio
for the full fine reference bundle. -/
theorem linearTable_tensor (A : NativePacketCut R emb u p U) (B : NativePacketCut R emb v q V)
    (C : NativePacketCut R emb w s W) (D : NativePacketCut R emb z t Z)
    (f : Matrix V U ℂ) (g : Matrix Z W ℂ) :
    (A.tensor C).linearTable (B.tensor D) (f ⊗ₖ g) = orderedFieldTensor (A.linearTable B f) (C.linearTable D g) := by
  unfold linearTable orderedFieldTensor
  change (((B.gauge * D.gauge) / (A.gauge * C.gauge) : ℂˣ) : ℂ) •
    (orderedProductChart B.chart D.chart * (f ⊗ₖ g) * (orderedProductChart A.chart C.chart)ᴴ) = _
  rw [orderedProductChart_kronecker,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]
  have ratio : (↑((B.gauge * D.gauge) / (A.gauge * C.gauge)) : ℂ) =
      (↑(B.gauge / A.gauge) * ↑(D.gauge / C.gauge) : ℂ) := by
    rw [← Units.val_mul,div_mul_div_comm]
  rw [ratio]
  rfl

/-- Recover the exact identity reading of an occupied carrier from
its existing original projector and nonzero field factor. -/
def fieldIdentity (A : NativePacketCut R emb u p U) : Matrix (Fin a → Colour) (Fin a → Colour) P.field.K :=
  ((A.projectorScale⁻¹ : P.field.Kˣ) : P.field.K) • A.projector.table

/-- The identity used for the linear comparison is precisely the
original occupied projector divided by its original field scale. -/
theorem fieldIdentity_map (A : NativePacketCut R emb u p U) :
    A.fieldIdentity.map emb = A.linearTable A (1 : Matrix U U ℂ) := by
  have scaled : A.projector.table.map emb = emb (A.projectorScale : P.field.K) •
      A.linearTable A (1 : Matrix U U ℂ) := (PaidMap.identity A).table_eq_scale_linearTable
  have keep : A.fieldIdentity.map emb = emb ((A.projectorScale⁻¹ : P.field.Kˣ) : P.field.K) •
      A.projector.table.map emb := by
    ext y x
    exact map_mul emb _ _
  rw [keep,scaled,smul_smul,← map_mul,← Units.val_mul,inv_mul_cancel,Units.val_one,map_one,one_smul]

end NativePacketCut

namespace TypedMarkedReferenceComparison

variable {Source : Type*} {start stop : Source} {A B : Source → NativeReferenceChart R emb}
  {compare : ∀ i, Matrix (B i).Label (A i).Label ℂ}

end TypedMarkedReferenceComparison

end SymPlGH.TwoSorted
