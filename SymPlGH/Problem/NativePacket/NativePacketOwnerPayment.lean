module

public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Marked.MarkedOwnerPhysicalLiteralRead

/-!
# Exact owner payments on cuts with port currents

Physical seam order is retained under tensor product. Neutral owner
maps use the same marked witness and payment in either chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open CategoryTheory SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

namespace NativePacketCut.PaidMap

variable {a b c d : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {z : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
  {I J K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
  {A : NativePacketCut R embed u p I} {B : NativePacketCut R embed v q J}
  {C : NativePacketCut R embed w s K} {D : NativePacketCut R embed z t L}
  {f : Matrix J I ℂ} {g : Matrix L K ℂ}

/-- Place the original rectangles side by side with their ordered currents. -/
def tensor (F : A.PaidMap B f) (G : C.PaidMap D g) :
    (A.tensor C).PaidMap (B.tensor D) (f ⊗ₖ g) where
  placed := F.placed.parallel G.placed
  scale := F.scale * G.scale
  read := by
    rw [table_map_parallel, F.read, G.read]
    change _ = (A.tensor C).multiplier (B.tensor D) (F.scale * G.scale) •
      (orderedProductChart B.chart D.chart * (f ⊗ₖ g) * (orderedProductChart A.chart C.chart)ᴴ)
    rw [orderedProductChart_kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, Matrix.submatrix_smul]
    simp only [NativePacketCut.multiplier, NativePacketCut.tensor, Units.val_mul, map_mul]
    rw [mul_mul_mul_comm, ← Units.val_mul, div_mul_div_comm]
    rfl

/-- Equal supported matrices give the same original table after paying
both field factors. The common chart ratio cancels before comparing. -/
theorem table_crossMul {h : Matrix J I ℂ} (F : A.PaidMap B f) (G : A.PaidMap B h) (same : f = h) :
    (G.scale : P.field.K) • F.placed.table = (F.scale : P.field.K) • G.placed.table := by
  subst h
  ext y x
  apply embed.injective
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
  have first := congrFun (congrFun F.read y) x
  have second := congrFun (congrFun G.read y) x
  rw [Matrix.map_apply] at first second
  rw [first, second]
  simp only [NativePacketCut.multiplier, Matrix.smul_apply, smul_eq_mul]
  ring

end NativePacketCut.PaidMap

namespace MarkedOwnerCut

variable {A B : MarkedOwnerCut.Category R embed}
  {a : MeasuredCut A} {b : MeasuredCut B} {f : A ⟶ B}

/-- Keep the original neutral occupied identity as the projector on the physical cut. -/
def Chart.packetCut (J : Chart R embed A) (a : MeasuredCut A)
    (identity : LiteralPayment a a (𝟙 A)) : NativePacketCut R embed a.ports.shores 0 J.Index where
  chart := J.physicalMatrix a
  isometry := J.physicalMatrix_isometry a
  gauge := a.gauge
  projector := identity.marked
  projectorScale := identity.payment
  projectorRead := by
    simpa only [MeasuredCut.multiplier_same, Chart.read_id, Matrix.mul_one] using
      identity.table_inPhysicalCharts J J

/-- On neutral cuts a current-aware map with the given normalized
owner matrix recovers a literal owner payment. -/
def LiteralPayment.ofPacket (J : Chart R embed A) (K : Chart R embed B)
    (source : LiteralPayment a a (𝟙 A)) (target : LiteralPayment b b (𝟙 B))
    (x : (J.packetCut a source).PaidMap (K.packetCut b target) (J.read K f)) :
    LiteralPayment a b f where
  marked := x.placed
  payment := x.scale
  read := by
    let input := a.ports.numbering (Fin l ⊕ Fin r)
    let output := b.ports.numbering (Fin l ⊕ Fin r)
    change (x.placed.table.map embed).submatrix output input = _
    have read := congrArg (fun M => M.submatrix output input) x.read
    rw [J.fullRead_eq K f]
    change _ = a.multiplier b x.scale • (K.matrix * J.read K f * J.matrixᴴ)
    have scale : (J.packetCut a source).multiplier (K.packetCut b target) x.scale =
        a.multiplier b x.scale := rfl
    have restore : ((K.packetCut b target).chart * J.read K f *
        (J.packetCut a source).chartᴴ).submatrix output input = K.matrix * J.read K f * J.matrixᴴ := by
      change ((K.matrix.submatrix output.symm id) * J.read K f *
        (J.matrix.submatrix input.symm id)ᴴ).submatrix output input = _
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        Matrix.submatrix_mul _ _ _ id id Function.bijective_id]
      have output_restore : (K.matrix.submatrix output.symm id).submatrix output id = K.matrix := by
        ext i j
        change K.matrix (output.symm (output i)) j = K.matrix i j
        rw [output.symm_apply_apply]
      have input_restore : (J.matrixᴴ.submatrix id input.symm).submatrix id input = J.matrixᴴ := by
        ext i j
        change J.matrixᴴ i (input.symm (input j)) = J.matrixᴴ i j
        rw [input.symm_apply_apply]
      rw [output_restore, Matrix.submatrix_id_id, input_restore]
    refine read.trans ?_
    change (J.packetCut a source).multiplier (K.packetCut b target) x.scale •
      (((K.packetCut b target).chart * J.read K f * (J.packetCut a source).chartᴴ).submatrix output input) = _
    rw [scale, restore]

end MarkedOwnerCut
end SymPlGH.TwoSorted
