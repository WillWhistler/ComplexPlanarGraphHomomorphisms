module

public import SymPlGH.Even.Record.OpenedActionReader
public import SymPlGH.Evaluation.Frames.SlotResolutionAlgebraic
public import SymPlGH.Core.Physical.PhysicalTupleProjectionAlgebraic

/-!
# The slot images have algebraic entries

Lemma 15.7 (preamble: the exact field contains the entries of the record), Lemma 13.19. For a
code family with algebraic crossings, the fused slot points have algebraic entries (they are the
regular projection of exchanges of the unit cable with a basis point, all algebraic), and so have
their compressions by algebraic coordinates (`slotIdem_algebraic`). This is the algebraicity of the
images of the points at the slots, the entries `z` of the opened readers that the lift of the record to
an exact field must cover (`exists_lift_laws_opensAction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- The entries of a product of algebraic matrices are algebraic. -/
theorem alg_matMul {X Y W : Type} [Fintype Y] {M : Matrix X Y ℂ} {N : Matrix Y W ℂ}
    (hM : ∀ i j, IsAlgebraic ℚ (M i j)) (hN : ∀ i j, IsAlgebraic ℚ (N i j)) (i : X) (k : W) :
    IsAlgebraic ℚ ((M * N) i k) := by
  rw [Matrix.mul_apply]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).sum_mem fun s _ =>
    mem_algebraicClosure_iff.mpr ((hM i s).mul (hN s k)))

/-- The entries one and zero are algebraic. -/
theorem alg_ite01 (p : Prop) [Decidable p] : IsAlgebraic ℚ (if p then (1 : ℂ) else 0) := by
  split
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- **The fused slot points have algebraic entries** when the crossings of the family do. -/
theorem fusedSlotPoint_algebraic (alg : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y)) {n : ℕ} (c : F.Pt)
    (i : Fin (n + 2)) (v : Fin (n + 2) → F.Pt) : IsAlgebraic ℚ (F.fusedSlotPoint c i v ()) := by
  have hR : ∀ x y, IsAlgebraic ℚ (F.fR x y) := fun _ _ => F.fusedCross_algebraic alg _ _
  have hP : ∀ u w, IsAlgebraic ℚ (F.fQ n u w) := F.fQ_algebraic alg n
  have hρ := physicalExchangeRepresentation_algebraic (n := n + 1) F.fR F.fR_square F.fR_braid hR
    (Equiv.swap (Fin.last (n + 1)) i)
  have hcable : ∀ u w,
      IsAlgebraic ℚ (horizontalCableMatrix (cableUnitMatrix (C := F.Pt) (n + 1))
        (1 : Matrix (Fin 1 → F.Pt) (Fin 1 → F.Pt) ℂ) u w) := by
    intro u w
    simp only [horizontalCableMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, cableUnitMatrix,
      Matrix.of_apply, one_mul]
    exact alg_ite01 _
  have hpt : ∀ u (t : Unit), IsAlgebraic ℚ (oneWireBasisPoint (fun _ : Fin 1 => c) u t) := fun u t =>
    alg_ite01 _
  change IsAlgebraic ℚ ((physicalRegularSlotMap (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    F.fR_natural i * oneWireBasisPoint (fun _ => c)) v ())
  unfold physicalRegularSlotMap
  exact alg_matMul (alg_matMul hP (alg_matMul hρ hcable)) hpt v ()

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The coordinate idempotents of the slots have algebraic entries** for algebraic crossings and
algebraic coordinates of the slot resolution. -/
theorem slotIdem_algebraic (alg : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))
    (hι : ∀ x i, IsAlgebraic ℚ (R.ι x i)) (s : σ) (i : Fin (F.slotCount sort s)) (x : F.X s) (t : Fin k) :
    IsAlgebraic ℚ (slotIdem R s i x t) := by
  have star_alg : ∀ i x, IsAlgebraic ℚ ((R.ι)ᴴ i x) := fun i x =>
    (hι x i).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
  have hJ0 : ∀ v a, IsAlgebraic ℚ (F.sectorMat sort v a) := fun v a => by
    show IsAlgebraic ℚ (if v = F.sectorEmb sort a then (1 : ℂ) else 0)
    exact alg_ite01 _
  have hJ : ∀ a v, IsAlgebraic ℚ ((F.sectorMat sort)ᴴ a v) := fun a v =>
    (hJ0 v a).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
  exact alg_matMul star_alg (alg_matMul hJ (fun v u => fusedSlotPoint_algebraic alg _ _ v)) t ()

end SymPlGH.Even.Record
