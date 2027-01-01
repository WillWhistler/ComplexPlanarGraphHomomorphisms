module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassRangeRead
public import SymPlGH.Evaluation.Odd.Fine.PairOpenedColumns
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The transported passage moves the bundle columns of the centre past the letter (Lemma 15.17)

Lemma 15.17 (the half-passages of the bundles through `V` and `Vᵛ`), Lemma 15.17 (the bundle
columns over the whole old reference), Lemmas 13.19 and 13.25.

* `cmp_mul_whiskerRight_compCol`: for a regular frame matrix `M` whose compression commutes with the left
  multiplications, the compression of `M` after a bundle column tensored with a carrier is the sum of the bundle
  columns tensored on the left through the compressed passage, beside blocks `B_{a' a}`, as soon as `M` moves the
  columns depending only on the labels of the last two slots in the same way. Both sides are left linear; at the
  unit, the left side is `M` applied to the column (the regular projection passes `M`), the right side is the
  passage of the frame applied to the columns, read at the last two slots (`PairOpened.ltensor`).
* `passMovesColumns_of_read`: at the cell, the transported cut passage moves the bundle columns of the centre past
  the letter by the blocks of the passage of the code of the centre through the record letter
  (`PassMovesColumns`), from the reading of the cut passage on the range columns and the identification of that
  passage with the compressed half-passage of the code.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open scoped Kronecker

section Generic

without_info_trees
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k)

/-- **The rows of the passage of the frame through a carrier sum to the identity** (the unit passes the carrier). -/
theorem framePassage_rowSum {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) {N : ℕ} (s : Fin N → σ)
    (y' : Y) (a : F.Tup s) (y : Y) : ∑ c, F.framePassage P s (y', a) (c, y) = if y' = y then 1 else 0 := by
  have h := congrFun (congrFun (cableBlocks_rowSum (fun i => P.pass (s i)) (fun i => (P.magic (s i)).rowSum) a)
    y') y
  simp only [Matrix.sum_apply, Matrix.one_apply] at h
  exact h

without_info_trees
variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- The unit of the compressed frame beside a label `y` of a carrier, as a column. -/
def regUnitAt (y : Y) : Matrix (Fin k × Y) Unit ℂ :=
  Matrix.of fun p _ => if p.2 = y then R.unitCol p.1 () else 0

/-- The unit of the frame beside a label `y` of a carrier, as a column. -/
def frameUnitAt (F : CodeFamily σ) {N : ℕ} (sort : Fin N → σ) (y : Y) : Matrix (F.Tup sort × Y) Unit ℂ :=
  Matrix.of fun p _ => if p.2 = y then 1 else 0

/-- The column of `f` at `z` and `y` is the column of `f` applied to the regular unit at `y`. -/
theorem fcol_eq_mul_regUnitAt (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) (z : Z) (y : Y) (x : Fin k) (u : Unit) :
    fcol R.unitCol f z y x u = (f * regUnitAt R y) (x, z) u := by
  simp only [fcol, Fine.blockAt, regUnitAt, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Left-linear maps are determined by their values at the units beside the labels.** -/
theorem leftLin_ext_regUnitAt {f g : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : LeftLin (F.compMulOf sort R.ι) f)
    (hg : LeftLin (F.compMulOf sort R.ι) g)
    (h : ∀ y, (f * regUnitAt R y : Matrix (Fin k × Z) Unit ℂ) = g * regUnitAt R y) : f = g := by
  rw [eq_sum_frobRight R.specialDaggerFrobenius hf, eq_sum_frobRight R.specialDaggerFrobenius hg]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  congr 2
  ext x u
  rw [fcol_eq_mul_regUnitAt, fcol_eq_mul_regUnitAt]
  exact congrFun (congrFun (h y) (x, z)) u

/-- The lifted regular unit at `y` is the range projection of `ι`, beside the identity, applied to
    the frame unit at `y`. -/
theorem regUnitAt_lift (y : Y) :
    ((R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * regUnitAt R y : Matrix (F.Tup sort × Y) Unit ℂ) =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * frameUnitAt F sort y := by
  ext ⟨x, y'⟩ u
  simp only [regUnitAt, frameUnitAt, CodeFamily.SlotResolution.unitCol, CodeFamily.frameUnit, Matrix.mul_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, mul_one, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hy : y' = y
  · subst hy
    simp only [ite_true, Finset.mul_sum]
    exact Finset.sum_comm
  · simp [hy]

/-- **A regular frame matrix compresses, at the unit, to its value at the unit of the frame.** -/
theorem cmp_mul_regUnitAt {Yb : Type} [Fintype Yb] [DecidableEq Yb] {X : Matrix (F.Tup sort × Yb) (F.Tup sort × Y) ℂ}
    (hX : FrameBank.Regular (R := R) X) (y : Y) :
    (FrameBank.cmp (R := R) X * regUnitAt R y : Matrix (Fin k × Yb) Unit ℂ) =
      (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (X * frameUnitAt F sort y) := by
  have hιQ : (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) =
      R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, R.iso, Matrix.one_mul, Matrix.mul_one]
  unfold FrameBank.Regular at hX
  calc FrameBank.cmp (R := R) X * regUnitAt R y
      = (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (X * ((R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * regUnitAt R y)) := by
        simp only [FrameBank.cmp, Matrix.mul_assoc]
    _ = (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * ((X * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) * frameUnitAt F sort y) := by
        rw [regUnitAt_lift, Matrix.mul_assoc X]
    _ = (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (X * frameUnitAt F sort y)) := by
        rw [hX, Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc, hιQ]

/-- The opened right whiskering by `T` is the right tensor matrix with `T`. -/
theorem openWhiskerRight_eq_rtensorMat {X' : Type} [Fintype X'] [DecidableEq X'] (T : Type) [DecidableEq T]
    (g : Matrix (X' × Z) (X' × Y) ℂ) : openWhiskerRight T g = rtensorMat g T := by
  ext p q
  simp only [openWhiskerRight, rtensorMat, Matrix.of_apply, Matrix.one_apply]

without_info_trees
variable {Wb WU W0 H : Type} [Fintype Wb] [DecidableEq Wb] [Fintype WU] [DecidableEq WU] [Fintype W0]
  [DecidableEq W0] [Fintype H]

/-- A right tensor of a frame column applied to the frame unit. -/
theorem rtensorMat_frameCol_mul_frameUnitAt (v : WU → F.Tup (lastTwo sort) → ℂ) (w₀ : W0) (wb : Wb) :
    (rtensorMat (lastPairCol (W := W0) sort v) Wb * frameUnitAt F sort (w₀, wb) :
        Matrix (F.Tup sort × (WU × Wb)) Unit ℂ) =
      Matrix.of fun p _ => if p.2.2 = wb then v p.2.1 (cellTup F sort p.1) else 0 := by
  ext ⟨x, z, wb'⟩ u
  have e : (rtensorMat (lastPairCol (W := W0) sort v) Wb * frameUnitAt F sort (w₀, wb)) (x, z, wb') u =
      ∑ x', lastPairCol (W := W0) sort v (x, z) (x', w₀) * (if wb' = wb then 1 else 0) := by
    simp only [rtensorMat, frameUnitAt, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Prod.mk.injEq]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_eq_single w₀ (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [hb]) (by simp),
      Finset.sum_eq_single wb (fun c _ hc => by simp [hc]) (by simp)]
    simp
  rw [e, ← Finset.sum_mul, sum_frameCol, Matrix.of_apply]
  split_ifs <;> simp

/-- The beside swap applied to a regular unit. -/
theorem besideSwap_mul_regUnitAt [Subsingleton W0] (M : Matrix Wb Wb ℂ) (w₀ : W0) (wb : Wb) :
    (besideSwap (Fin k) W0 M * regUnitAt R (w₀, wb) : Matrix (Fin k × (Wb × W0)) Unit ℂ) =
      ∑ w'', M w'' wb • regUnitAt R (w'', w₀) := by
  ext ⟨x, w'', w₀'⟩ u
  have e : w₀' = w₀ := Subsingleton.elim _ _
  subst e
  simp only [besideSwap, regUnitAt, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq,
    mul_ite, mul_zero, ite_mul, zero_mul, one_mul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- A left tensor of a frame column applied to the frame unit. -/
theorem ltensorMat_frameCol_mul_frameUnitAt (P : F.Carrier Wb) (v : WU → F.Tup (lastTwo sort) → ℂ) (w'' : Wb)
    (w₀ : W0) :
    (ltensorMat (F.framePassage P sort) (lastPairCol (W := W0) sort v) * frameUnitAt F sort (w'', w₀) :
        Matrix (F.Tup sort × (Wb × WU)) Unit ℂ) =
      Matrix.of fun p _ => ∑ t₂, star (F.framePassage P (lastTwo sort) (w'', t₂) (cellTup F sort p.1, p.2.1)) *
        v p.2.2 t₂ := by
  ext ⟨x, wb', z⟩ u
  have hpo := (pairOpened_frameCol (W := W0) sort v).ltensor P
  have hs := hpo.sum_cellTup x (wb', z) (w'', w₀) (fun _ => 1)
  simp only [mul_one] at hs
  have e1 : (ltensorMat (F.framePassage P sort) (lastPairCol (W := W0) sort v) * frameUnitAt F sort (w'', w₀))
      (x, wb', z) u =
      ∑ x', ltensorMat (F.framePassage P sort) (lastPairCol (W := W0) sort v) (x, (wb', z)) (x', (w'', w₀)) := by
    simp only [frameUnitAt, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [e1, hs, Matrix.of_apply, ltensorMat_eq_openWhiskerLeft]
  simp only [openWhiskerLeft_apply]
  have hrow := framePassage_rowSum P (lastTwo sort)
  calc ∑ t₀, ∑ t₁, ∑ s, ∑ s', star (F.framePassage P (lastTwo sort) (t₁, s) (cellTup F sort x, wb')) *
        lastPairCol (W := W0) (n := 0) (lastTwo sort) v (s, z) (s', w₀) *
          F.framePassage P (lastTwo sort) (t₁, s') (t₀, w'')
      = ∑ t₁, ∑ s, ∑ s', star (F.framePassage P (lastTwo sort) (t₁, s) (cellTup F sort x, wb')) *
          lastPairCol (W := W0) (n := 0) (lastTwo sort) v (s, z) (s', w₀) * (if t₁ = w'' then 1 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [← hrow t₁ s' w'', Finset.mul_sum]
    _ = ∑ s, star (F.framePassage P (lastTwo sort) (w'', s) (cellTup F sort x, wb')) *
          ∑ s', lastPairCol (W := W0) (n := 0) (lastTwo sort) v (s, z) (s', w₀) := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        exact sum_frameCol (n := 0) (lastTwo sort) v s z w₀

/-- The comparison of a reindexed matrix. -/
theorem cmp_submatrix_prodMap {Ya Yb Ya' Yb' : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    [Fintype Ya'] [DecidableEq Ya'] [Fintype Yb'] [DecidableEq Yb'] (M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ)
    (fb : Yb' → Yb) (fa : Ya' → Ya) :
    (FrameBank.cmp (R := R) M).submatrix (Prod.map id fb) (Prod.map id fa) =
      FrameBank.cmp (R := R) (M.submatrix (Prod.map id fb) (Prod.map id fa)) := by
  ext ⟨t, p⟩ ⟨t', q⟩
  simp only [FrameBank.cmp, Matrix.submatrix_apply, Prod.map, id, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]

/-- Regular maps are closed under reindexing. -/
theorem regular_submatrix_prodMap {Ya Yb Ya' Yb' : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    [Fintype Ya'] [DecidableEq Ya'] [Fintype Yb'] [DecidableEq Yb'] {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    (hM : FrameBank.Regular (R := R) M) (fb : Yb' → Yb) (fa : Ya' → Ya) :
    FrameBank.Regular (R := R) (M.submatrix (Prod.map id fb) (Prod.map id fa)) := by
  unfold FrameBank.Regular at hM ⊢
  ext ⟨x, p⟩ ⟨x', q⟩
  have h := congrFun (congrFun hM (x, fb p)) (x', fa q)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simp only [Matrix.submatrix_apply, Prod.map, id, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact h

/-- **The passage of the frame through a carrier beside the unit carrier** is the passage through the carrier. -/
theorem framePassage_tensor_unitC_apply {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) {N : ℕ}
    (s : Fin N → σ) (y : Y) (A C : F.Tup s) (y' : Y) :
    F.framePassage (P.tensor (CodeFamily.Carrier.unitC F)) s ((y, ()), A) (C, (y', ())) =
      F.framePassage P s (y, A) (C, y') := by
  have h := congrFun (congrFun (framePassage_hom_block (CodeFamily.Carrier.hom_rightUnitor P) s A C) y) (y', ())
  simp only [Matrix.mul_apply, CodeFamily.Carrier.rightUnitorMat, Matrix.of_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [Finset.sum_eq_single y (fun c _ hc => by simp [hc]) (by simp)] at h
  simp only [ite_true, Fintype.sum_unique] at h
  exact h.symm

/-- **A regular frame matrix moving the columns constant before the last two slots past a carrier moves the bundle
columns**: the compression of `M` after a bundle column tensored with the carrier is the sum of the bundle columns
tensored on the left through the compressed passage of the carrier, beside the blocks `B_{a' a}`. -/
theorem cmp_mul_whiskerRight_compCol [Subsingleton W0]
    (Mb : Matrix (F.Tup sort × (Wb × WU)) (F.Tup sort × (WU × Wb)) ℂ) (hreg : FrameBank.Regular (R := R) Mb)
    (hL : LeftLin (F.compMulOf sort R.ι) (FrameBank.cmp (R := R) Mb)) (P : F.Carrier Wb)
    (r : H → F.Tup (lastTwo sort) × WU → ℂ) (blk : H → H → Matrix Wb Wb ℂ)
    (hsum : ∀ a x wb' yU wb, ∑ x', ∑ z, Mb (x, (wb', yU)) (x', (z, wb)) * r a (cellTup F sort x', z) =
      ∑ a', ∑ w'', ∑ t₂, blk a' a w'' wb * star (F.framePassage P (lastTwo sort) (w'', t₂) (cellTup F sort x, wb')) *
        r a' (t₂, yU))
    (a : H) :
    FrameBank.cmp (R := R) Mb * openWhiskerRight Wb (lastPairCompCol (W := W0) R fun z t => r a (t, z)) =
      ∑ a', openWhiskerLeft (F.compPass P sort R.ι) (lastPairCompCol (W := W0) R fun z t => r a' (t, z)) *
        besideSwap (Fin k) W0 (blk a' a) := by
  have laws := R.specialDaggerFrobenius
  have hcu := R.compPass_unitary' P
  have hcolL : ∀ a', LeftLin (F.compMulOf sort R.ι) (lastPairCompCol (W := W0) R fun z t => r a' (t, z)) :=
    fun a' => leftLin_sum _ _ fun y _ => leftLin_sum _ _ fun z _ => leftLin_frobRight_kron laws _ z y
  have hcol : ∀ a', (lastPairCompCol (W := W0) R fun z t => r a' (t, z)) =
      FrameBank.cmp (R := R) (lastPairCol (W := W0) sort fun z t => r a' (t, z)) :=
    fun a' => (cmp_frameCol R _).symm
  have hreg' : ∀ a', FrameBank.Regular (R := R) (lastPairCol (W := W0) sort fun z t => r a' (t, z)) :=
    fun a' => regular_frameCol R _
  refine leftLin_ext_regUnitAt R (leftLin_mul (leftLin_openWhiskerRight (hcolL a)) hL)
    (leftLin_sum _ _ fun a' _ => leftLin_mul (leftLin_besideSwap _ _)
      (leftLin_openWhiskerLeft laws hcu.1 hcu.2 (R.compPass_mul' P) (hcolL a'))) ?_
  rintro ⟨w₀, wb⟩
  have hl : ∀ a', openWhiskerLeft (F.compPass P sort R.ι) (lastPairCompCol (W := W0) R fun z t => r a' (t, z)) =
      FrameBank.cmp (R := R)
        (ltensorMat (F.framePassage P sort) (lastPairCol (W := W0) sort fun z t => r a' (t, z))) := by
    intro a'
    rw [hcol, ← ltensorMat_eq_openWhiskerLeft]
    exact FrameBank.cmp_ltensor (R := R) _ (R.comm P) (hreg' a')
  have hLHS : ((FrameBank.cmp (R := R) Mb * openWhiskerRight Wb (lastPairCompCol (W := W0) R fun z t => r a (t, z)) :
        Matrix (Fin k × (Wb × WU)) (Fin k × (W0 × Wb)) ℂ) * regUnitAt R (w₀, wb) :
        Matrix (Fin k × (Wb × WU)) Unit ℂ) =
      (R.ιᴴ ⊗ₖ (1 : Matrix (Wb × WU) (Wb × WU) ℂ)) *
        (Mb * (rtensorMat (lastPairCol (W := W0) sort fun z t => r a (t, z)) Wb * frameUnitAt F sort (w₀, wb) :
          Matrix (F.Tup sort × (WU × Wb)) Unit ℂ) : Matrix (F.Tup sort × (Wb × WU)) Unit ℂ) := by
    rw [hcol, openWhiskerRight_eq_rtensorMat, ← FrameBank.cmp_rtensor,
      FrameBank.cmp_mul (FrameBank.regular_rtensor (hreg' a) Wb),
      cmp_mul_regUnitAt R (FrameBank.regular_mul (FrameBank.regular_rtensor (hreg' a) Wb) hreg), Matrix.mul_assoc]
  have hRHS : ((∑ a', (openWhiskerLeft (F.compPass P sort R.ι) (lastPairCompCol (W := W0) R fun z t => r a' (t, z)) *
        besideSwap (Fin k) W0 (blk a' a) : Matrix (Fin k × (Wb × WU)) (Fin k × (W0 × Wb)) ℂ)) *
        regUnitAt R (w₀, wb) : Matrix (Fin k × (Wb × WU)) Unit ℂ) =
      (R.ιᴴ ⊗ₖ (1 : Matrix (Wb × WU) (Wb × WU) ℂ)) * ∑ a', ∑ w'', blk a' a w'' wb •
        (ltensorMat (F.framePassage P sort) (lastPairCol (W := W0) sort fun z t => r a' (t, z)) *
          frameUnitAt F sort (w'', w₀) : Matrix (F.Tup sort × (Wb × WU)) Unit ℂ) := by
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Matrix.mul_assoc, besideSwap_mul_regUnitAt, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun w'' _ => ?_
    rw [Matrix.mul_smul, Matrix.mul_smul, hl,
      cmp_mul_regUnitAt R (FrameBank.regular_ltensor (R := R) _ (R.comm P) (hreg' a'))]
  have hmid : (R.ιᴴ ⊗ₖ (1 : Matrix (Wb × WU) (Wb × WU) ℂ)) *
        (Mb * (rtensorMat (lastPairCol (W := W0) sort fun z t => r a (t, z)) Wb * frameUnitAt F sort (w₀, wb) :
          Matrix (F.Tup sort × (WU × Wb)) Unit ℂ) : Matrix (F.Tup sort × (Wb × WU)) Unit ℂ) =
      (R.ιᴴ ⊗ₖ (1 : Matrix (Wb × WU) (Wb × WU) ℂ)) * ∑ a', ∑ w'', blk a' a w'' wb •
        (ltensorMat (F.framePassage P sort) (lastPairCol (W := W0) sort fun z t => r a' (t, z)) *
          frameUnitAt F sort (w'', w₀) : Matrix (F.Tup sort × (Wb × WU)) Unit ℂ) := by
    congr 1
    ext ⟨x, wb', yU⟩ u
    rw [rtensorMat_frameCol_mul_frameUnitAt]
    simp only [ltensorMat_frameCol_mul_frameUnitAt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum a x wb' yU wb]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun w'' _ => Finset.sum_congr rfl fun t₂ _ => ?_
    ring
  exact hLHS.trans (hmid.trans hRHS.symm)

/-- **The bundle columns moved past a letter, from the reading at the last two slots**: the form of
`cmp_mul_whiskerRight_compCol` for a member opened by the slots before the last two, on coordinates `fb`, `fa` of the
pairs of labels, beside a letter whose carrier is followed by the unit carrier. -/
theorem cmp_submatrix_mul_whiskerRight_compCol {Wl Yb Ya : Type} [Fintype Wl] [DecidableEq Wl] [Fintype Yb]
    [DecidableEq Yb] [Fintype Ya] [DecidableEq Ya] [Subsingleton W0]
    (Mb : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) (hreg : FrameBank.Regular (R := R) Mb)
    {f₂ : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ} (hpo : PairOpened sort Mb f₂)
    (fb : (Wl × Unit) × WU → Yb) (fa : WU × (Wl × Unit) → Ya)
    (hL : LeftLin (F.compMulOf sort R.ι) (FrameBank.cmp (R := R) (Mb.submatrix (Prod.map id fb) (Prod.map id fa))))
    (Pl : F.Carrier Wl) (r : H → F.Tup (lastTwo sort) × WU → ℂ) (blk : H → H → Matrix (Wl × Unit) (Wl × Unit) ℂ)
    (Cp : Matrix (Wl × H) (H × Wl) ℂ) (hblk : ∀ y'' y a' a, blk a' a (y'', ()) (y, ()) = Cp (y'', a') (a, y))
    (hP2 : ∀ a t (y₁ y : Wl) yU, ∑ t', ∑ z, f₂ (t, fb ((y₁, ()), yU)) (t', fa (z, (y, ()))) * r a (t', z) =
      ∑ a', ∑ y'', ∑ t₂, Cp (y'', a') (a, y) * star (F.framePassage Pl (lastTwo sort) (y'', t₂) (t, y₁)) *
        r a' (t₂, yU))
    (a : H) :
    FrameBank.cmp (R := R) (Mb.submatrix (Prod.map id fb) (Prod.map id fa)) *
        openWhiskerRight (Wl × Unit) (lastPairCompCol (W := W0) R fun z t => r a (t, z)) =
      ∑ a', openWhiskerLeft (F.compPass (Pl.tensor (CodeFamily.Carrier.unitC F)) sort R.ι)
        (lastPairCompCol (W := W0) R fun z t => r a' (t, z)) * besideSwap (Fin k) W0 (blk a' a) := by
  refine cmp_mul_whiskerRight_compCol R _ (regular_submatrix_prodMap R hreg fb fa) hL _ r blk ?_ a
  rintro a x ⟨y₁, ⟨⟩⟩ yU ⟨y, ⟨⟩⟩
  rw [Finset.sum_comm]
  have e1 : ∀ z, ∑ x', Mb.submatrix (Prod.map id fb) (Prod.map id fa) (x, ((y₁, ()), yU)) (x', (z, (y, ()))) *
      r a (cellTup F sort x', z) = ∑ t', f₂ (cellTup F sort x, fb ((y₁, ()), yU)) (t', fa (z, (y, ()))) * r a (t', z) :=
    fun z => hpo.sum_cellTup x _ _ (fun t => r a (t, z))
  rw [Finset.sum_congr rfl fun z _ => e1 z, Finset.sum_comm, hP2]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y'' _ => ?_
  rw [Fintype.univ_unit, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  rw [hblk, framePassage_tensor_unitC_apply]

end Generic


open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.lU

without_info_trees
open scoped Notation.lb

without_info_trees
open scoped Notation.Wb_3

without_info_trees
open scoped Notation.WU

without_info_trees
open scoped Notation.W0_4

without_info_trees
open scoped Notation.BWY

without_info_trees
open scoped Notation.TUPY

without_info_trees
open scoped Notation.WTY

without_info_trees
open scoped Notation.XWU

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "FRY" X => S.outer.framePassage (wordCar (PcY) ((BWY) X)) (Fine.lastTwo Y.O.sort)

without_info_trees
open scoped Notation.CL

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (b : Bool)

/-- **The transported cut passage moves the bundle columns of the centre past the letter**
(Lemma 15.17): from the reading of the cut passage on the range columns (the compressed half-passage
of the code through the
letter, the points of the last two slots passing back), and the passage of the code of the centre through the record
letter read as that compressed half-passage. -/
theorem passMovesColumns_of_read
    (hT4 : ∀ (y'' y : WTY ((ExtCY).letter b)) (a' a : Fin K.code.P.rank),
      centreWirePass Y N R' K zs hZ X E b ((y'', ()), a') (a, (y, ())) =
        K.code.compressPass K.rangeIso (letterT Y Pp b) (y'', a') (a, y)) :
    PassMovesColumns Y N R' K zs hZ X E Pp b := by
  have := wordTy_nil_subsingleton Y N R' X E
  obtain ⟨Mb, -, rMb, hpo, -, hCT⟩ := exists_cellTransport_whole Y (cellPassMap_actual Y K Pp b)
  have hpass : passPairMat Y Pp b = FrameBank.cmp (R := Y.O.res)
      (Mb.submatrix (Prod.map id ((WAY) (lb) (lU)).symm) (Prod.map id ((WAY) (lU) (lb)).symm)) := by
    unfold passPairMat
    exact (congrArg (fun M => M.submatrix (Prod.map id ((WAY) (lb) (lU)).symm)
      (Prod.map id ((WAY) (lU) (lb)).symm)) hCT).trans (cmp_submatrix_prodMap Y.O.res Mb _ _)
  have hL : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (FrameBank.cmp (R := Y.O.res)
      (Mb.submatrix (Prod.map id ((WAY) (lb) (lU)).symm) (Prod.map id ((WAY) (lU) (lb)).symm))) :=
    (congrArg (LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι)) hpass).mp (passPairMat_leftLin Y K Pp b)
  intro a
  exact (congrArg (fun M => M * openWhiskerRight (Wb) (centreCol Y K a)) hpass).trans
    (cmp_submatrix_mul_whiskerRight_compCol Y.O.res Mb rMb hpo _ _ hL (wordCar (PcY) ((BWY) ((ExtCY).letter b)))
      (fun a p => K.rangeIso p a) (passageBlock (centreWirePass Y N R' K zs hZ X E b))
      (K.code.compressPass K.rangeIso (letterT Y Pp b)) hT4
      (fun a t y₁ y x => cellPassMap_read_rangeIso Y K Pp b a t y₁ y x) a)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
