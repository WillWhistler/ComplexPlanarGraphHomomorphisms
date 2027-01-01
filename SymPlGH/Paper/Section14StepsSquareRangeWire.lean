module

public import SymPlGH.Paper.Section14StepsSquareRangeCalib
public import SymPlGH.Paper.Section14StepsFiveWireChargedRuns
public import SymPlGH.Problem.NativeRight.NativeRightChargedCycle
public import SymPlGH.Evaluation.Odd.Record.PaletteRanges
public import SymPlGH.Evaluation.Odd.Record.PaletteMates
public import SymPlGH.Even.Direct.EntranceRechart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The range of the squares as a wire at the datum (Lemma 14.15)

At a datum `D` with Hadamard block `C = blockMatrix D`:

* `sq_bank`: `C^{∘2}` is realisable, from the right colour wire at the current `-2` to the left colour
  wire at the current `2` (a bundle of two parallel edges, `markedSourceTurnBundle`).
* `projW_bank`: the projection `S^* S` onto `W` is realisable on the right colour leg at the current `-2`.
* `squareWire`: the range of the squares `W` as a charged wire (Section 14.4: a wire is the range of a
  realisable projection).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsSquareRange

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsFiveWire SymPlGH.TwoSorted
  MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "site[" s "]" => (fun _ : Fin 1 => s)
local notation "Hl" => physicalPinChart (singleHostNumbering (⟨Sum.inl, Sum.inl_injective⟩ : Fin q ↪ Fin q ⊕ Fin q))
local notation "Hr" => physicalPinChart (singleHostNumbering (rightCarryColour q q))
local notation "Cur" => D.residuePalette.PortCurrent

theorem chart_left : physicalPinChart (leftColourEmbedding q q) = Hl := by
  ext p i; rfl

theorem chart_right : physicalPinChart (controlEmbedding q q) = Hr := by
  ext p i; rfl

theorem leftPowerSourceMatrix_two : leftPowerSourceMatrix emb 2 = pw (blockMatrix D) 2 := by
  ext x y
  simp only [leftPowerSourceMatrix, leftPowerRows, Matrix.of_apply, map_pow, pw_apply, blockMatrix]
  rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]

/-- **`C^{∘2}` is realisable**, a bundle of two parallel edges from the right to the left colour wire. -/
theorem sq_bank : pw (blockMatrix D) 2 ∈ D.residuePalette.currentCodeMapBank site[true] site[false]
    (fun _ => -(2 : Cur)) (fun _ => (2 : Cur)) Hr Hl := by
  refine ⟨markedSourceTurnBundle D.residuePalette 2, 1, one_ne_zero, ?_⟩
  rw [table_map_markedSourceTurnBundle, map_one, one_smul, chart_left, chart_right, leftPowerSourceMatrix_two]

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

theorem charZeroK : CharZero D.presentation.field.K := D.presentation.field.charZero

/-- **The projection `S^* S` onto the range of the squares is realisable**, on the right colour leg at the
current `-2`. -/
theorem projW_bank (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (Q : SquareClasses (blockMatrix D) Cl) :
    Q.eW * Q.eWᴴ ∈ D.residuePalette.currentCodeMapBank site[true] site[true]
      (fun _ => -(2 : Cur)) (fun _ => -(2 : Cur)) Hr Hr := by
  have : CharZero D.presentation.field.K := charZeroK D
  have adj := D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate
    lc.compatible (sq_bank D)
  have ser := D.residuePalette.currentCodeMapBank_series (by convert physicalPinChart_isometry _) (sq_bank D) adj
  rw [Q.gram_right] at ser
  have ne : ((q : D.presentation.field.K) * (Q.t : D.presentation.field.K))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr positive.ne') (Nat.cast_ne_zero.mpr Q.t_pos.ne'))
  have k := ResiduePalette.currentCodeMapBank_fieldSmul (R := D.residuePalette) ser ne
  rw [smul_smul, map_inv₀, map_mul, map_natCast, map_natCast, Fintype.card_fin,
    inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr positive.ne') (Nat.cast_ne_zero.mpr Q.t_pos.ne')),
    one_smul] at k
  exact k

/-- **The range of the squares `W`** as a wire: the range of the realisable projection `S^* S` on the
right colour leg at the current `-2`, in the basis `e^{(-1)}_J`. -/
def squareWire (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (Q : SquareClasses (blockMatrix D) Cl) : ChargedWire D Cl where
  len := 1
  word := site[true]
  cur := fun _ => -(2 : Cur)
  chart := Hr * Q.eW
  iso := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hrᴴ, physicalPinChart_isometry, Matrix.one_mul,
      Q.eW_iso]
  unit := ResiduePalette.currentCodeMapBank_rangeWire _ (projW_bank D positive lc Q)

section Exponents

variable {period : ℕ}

/-- The natural representative of an exponent modulo the period gives the same power. -/
theorem pow_natMod (periodPositive : 0 < period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (a : ℤ) (x y : Fin q) : emb (D.presentation.block x y ^ (a % period).toNat) = pw (blockMatrix D) a x y := by
  have pp : (0 : ℤ) < period := by exact_mod_cast periodPositive
  have nonneg : 0 ≤ a % period := Int.emod_nonneg a pp.ne'
  rw [map_pow, pw_apply]
  simp only [blockMatrix, Matrix.of_apply]
  set c := emb (D.presentation.block x y)
  have hc : c ^ period = 1 := by simp only [c]; rw [← map_pow, torsion, map_one]
  have c0 : c ≠ 0 := by rintro h; rw [h, zero_pow periodPositive.ne'] at hc; exact zero_ne_one hc
  rw [← zpow_natCast, Int.toNat_of_nonneg nonneg]
  conv_rhs => rw [← Int.mul_ediv_add_emod a period]
  rw [zpow_add₀ c0, _root_.zpow_mul, zpow_natCast, hc, _root_.one_zpow, one_mul]

/-- The exponent modulo the period, as an element of `Fin period`. -/
def finMod (periodPositive : 0 < period) (a : ℤ) : Fin period :=
  ⟨(a % period).toNat, by
    have pp : (0 : ℤ) < period := by exact_mod_cast periodPositive
    have := Int.emod_lt_of_pos a pp
    have := Int.emod_nonneg a pp.ne'
    omega⟩

theorem finMod_cast {n : ℕ} (dvd : n ∣ period) (periodPositive : 0 < period) (a : ℤ) :
    (((finMod periodPositive a).val : ℕ) : ZMod n) = (a : ZMod n) := by
  have pp : (0 : ℤ) < period := by exact_mod_cast periodPositive
  have nonneg : 0 ≤ a % period := Int.emod_nonneg a pp.ne'
  change (((a % period).toNat : ℕ) : ZMod n) = _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg nonneg]
  conv_rhs => rw [← Int.mul_ediv_add_emod a period]
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr dvd, zero_mul, zero_add]

end Exponents

/-- A compression of the second factor of a passage. -/
theorem passageBlock_compress {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [Fintype Y]
    (M : Matrix (X × A) (A × X) ℂ) (V : Matrix X Y ℂ) (z x : A) :
    passageBlock ((V ⊗ₖ (1 : Matrix A A ℂ))ᴴ * M * ((1 : Matrix A A ℂ) ⊗ₖ V)) z x =
      Vᴴ * passageBlock M z x * V := by
  ext j k
  simp [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_mul, apply_ite (starRingEnd ℂ)]

section Passages

variable {period : ℕ}

theorem unit_entries (had : (blockMatrix D).IsHadamard) (x y : Fin q) :
    star (emb (D.presentation.block x y)) * emb (D.presentation.block x y) = 1 :=
  Unitary.star_mul_self_of_mem (had.apply_mem x y)

theorem grade_left (periodPositive : 0 < period) (rightDivides : D.residuePalette.rightOrder ∣ period) (a : ℤ) :
    (-(2 : Cur)).2 = (((finMod periodPositive (a - 2)).val : ℕ) : ZMod D.residuePalette.rightOrder) -
      (((finMod periodPositive a).val : ℕ) : ZMod D.residuePalette.rightOrder) := by
  rw [finMod_cast rightDivides, finMod_cast rightDivides]
  push_cast
  simp

/-- The unnormalised four-cycle `n P^{(a,a-2)}` as a realisable passage of the left colour through the
right colour leg at the current `-2`. -/
theorem leftCycle_bank (periodPositive : 0 < period) (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard) (a : ℤ) :
    leftChargedCycleMatrix emb (finMod periodPositive a) (finMod periodPositive (a - 2)) ∈
    D.residuePalette.currentCodeMapBank (Fin.append site[false] site[true]) (Fin.append site[true] site[false])
      (Fin.append (fun _ => (0 : Cur)) (fun _ => -(2 : Cur))) (Fin.append (fun _ => -(2 : Cur)) (fun _ => (0 : Cur)))
      (orderedProductChart Hl Hr) (orderedProductChart Hr Hl) := by
  refine ⟨AllBoundaryFourCycle.chargedPassage D.residuePalette (finMod periodPositive a)
    (finMod periodPositive (a - 2)) leftDivides rightDivides (grade_left D periodPositive rightDivides a), 1,
    one_ne_zero, ?_⟩
  rw [table_map_leftChargedCycle emb _ _ leftDivides rightDivides (grade_left D periodPositive rightDivides a)
    torsion (unit_entries D had), map_one, one_smul, chart_left, chart_right]

theorem leftCycle_block (positive : 0 < q) (periodPositive : 0 < period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (a : ℤ) (z x : Fin q) :
    passageBlock (leftChargedCycleMatrix emb (finMod periodPositive a) (finMod periodPositive (a - 2))) z x =
      (Fintype.card (Fin q) : ℂ) • Pab (blockMatrix D) a (a - 2) z x := by
  have hn : (Fintype.card (Fin q) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr positive.ne'
  rw [leftChargedCycleMatrix_block]
  have hv : leftChargedCycleVector emb (finMod periodPositive a) (finMod periodPositive (a - 2)) x z =
      rho (blockMatrix D) a (a - 2) x z := by
    funext y
    simp only [leftChargedCycleVector, rho]
    rw [← pow_natMod D periodPositive torsion a x y, ← pow_natMod D periodPositive torsion (a - 2) z y]
    rfl
  rw [hv, Pab, rankOne, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- **The passage `L^{(a)}` of the left colour through the range of the squares.** -/
def passL (periodPositive : 0 < period) (Q : SquareClasses (blockMatrix D) Cl) (a : ℤ) :
    Matrix (Cl × Fin q) (Fin q × Cl) ℂ :=
  (Q.eW ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))ᴴ *
    ((Fintype.card (Fin q) : ℂ)⁻¹ • leftChargedCycleMatrix emb (finMod periodPositive a) (finMod periodPositive (a - 2))) *
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Q.eW)

theorem passL_block (positive : 0 < q) (periodPositive : 0 < period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (Q : SquareClasses (blockMatrix D) Cl) (a : ℤ)
    (z x : Fin q) : passageBlock (passL D periodPositive Q a) z x = Q.Lsq a z x := by
  have hn : (Fintype.card (Fin q) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr positive.ne'
  unfold passL
  rw [passageBlock_compress]
  have e : passageBlock ((Fintype.card (Fin q) : ℂ)⁻¹ •
      leftChargedCycleMatrix emb (finMod periodPositive a) (finMod periodPositive (a - 2))) z x =
      Pab (blockMatrix D) a (a - 2) z x := by
    have : passageBlock ((Fintype.card (Fin q) : ℂ)⁻¹ •
        leftChargedCycleMatrix emb (finMod periodPositive a) (finMod periodPositive (a - 2))) z x =
        (Fintype.card (Fin q) : ℂ)⁻¹ • passageBlock
          (leftChargedCycleMatrix emb (finMod periodPositive a) (finMod periodPositive (a - 2))) z x := by
      ext; rfl
    rw [this, leftCycle_block D positive periodPositive torsion a, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [e]
  rfl

theorem kron_proj_left {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (V : Matrix X Y ℂ) :
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ V) * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ V)ᴴ =
      (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (V * Vᴴ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

theorem kron_proj_right {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (V : Matrix X Y ℂ) :
    (V ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (V ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))ᴴ =
      (V * Vᴴ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

/-- **`L^{(a)}` is a realisable passage of the left colour through `W`.** -/
theorem passL_realisable (positive : 0 < q) (periodPositive : 0 < period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (Q : SquareClasses (blockMatrix D) Cl) (a : ℤ) :
    RealisablePassageC (controlCWire D lc) (squareWire D positive lc Q) (passL D periodPositive Q a) := by
  have : CharZero D.presentation.field.K := charZeroK D
  have hb := leftCycle_bank D periodPositive leftDivides rightDivides torsion had a
  have ne : (q : D.presentation.field.K)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr positive.ne')
  have k := ResiduePalette.currentCodeMapBank_fieldSmul (R := D.residuePalette) hb ne
  have e : emb ((q : D.presentation.field.K)⁻¹) = (Fintype.card (Fin q) : ℂ)⁻¹ := by
    rw [map_inv₀, map_natCast, Fintype.card_fin]
  rw [e] at k
  have projW := projW_bank D positive lc Q
  have pIn := D.residuePalette.currentCodeMapBank_parallel (controlCWire D lc).unit projW
  rw [← kron_proj_left] at pIn
  have pOut := D.residuePalette.currentCodeMapBank_parallel projW (controlCWire D lc).unit
  rw [← kron_proj_right] at pOut
  have c := D.residuePalette.currentCodeMapBank_compress
    (orderedProductChart_isometry _ _ (physicalPinChart_isometry _) (physicalPinChart_isometry _))
    (orderedProductChart_isometry _ _ (physicalPinChart_isometry _) (physicalPinChart_isometry _)) pIn k pOut
  rw [orderedProductChart_mul_kronecker, orderedProductChart_mul_kronecker, Matrix.mul_one, Matrix.mul_one] at c
  exact c

theorem grade_right (periodPositive : 0 < period) (leftDivides : D.residuePalette.leftOrder ∣ period) (a : ℤ) :
    (-((2 : ℕ) : Cur)).1 = (((finMod periodPositive (a - 2)).val : ℕ) : ZMod D.residuePalette.leftOrder) -
      (((finMod periodPositive a).val : ℕ) : ZMod D.residuePalette.leftOrder) := by
  rw [finMod_cast leftDivides, finMod_cast leftDivides]
  push_cast
  simp

theorem field_edge {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    (∀ x y, D.presentation.block x y ^ (c.mirror.period - 1) = c.conjugate (D.presentation.block x y)) ∧
    (∀ m x, D.presentation.leftFields.get (c.mirror.leftLabel m) x = c.conjugate (D.presentation.leftFields.get m x)) ∧
    (∀ m y, D.presentation.rightFields.get (c.mirror.rightLabel m) y =
      c.conjugate (D.presentation.rightFields.get m y)) :=
  ⟨fun x y => (RingHom.injective D.presentation.field.complexEmbedding) ((c.edge x y).trans (c.compatible _).symm),
    fun m x => (RingHom.injective D.presentation.field.complexEmbedding) ((c.left m x).trans (c.compatible _).symm),
    fun m y => (RingHom.injective D.presentation.field.complexEmbedding) ((c.right m y).trans (c.compatible _).symm)⟩

/-- The unnormalised four-cycle `n P'^{(a,a-2)}` as a realisable passage of the right colour through the
left colour leg at the current `2`. -/
theorem rightCycle_bank (periodPositive : 0 < period) (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) (a : ℤ) :
    rightChargedCycleMatrix emb (finMod periodPositive a) (finMod periodPositive (a - 2)) ∈
    D.residuePalette.currentCodeMapBank (Fin.append site[true] site[false]) (Fin.append site[false] site[true])
      (Fin.append (fun _ => (0 : Cur)) (fun _ => ((2 : ℕ) : Cur))) (Fin.append (fun _ => ((2 : ℕ) : Cur)) (fun _ => (0 : Cur)))
      (orderedProductChart Hr Hl) (orderedProductChart Hl Hr) := by
  obtain ⟨e1, e2, e3⟩ := field_edge D lc
  refine ⟨placedRightChargedCycle (copies := 2) (finMod periodPositive a) (finMod periodPositive (a - 2))
    leftDivides rightDivides (grade_right D periodPositive leftDivides a) lc.mirror, 1, one_ne_zero, ?_⟩
  rw [table_map_rightChargedCycle emb lc.conjugate _ _ leftDivides rightDivides
    (grade_right D periodPositive leftDivides a) lc.mirror lc.compatible e1 e2 e3 torsion (unit_entries D had),
    map_one, one_smul, chart_left, chart_right]

theorem rightCycle_block (positive : 0 < q) (periodPositive : 0 < period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (a : ℤ) (yh y : Fin q) :
    passageBlock (rightChargedCycleMatrix emb (finMod periodPositive a) (finMod periodPositive (a - 2))) yh y =
      (Fintype.card (Fin q) : ℂ) • Pab' (blockMatrix D) a (a - 2) yh y := by
  have hn : (Fintype.card (Fin q) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr positive.ne'
  rw [rightChargedCycleMatrix_block]
  have hv : poweredRightRatio (leftPowerSourceMatrix emb (finMod periodPositive a).val)
      (leftPowerSourceMatrix emb (finMod periodPositive (a - 2)).val) y yh = sigma (blockMatrix D) a (a - 2) y yh := by
    funext x
    simp only [poweredRightRatio, sigma, leftPowerSourceMatrix, leftPowerRows, Matrix.of_apply]
    rw [← pow_natMod D periodPositive torsion a x y, ← pow_natMod D periodPositive torsion (a - 2) x yh]
    rfl
  rw [hv, Pab', rankOne, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- `C^{∘2}` on the range of the squares: realisable from `W` to the left colour wire at the current `2`. -/
theorem sqW_bank (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (Q : SquareClasses (blockMatrix D) Cl) :
    pw (blockMatrix D) 2 * Q.eW ∈ D.residuePalette.currentCodeMapBank site[true] site[false]
      (fun _ => -(2 : Cur)) (fun _ => (2 : Cur)) (Hr * Q.eW) Hl :=
  ResiduePalette.currentCodeMapBank_rangeIn _ (physicalPinChart_isometry _) (projW_bank D positive lc Q) (sq_bank D)

/-- **The passage `R^{(a)}` of the right colour through the range of the squares**:
`(nt)⁻¹ (C^{∘2} e^{(-1)})^* P'^{(a,a-2)} (C^{∘2} e^{(-1)})`. -/
def passR (periodPositive : 0 < period) (Q : SquareClasses (blockMatrix D) Cl) (a : ℤ) :
    Matrix (Cl × Fin q) (Fin q × Cl) ℂ :=
  ((Fintype.card (Fin q) : ℂ) * ((Fintype.card (Fin q) : ℂ) * (Q.t : ℂ)))⁻¹ •
    (((pw (blockMatrix D) 2 * Q.eW) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))ᴴ *
      rightChargedCycleMatrix emb (finMod periodPositive a) (finMod periodPositive (a - 2)) *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (pw (blockMatrix D) 2 * Q.eW)))

theorem passR_block (positive : 0 < q) (periodPositive : 0 < period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (Q : SquareClasses (blockMatrix D) Cl) (a : ℤ)
    (yh y : Fin q) : passageBlock (passR D periodPositive Q a) yh y = Q.Rsq a yh y := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have hn : (Fintype.card (Fin q) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr positive.ne'
  have ht : (Q.t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Q.t_pos.ne'
  have hs : passageBlock (passR D periodPositive Q a) yh y =
      ((Fintype.card (Fin q) : ℂ) * ((Fintype.card (Fin q) : ℂ) * (Q.t : ℂ)))⁻¹ •
        passageBlock (((pw (blockMatrix D) 2 * Q.eW) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))ᴴ *
          rightChargedCycleMatrix emb (finMod periodPositive a) (finMod periodPositive (a - 2)) *
            ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (pw (blockMatrix D) 2 * Q.eW))) yh y := by
    ext; rfl
  rw [hs, passageBlock_compress, rightCycle_block D positive periodPositive torsion a]
  unfold SquareClasses.Rsq SquareClasses.T SquareClasses.S
  have h1 := SquareClasses.sn_sq' (ι := Fin q)
  have h2 := Q.st_sq
  have hsn := SquareClasses.sn_ne_zero' (ι := Fin q)
  simp only [conjTranspose_mul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_inv₀,
    star_mul', SquareClasses.star_sn (ι := Fin q), Q.star_st, Matrix.mul_assoc]
  congr 1
  rw [← h1, ← h2]
  field_simp [Q.st_ne_zero]

/-- **`R^{(a)}` is a realisable passage of the right colour through `W`.** -/
theorem passR_realisable (positive : 0 < q) (periodPositive : 0 < period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (Q : SquareClasses (blockMatrix D) Cl) (a : ℤ) :
    RealisablePassageC (controlCWire D rc) (squareWire D positive lc Q) (passR D periodPositive Q a) := by
  have : CharZero D.presentation.field.K := charZeroK D
  have M := sqW_bank D positive lc Q
  have Madj := D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate
    lc.compatible M
  have urc : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ D.residuePalette.currentCodeMapBank site[true] site[true]
      (fun _ => (0 : Cur)) (fun _ => (0 : Cur)) Hr Hr := (controlCWire D rc).unit
  have inn := D.residuePalette.currentCodeMapBank_parallel urc M
  have cyc := rightCycle_bank D periodPositive leftDivides rightDivides torsion had lc a
  have i1 := orderedProductChart_isometry Hr
    (physicalPinChart (singleHostNumbering (⟨Sum.inl, Sum.inl_injective⟩ : Fin q ↪ Fin q ⊕ Fin q)))
    (physicalPinChart_isometry _) (physicalPinChart_isometry _)
  have i2 := orderedProductChart_isometry
    (physicalPinChart (singleHostNumbering (⟨Sum.inl, Sum.inl_injective⟩ : Fin q ↪ Fin q ⊕ Fin q))) Hr
    (physicalPinChart_isometry _) (physicalPinChart_isometry _)
  have s1 := D.residuePalette.currentCodeMapBank_series (by convert i1) inn cyc
  have out := D.residuePalette.currentCodeMapBank_parallel Madj urc
  have s2 := D.residuePalette.currentCodeMapBank_series (by convert i2) s1 out
  have ne : ((q : D.presentation.field.K) * ((q : D.presentation.field.K) * (Q.t : D.presentation.field.K)))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr positive.ne')
      (mul_ne_zero (Nat.cast_ne_zero.mpr positive.ne') (Nat.cast_ne_zero.mpr Q.t_pos.ne')))
  have k := ResiduePalette.currentCodeMapBank_fieldSmul (R := D.residuePalette) s2 ne
  have e : emb (((q : D.presentation.field.K) * ((q : D.presentation.field.K) * (Q.t : D.presentation.field.K)))⁻¹) =
      ((Fintype.card (Fin q) : ℂ) * ((Fintype.card (Fin q) : ℂ) * (Q.t : ℂ)))⁻¹ := by
    rw [map_inv₀, map_mul, map_mul, map_natCast, map_natCast, Fintype.card_fin]
  rw [e] at k
  unfold passR RealisablePassageC
  rw [conjTranspose_kronecker, conjTranspose_one]
  convert k using 2
  all_goals try rfl
  exact Matrix.mul_assoc _ _ _

theorem blocks_of_array {X : Type} [Fintype X] [DecidableEq X] {f : Matrix (X × Fin q) (Fin q × X) ℂ}
    {L : Fin q → Fin q → Matrix X X ℂ} (hf : ∀ z x, passageBlock f z x = L z x) (hA : PassageArray L) :
    CheckerboardBlockProjections f :=
  ⟨fun a x => by rw [hf]; exact hA.herm a x, fun a x z => by simp only [hf]; exact hA.row a x z,
    fun x a c => by simp only [hf]; exact hA.col a c x, fun a => by simp_rw [hf]; exact hA.rowSum a,
    fun x => by simp_rw [hf]; exact hA.colSum x⟩

/-- **Lemma 14.15 (Step 2) at the datum.** Let `D` be a datum with Hadamard block `C` whose entries have
order dividing `period`, with its square classes `Q` (Lemma 14.12) and the chord test on rows and columns
(Lemma 9.8), let `a` and `a - 2` be prime to `period`. Then the range of the squares `W` (`squareWire`) is a
wire; `L^{(a)}` (the compression of `P^{(a,a-2)}` to `W`) and `R^{(a)} = S^* P'^{(a,a-2)} S` are realisable
passages of the left and the right colour through `W`, with the entries of Lemma 14.15 (`squareRange`:
the ranges, the arrays of projections, the matched unit vectors `p_x`, `q_y` and (14.calib)); and, at finite
type at the five wires `A, B, W ⊗ W^∨, B, A`, `W` with these passages runs from `a` to `a - 2`. -/
theorem squareRange_wire (positive : 0 < q) {period phasePeriod : ℕ} (periodPositive : 0 < period)
    (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1) (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (Q : SquareClasses (blockMatrix D) Cl) (chordR : ChordRows (blockMatrix D) Q.clR)
    (chordC : ChordCols (blockMatrix D) Q.clL) (a : ℤ) (cop : a.natAbs.Coprime period)
    (cop' : (a - 2).natAbs.Coprime period) :
    RealisablePassageC (controlCWire D lc) (squareWire D positive lc Q) (passL D periodPositive Q a) ∧
    RealisablePassageC (controlCWire D rc) (squareWire D positive lc Q) (passR D periodPositive Q a) ∧
    (∀ z x, passageBlock (passL D periodPositive Q a) z x = Q.Lsq a z x) ∧
    (∀ yh y, passageBlock (passR D periodPositive Q a) yh y = Q.Rsq a yh y) ∧
    PassageArray (Q.Lsq a) ∧ PassageArray (Q.Rsq a) ∧
    (∀ x, StepsFiveWire.Matched (Q.Lsq a) (Q.pv x) x) ∧ (∀ y, StepsFiveWire.Matched (Q.Rsq a) (Q.qv y) y) ∧
    (∀ x y, star (Q.qv y) ⬝ᵥ Q.pv x ≠ 0) ∧ StepsFiveWire.Calibrated (blockMatrix D) a (a - 2) (Q.Lsq a) (Q.Rsq a) Q.pv Q.qv ∧
    (FiniteAt D (fiveRailWord site[true] site[false] (squareWire D positive lc Q).matrices.word) →
      RunsFrom (blockMatrix D) (Q.Lsq a) (Q.Rsq a) a (a - 2)) := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  obtain ⟨-, -, hL, hR, -, -, -, -, mL, mR, lam, cal, -⟩ :=
    Q.squareRange had periodPositive roots chordR chordC a cop cop'
  have bL := passL_block D positive periodPositive torsion Q a
  have bR := passR_block D positive periodPositive torsion Q a
  refine ⟨passL_realisable D positive periodPositive leftDivides rightDivides torsion had lc Q a,
    passR_realisable D positive periodPositive leftDivides rightDivides torsion had lc rc Q a, bL, bR, hL, hR,
    mL, mR, fun x y => (lam x y).2, cal, fun fin => ?_⟩
  have eL : passageBlock (passL D periodPositive Q a) = Q.Lsq a := funext fun z => funext fun x => bL z x
  have eR : passageBlock (passR D periodPositive Q a) = Q.Rsq a := funext fun z => funext fun x => bR z x
  have h := runsFrom_of_realisableC D positive lc rc periodPositive phasePositive dvd leftDivides rightDivides
    torsion phaseTorsion had (squareWire D positive lc Q)
    (passL_realisable D positive periodPositive leftDivides rightDivides torsion had lc Q a) (blocks_of_array bL hL)
    (passR_realisable D positive periodPositive leftDivides rightDivides torsion had lc rc Q a) (blocks_of_array bR hR)
    (Nat.Coprime.coprime_dvd_right dvd cop) (p := Q.pv) (qv := Q.qv) (by rw [eL]; exact mL) (by rw [eR]; exact mR)
    (fun x y => (lam x y).2) (by rw [eL, eR]; exact cal) fin
  rwa [eL, eR] at h

end Passages

end SymPlGH.Paper.StepsSquareRange
