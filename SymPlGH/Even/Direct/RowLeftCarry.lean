module

public import SymPlGH.Even.Direct.RowStringRead
public import SymPlGH.Problem.Native.NativeMarkedSquareComparison
public import SymPlGH.Problem.Native.NativeLeftCarryChart
public import SymPlGH.Problem.Native.NativeHigherCarryPacketCut
public import SymPlGH.Problem.Native.NativeClassCopyPayment
public import SymPlGH.Problem.NativeRight.NativeRightEntranceLiteralCoupons

/-!
# The left carries of the row strings and the square comparison

Lemmas 14.12, 14.13 and 14.21. The left
carries `W_(L,k)` are the native left carry cuts of the datum (the carry chart of the left powers `H^(2k)` on one left
site, over the fine classes of `H^(∘2)`); their graded COPY `μ^W_(a,b)` is the paid class merge, diagonal in the fine
classes. The square comparison `B = B_sq : W → W_(L,1)` (Lemma 14.12) is the paid two-edge source between the native
square cuts, read through the cuts of `W` and of `W_(L,1)`. Read at a colour `x` of `A_L`, a left carry is the row `x`
of
its class chart, and the comparison carries the row `x` of `W_(L,1)` to the reading `Λ = H^(∘2) J` of `W`.

* `NativePacketCut.PaidMap.ofRangeGauge`: a cut carried into a cut containing its range.
* `leftCarry`, `leftCarryCut`, `leftMerge`, `leftRow`, `leftRow_merge`: the left carries, their merge and its read.
* `squareIn`, `squareOut`, `squareIn_read`, `squareOut_read`: the comparison and its inverse, read at a colour.
* `leftIdentify`, `leftRow_identify`: the left carry of a grade congruent to one read as the one of power one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **A cut carried into a cut containing its range** (Lemma 14.20): the placed projector of `A` is a paid map from `A`
to `B` when the range of `B` contains the range of `A`; the matrix carries the ratio of the two gauges. -/
def NativePacketCut.PaidMap.ofRangeGauge (A : NativePacketCut R embed u p X) (B : NativePacketCut R embed u p Y)
    (range : B.chart * B.chartᴴ * A.chart = A.chart) :
    A.PaidMap B (((A.gauge / B.gauge : ℂˣ) : ℂ) • (B.chartᴴ * A.chart)) where
  placed := A.projector
  scale := A.projectorScale
  read := by
    rw [A.projectorRead]
    have ratio : ((B.gauge / A.gauge : ℂˣ) : ℂ) * ((A.gauge / B.gauge : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, div_mul_div_comm, mul_comm B.gauge A.gauge, div_self', Units.val_one]
    simp only [NativePacketCut.multiplier]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_assoc, ratio, mul_one, ← Matrix.mul_assoc, range]

end SymPlGH.TwoSorted

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

/-- The adjoint of the coordinate copy read against a vector: the vector on the diagonal pairs, zero elsewhere. -/
theorem vecMul_coordinateCopy_adjoint {C : Type} [Fintype C] [DecidableEq C] (v : C → ℂ) (w : C × C) :
    (v ᵥ* (coordinateCopy (C := C))ᴴ) w = if w.1 = w.2 then v w.1 else 0 := by
  obtain ⟨d, e⟩ := w
  simp only [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, coordinateCopy]
  by_cases h : d = e
  · subst h
    rw [Finset.sum_eq_single d]
    · simp
    · intro c _ hc
      have : ¬ ((d, d) = (c, c)) := fun h' => hc (Prod.ext_iff.mp h').1.symm
      simp [this]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun c _ => ?_
    have : ¬ ((d, e) = (c, c)) := fun h' => h ((Prod.ext_iff.mp h').1.trans (Prod.ext_iff.mp h').2.symm)
    simp [this]

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (leftFine : FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation 2) q)
  [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  (leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q)
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))]

local notation "embed" => D.presentation.field.complexEmbedding
local notation "LFine" => FieldReaderClass (leftPowerRows D.presentation 2)
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)
local notation "β" => fieldReaderPhase DR.control.conjugate (leftPowerRows D.presentation 2) q

omit [Nonempty (Fin q)] [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))] in
/-- Every entry of the block is a unit, so every column anchors the left carries. -/
theorem blockAnchor_live (x : Fin q) : D.presentation.block x ⟨0, C.positive⟩ ≠ 0 := by
  intro h
  have unit := Unitary.star_mul_self_of_mem (C.hadamard.apply_mem x ⟨0, C.positive⟩)
  change star (embed (D.presentation.block x _)) * embed (D.presentation.block x _) = 1 at unit
  rw [h, map_zero, mul_zero] at unit
  exact zero_ne_one unit

omit [Nonempty (Fin q)] [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))] in
include C leftFine in
/-- The left fine phase is a ratio of two powers of entries of the block, so its period divides the period of the
block. -/
theorem leftFinePhase_pow_period (x : Fin q) : β x ^ period = 1 := by
  let anchor : Fin q := ⟨0, C.positive⟩
  have rowRoot (y : Fin q) : leftPowerRows D.presentation 2 y anchor ^ period = 1 := by
    unfold leftPowerRows
    rw [← pow_mul, Nat.mul_comm 2 period, pow_mul, C.torsion, one_pow]
  have phase := congrArg (fun z : D.presentation.field.K => z ^ period) (leftFine.row x anchor)
  rw [rowRoot, mul_pow, rowRoot, mul_one] at phase
  exact phase.symm

omit [Nonempty (Fin q)] in
/-- **The left carry of power `k`** (Lemma 14.13 for the left shore): the native left carry chart of the left
power `H^(2k)` over the fine classes of `H^(∘2)`, with the mirror of the right control. -/
def leftCarry (k : ℕ) :
    NativeCarryChart false D.residuePalette (leftCarryColour q q) embed ((2 * k : ℕ) : D.residuePalette.PortCurrent)
      LFine (FieldReaderClass (leftPowerRows D.presentation (2 * k))) := by
  have edge (i j : Fin q) :
      D.presentation.block i j ^ (DR.control.mirror.period - 1) = DR.control.conjugate (D.presentation.block i j) :=
    (embed).injective ((DR.control.edge i j).trans (DR.control.compatible (D.presentation.block i j)).symm)
  have left (m : Fin D.presentation.leftFields.length) (i : Fin q) :
      D.presentation.leftFields.get (DR.control.mirror.leftLabel m) i =
        DR.control.conjugate (D.presentation.leftFields.get m i) :=
    (embed).injective ((DR.control.left m i).trans (DR.control.compatible (D.presentation.leftFields.get m i)).symm)
  have right (m : Fin D.presentation.rightFields.length) (i : Fin q) :
      D.presentation.rightFields.get (DR.control.mirror.rightLabel m) i =
        DR.control.conjugate (D.presentation.rightFields.get m i) :=
    (embed).injective ((DR.control.right m i).trans (DR.control.compatible (D.presentation.rightFields.get m i)).symm)
  exact nativeLeftCarryChart (half := k) leftFine (leftCoarse k) ⟨0, C.positive⟩ (blockAnchor_live C)
    DR.control.compatible DR.control.mirror edge left right

variable (DL) in
omit [Nonempty (Fin q)] in
/-- **The cut of the left carry of power `k`** (Lemma 14.13): its class chart on one left site. -/
def leftCarryCut (k : ℕ) :
    NativePacketCut D.residuePalette embed (fun _ : Fin 1 => false)
      (fun _ => ((2 * k : ℕ) : D.residuePalette.PortCurrent)) LFine :=
  (leftCarry C leftFine leftCoarse k).carryPacketCut DL.control (leftCarryColour_complete q q)

omit [Nonempty (Fin q)] in
/-- The chart of the left carry cut, written as a pin chart times a phased class chart. -/
theorem leftCarryCut_chart (k : ℕ) :
    (leftCarryCut DL C leftFine leftCoarse k).chart =
      physicalPinChart (singleHostNumbering (leftCarryColour q q)) *
        phasedClassChart (fieldReaderClass (leftPowerRows D.presentation 2)) leftFine.width
          (fun x => embed (β x ^ k)) := rfl

/-- **The read of a left carry at a colour of `A_L`**: the row `x` of its class chart. -/
def leftRow (k : ℕ) (x : Fin q) : LFine → ℂ :=
  phasedClassChart (fieldReaderClass (leftPowerRows D.presentation 2)) leftFine.width (fun x => embed (β x ^ k)) x

omit [Nonempty (Fin q)] in
/-- **The graded COPY of the left carries** (Lemma 14.13): the paid class merge `W_(L,a) ⊗ W_(L,b) → W_(L,a+b)`, the
adjoint of the coordinate copy in the fine classes. -/
def leftMerge (a b : ℕ) :
    ((leftCarryCut DL C leftFine leftCoarse a).tensor (leftCarryCut DL C leftFine leftCoarse b)).PaidMap
      (leftCarryCut DL C leftFine leftCoarse (a + b)) (coordinateCopy (C := LFine))ᴴ := by
  have hcur : (fun _ : Fin 1 => ((2 * (a + b) : ℕ) : D.residuePalette.PortCurrent)) =
      (fun _ => ((2 * a : ℕ) : D.residuePalette.PortCurrent) + ((2 * b : ℕ) : D.residuePalette.PortCurrent)) := by
    funext _
    push_cast
    ring
  refine NativePacketCut.PaidMap.onOriginalCurrents rfl hcur ?_
  have charts : NativePacketCut.CommonClassProductCharts (colour := leftCarryColour q q)
      (leftCarryCut DL C leftFine leftCoarse a) (leftCarryCut DL C leftFine leftCoarse b)
      ((leftCarryCut DL C leftFine leftCoarse (a + b)).retypeCurrents hcur)
      (fieldReaderClass (leftPowerRows D.presentation 2)) leftFine.width
      (fun x => embed (β x ^ a)) (fun x => embed (β x ^ b)) := by
    refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, leftFine.width_pos⟩
    · rw [NativePacketCut.retypeCurrents_chart, leftCarryCut_chart]
      congr 2
      funext x
      rw [pow_add, map_mul]
    · rw [NativePacketCut.retypeCurrents_gauge]
      rfl
  exact NativePacketCut.paidClassMerge charts (leftCarryColour_complete q q)

omit [Nonempty (Fin q)] [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))] in
/-- **The merge read at a colour** (Lemma 14.13): the row `x` of `W_(L,a+b)` applied to the merge is `√w` times the
product of the rows `x` of `W_(L,a)` and `W_(L,b)`. -/
theorem leftRow_merge (a b : ℕ) (x : Fin q) :
    leftRow leftFine (a + b) x ᵥ* (coordinateCopy (C := LFine))ᴴ =
      balancedCopyScale leftFine.width • fun w : LFine × LFine => leftRow leftFine a x w.1 *
          leftRow leftFine b x w.2 := by
  have live : (balancedCopyScale leftFine.width : ℂ) ≠ 0 := balancedCopyScale_ne_zero _ leftFine.width_pos
  funext w
  rw [vecMul_coordinateCopy_adjoint, Pi.smul_apply, smul_eq_mul]
  obtain ⟨d, e⟩ := w
  simp only [leftRow, phasedClassChart, Matrix.of_apply]
  by_cases hd : fieldReaderClass (leftPowerRows D.presentation 2) x = d <;>
    by_cases he : fieldReaderClass (leftPowerRows D.presentation 2) x = e
  · subst hd
    subst he
    simp only [ite_true, pow_add, map_mul]
    field_simp
  · rw [ite_eq_right (fun h : d = e => he (hd.trans h))]
    simp [he]
  · rw [ite_eq_right (fun h : d = e => hd (he.trans h.symm))]
    simp [hd]
  · simp [hd]

section Square

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

omit [Nonempty (Fin q)] [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))] in
/-- The cut of the carries of power one is the native negative square cut: the same chart. -/
theorem rightOne_chart :
    (C.cut ⟨1 % period, Nat.mod_lt 1 (Nat.zero_lt_of_lt C.large)⟩).chart =
      (nativeSquareColumnCut DR.control C.fine C.positive).chart := by
  rw [C.cut_chart]
  have one : 1 % period = 1 := Nat.mod_eq_of_lt C.large
  change _ = physicalPinChart (controlEmbedding q q) * fieldClassInclusion C.fine embed
  congr 1
  ext x c
  simp only [phasedClassChart, fieldClassInclusion, classDecoder, Matrix.of_apply, one, pow_one]

omit [Nonempty (Fin q)] in
/-- The left carry of power one is the native positive square cut: the same chart. -/
theorem leftOne_chart :
    (leftCarryCut DL C leftFine leftCoarse 1).chart =
      (nativeSquareRowCut DR.control leftFine C.fine C.positive).chart := by
  rw [leftCarryCut_chart]
  change _ = physicalPinChart (leftColourEmbedding q q) * fieldClassInclusion leftFine embed
  congr 1
  ext x c
  simp only [phasedClassChart, fieldClassInclusion, classDecoder, Matrix.of_apply, pow_one]

omit [Nonempty (Fin q)] [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))] in
include C in
/-- The one-port charge `-(2 * (1 % period))` equals the charge `-2`. -/
theorem chargeOne :
    (fun _ : Fin 1 => -((2 * (1 % period) : ℕ) : D.residuePalette.PortCurrent)) =
      (fun _ : Fin 1 => -((2 : ℕ) : D.residuePalette.PortCurrent)) := by
  rw [Nat.mod_eq_of_lt C.large]

/-- The scale of the square comparison on the letters: the ratios of the gauges of the cuts it passes. -/
def squareInScale : ℂ :=
  (((nativeSquareRowCut DR.control leftFine C.fine C.positive).gauge /
      (leftCarryCut DL C leftFine leftCoarse 1).gauge : ℂˣ) : ℂ) *
    ((((C.cut ⟨1 % period, Nat.mod_lt 1 (Nat.zero_lt_of_lt C.large)⟩).retypeCurrents (chargeOne C)).gauge /
      (nativeSquareColumnCut DR.control C.fine C.positive).gauge : ℂˣ) : ℂ)

/-- **The square comparison on the letters of the row strings** (Lemmas 14.12 and 14.13): the stored letter `W`, the
carry of power one, carried to the left carry `W_(L,1)` through the two native square cuts: a nonzero multiple of
`B_sq`. -/
def squareIn :
    (C.packetAt DL.control (rowLetter C divides twoPower)).val.cut.PaidMap (leftCarryCut DL C leftFine leftCoarse 1)
      (squareInScale C leftFine leftCoarse (DL := DL) •
          nativeSquareComparison embed DR.control.conjugate leftFine C.fine) := by
  let X := nativeSquareColumnCut DR.control C.fine C.positive
  let Y := nativeSquareRowCut DR.control leftFine C.fine C.positive
  let YL := leftCarryCut DL C leftFine leftCoarse 1
  let C1 := (C.cut ⟨1 % period, Nat.mod_lt 1 (Nat.zero_lt_of_lt C.large)⟩).retypeCurrents (chargeOne C)
  have c1Chart : C1.chart = X.chart := by
    rw [NativePacketCut.retypeCurrents_chart]
    exact rightOne_chart C
  have rangeC : X.chart * X.chartᴴ * C1.chart = C1.chart := by
    rw [c1Chart, Matrix.mul_assoc, X.isometry, Matrix.mul_one]
  have rangeL : YL.chart * YL.chartᴴ * Y.chart = Y.chart := by
    rw [leftOne_chart C leftFine leftCoarse, Matrix.mul_assoc, Y.isometry, Matrix.mul_one]
  let F1 := NativePacketCut.PaidMap.ofCutEq (C.packetAt DL.control (rowLetter C divides twoPower)).property
  let F2 := NativePacketCut.PaidMap.onOriginalCurrents (chargeOne C) rfl
    (NativePacketCut.PaidMap.ofRangeGauge C1 X rangeC)
  let F3 := nativeSquareToRow DR.control leftFine C.fine C.positive
  let F4 := NativePacketCut.PaidMap.ofRangeGauge Y YL rangeL
  refine (F1.series (F2.series (F3.series F4))).castMatrix ?_
  have xIso : X.chartᴴ * C1.chart = 1 := by rw [c1Chart, X.isometry]
  have yIso : YL.chartᴴ * Y.chart = 1 := by
    rw [leftOne_chart C leftFine leftCoarse, Y.isometry]
  rw [xIso, yIso]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  exact mul_comm _ _

/-- The scale of the inverse square comparison on the letters. -/
def squareOutScale : ℂ :=
  (((nativeSquareColumnCut DR.control C.fine C.positive).gauge /
      ((C.cut ⟨1 % period, Nat.mod_lt 1 (Nat.zero_lt_of_lt C.large)⟩).retypeCurrents (chargeOne C)).gauge : ℂˣ) : ℂ) *
    (((leftCarryCut DL C leftFine leftCoarse 1).gauge /
      (nativeSquareRowCut DR.control leftFine C.fine C.positive).gauge : ℂˣ) : ℂ)

/-- **The inverse square comparison** (Lemmas 14.12 and 14.13): the left carry `W_(L,1)` carried back to the stored
letter
`W` through the two native square cuts: a nonzero multiple of `B_sq^*`. -/
def squareOut :
    (leftCarryCut DL C leftFine leftCoarse 1).PaidMap (C.packetAt DL.control (rowLetter C divides twoPower)).val.cut
      (squareOutScale C leftFine leftCoarse (DL := DL) •
        (nativeSquareComparison embed DR.control.conjugate leftFine C.fine)ᴴ) := by
  let X := nativeSquareColumnCut DR.control C.fine C.positive
  let Y := nativeSquareRowCut DR.control leftFine C.fine C.positive
  let YL := leftCarryCut DL C leftFine leftCoarse 1
  let C1 := (C.cut ⟨1 % period, Nat.mod_lt 1 (Nat.zero_lt_of_lt C.large)⟩).retypeCurrents (chargeOne C)
  have c1Chart : C1.chart = X.chart := by
    rw [NativePacketCut.retypeCurrents_chart]
    exact rightOne_chart C
  have rangeC : C1.chart * C1.chartᴴ * X.chart = X.chart := by
    rw [c1Chart, Matrix.mul_assoc, X.isometry, Matrix.mul_one]
  have rangeL : Y.chart * Y.chartᴴ * YL.chart = YL.chart := by
    rw [← leftOne_chart C leftFine leftCoarse, Matrix.mul_assoc, YL.isometry, Matrix.mul_one]
  let F4 := NativePacketCut.PaidMap.ofRangeGauge YL Y rangeL
  let F3 := nativeSquareToColumn DR.control leftFine C.fine C.positive
  let F2 := NativePacketCut.PaidMap.onOriginalCurrents rfl (chargeOne C)
    (NativePacketCut.PaidMap.ofRangeGauge X C1 rangeC)
  let F1 := NativePacketCut.PaidMap.ofCutEq (C.packetAt DL.control (rowLetter C divides twoPower)).property.symm
  refine (F4.series (F3.series (F2.series F1))).castMatrix ?_
  have xIso : C1.chartᴴ * X.chart = 1 := by rw [c1Chart, X.isometry]
  have yIso : Y.chartᴴ * YL.chart = 1 := by
    rw [← leftOne_chart C leftFine leftCoarse, YL.isometry]
  rw [xIso, yIso]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  exact mul_comm _ _

omit [Nonempty (Fin q)] [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))] in
/-- The carry chart of the letters of power one is the class inclusion of the fine right classes. -/
theorem rowCarryChart_eq : rowCarryChart C = fieldClassInclusion C.fine embed := by
  have hH : (physicalPinChart (controlEmbedding q q))ᴴ * physicalPinChart (controlEmbedding q q) = 1 :=
    physicalPinChart_isometry _
  have h : physicalPinChart (controlEmbedding q q) * rowCarryChart C =
      physicalPinChart (controlEmbedding q q) * fieldClassInclusion C.fine embed := rightOne_chart C
  calc rowCarryChart C = (physicalPinChart (controlEmbedding q q))ᴴ *
        (physicalPinChart (controlEmbedding q q) * rowCarryChart C) := by
        rw [← Matrix.mul_assoc, hH, Matrix.one_mul]
    _ = fieldClassInclusion C.fine embed := by
        rw [h, ← Matrix.mul_assoc, hH, Matrix.one_mul]

omit [Nonempty (Fin q)] [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))] in
/-- **The reading of the letters through the square comparison** (Lemmas 14.12 and 14.13): `Λ = H^(∘2) J = s K B`, `K`
the class inclusion of the fine left classes, `s = √(q w)`. -/
theorem rowReading_square :
    rowReading C = nativeSquareRoot q C.fine.width •
      (fieldClassInclusion leftFine embed * nativeSquareComparison embed DR.control.conjugate leftFine C.fine) := by
  have frame := native_square_comparison_frame embed DR.control.conjugate leftFine C.fine C.positive
    DR.control.compatible
  have one : 1 % period = 1 := Nat.mod_eq_of_lt C.large
  have jIso : (fieldClassInclusion C.fine embed)ᴴ * fieldClassInclusion C.fine embed = 1 :=
    fieldClassInclusion_isometry C.fine embed DR.control.compatible
  change leftPowerSourceMatrix embed (2 * (1 % period)) * rowCarryChart C = _
  rw [one, rowCarryChart_eq C, mul_one, frame.bundle, Matrix.smul_mul, Matrix.mul_assoc, jIso, Matrix.mul_one]

omit [Nonempty (Fin q)] [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))] in
/-- The row of the left carry of power one is the row of the class inclusion of the fine left classes. -/
theorem leftRow_one (x : Fin q) : leftRow leftFine 1 x = fieldClassInclusion leftFine embed x := by
  funext c
  simp only [leftRow, phasedClassChart, fieldClassInclusion, classDecoder, Matrix.of_apply, pow_one]

omit [Nonempty (Fin q)] in
/-- **The square comparison read at a colour** (Lemma 14.13): the row `x` of `W_(L,1)` applied to the comparison is a
multiple of the reading `Λ(x)` of the letter. -/
theorem squareIn_read (x : Fin q) :
    leftRow leftFine 1 x ᵥ* (squareInScale C leftFine leftCoarse (DL := DL) •
        nativeSquareComparison embed DR.control.conjugate leftFine C.fine) =
      (squareInScale C leftFine leftCoarse (DL := DL) * (nativeSquareRoot q C.fine.width)⁻¹) • rowReading C x := by
  have live : nativeSquareRoot q C.fine.width ≠ 0 := nativeSquareRoot_live C.positive C.fine.width_pos
  rw [rowReading_square C leftFine, leftRow_one, Matrix.vecMul_smul]
  funext c
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  rw [show (fieldClassInclusion leftFine embed x ᵥ* nativeSquareComparison embed DR.control.conjugate leftFine C.fine) c
      =
    (fieldClassInclusion leftFine embed * nativeSquareComparison embed DR.control.conjugate leftFine C.fine) x
        c from rfl]
  field_simp

omit [Nonempty (Fin q)] in
/-- **The inverse square comparison read at a colour** (Lemma 14.13): the reading `Λ(x)` applied to the inverse
comparison is a multiple of the row `x` of `W_(L,1)`. -/
theorem squareOut_read (x : Fin q) :
    rowReading C x ᵥ* (squareOutScale C leftFine leftCoarse (DL := DL) •
        (nativeSquareComparison embed DR.control.conjugate leftFine C.fine)ᴴ) =
      (squareOutScale C leftFine leftCoarse (DL := DL) * nativeSquareRoot q C.fine.width) • leftRow leftFine 1 x := by
  have frame := native_square_comparison_frame embed DR.control.conjugate leftFine C.fine C.positive
    DR.control.compatible
  rw [rowReading_square C leftFine, leftRow_one, Matrix.vecMul_smul]
  have row : (nativeSquareRoot q C.fine.width • (fieldClassInclusion leftFine embed *
      nativeSquareComparison embed DR.control.conjugate leftFine C.fine)) x =
      nativeSquareRoot q C.fine.width • (fieldClassInclusion leftFine embed x ᵥ*
        nativeSquareComparison embed DR.control.conjugate leftFine C.fine) := rfl
  first | rw [row, Matrix.smul_vecMul, Matrix.vecMul_vecMul, frame.coiso, Matrix.vecMul_one, smul_smul] | (rw [row]; dsimp only; rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, frame.coiso, Matrix.vecMul_one, smul_smul])

omit [Nonempty (Fin q)] [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))] in
include C in
/-- The left charges agree on grades congruent modulo the period. -/
theorem charge_identify (m : ℕ) (hm : m % period = 1 % period) :
    (fun _ : Fin 1 => ((2 * m : ℕ) : D.residuePalette.PortCurrent)) =
      (fun _ : Fin 1 => ((2 * 1 : ℕ) : D.residuePalette.PortCurrent)) := by
  funext _
  have cong : m ≡ 1 [MOD period] := hm
  have mod (o : ℕ) (h : o ∣ period) : ((2 * m : ℕ) : ZMod o) = ((2 * 1 : ℕ) : ZMod o) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact (cong.of_dvd h).mul_left 2
  exact Prod.ext (mod _ C.leftDivides) (mod _ C.rightDivides)

omit [Nonempty (Fin q)] [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))] in
include C leftFine in
/-- The left fine phases at grades congruent modulo the period agree. -/
theorem leftPhase_identify (m : ℕ) (hm : m % period = 1 % period) (x : Fin q) : β x ^ m = β x ^ 1 := by
  rw [pow_eq_pow_mod m (leftFinePhase_pow_period C leftFine x), hm,
    ← pow_eq_pow_mod 1 (leftFinePhase_pow_period C leftFine x)]

omit [Nonempty (Fin q)] [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))] in
include C leftFine in
/-- The rows of left carries at grades congruent modulo the period agree. -/
theorem leftRow_identify (m : ℕ) (hm : m % period = 1 % period) (x : Fin q) :
    leftRow leftFine m x = leftRow leftFine 1 x := by
  funext c
  simp only [leftRow, phasedClassChart, Matrix.of_apply]
  rw [leftPhase_identify C leftFine m hm x]

omit [Nonempty (Fin q)] in
/-- **The left carry of a grade congruent to one is the left carry of power one** (the grades are read modulo the
period, Lemma 14.13). -/
def leftIdentify (m : ℕ) (hm : m % period = 1 % period) :
    (leftCarryCut DL C leftFine leftCoarse m).PaidMap (leftCarryCut DL C leftFine leftCoarse 1) 1 := by
  let W := (leftCarryCut DL C leftFine leftCoarse m).retypeCurrents (charge_identify C m hm)
  let Y := leftCarryCut DL C leftFine leftCoarse 1
  have chart : W.chart = Y.chart := by
    rw [NativePacketCut.retypeCurrents_chart, leftCarryCut_chart, leftCarryCut_chart]
    congr 2
    funext x
    rw [leftPhase_identify C leftFine m hm x]
  have range : Y.chart * Y.chartᴴ * W.chart = W.chart := by
    first | rw [chart, Matrix.mul_assoc, Y.isometry, Matrix.mul_one] | (rw [chart]; dsimp only; rw [Matrix.mul_assoc, Y.isometry, Matrix.mul_one])
  refine (NativePacketCut.PaidMap.onOriginalCurrents (charge_identify C m hm) rfl
    (NativePacketCut.PaidMap.ofRangeGauge W Y range)).castMatrix ?_
  have gauge : W.gauge = Y.gauge := by
    apply Units.ext
    rw [NativePacketCut.retypeCurrents_gauge]
    rfl
  rw [gauge, div_self', Units.val_one, one_smul, ← chart, W.isometry]

end Square

end SymPlGH.Record.Direct
