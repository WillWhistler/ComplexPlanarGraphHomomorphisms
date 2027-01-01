module

public import SymPlGH.Even.Direct.CarrierWReader
public import SymPlGH.Even.Direct.CarryVariantTransport
public import SymPlGH.Even.Direct.Even.EvenRouteCarriers
public import SymPlGH.Core.PoweredSourceRatioBlocks
public import SymPlGH.Core.ProbeCompressionFaithful
public import SymPlGH.Problem.Native.NativeBankCarrier

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader square of a carrier at the gate of `A_L`

Lemma 14.24: on `W : a → b` the copy `D_(v_a)` is used on the input side of its action and `D_(v_b)`
on the carried side. They match since the carry sends `v_a` to `v_b`. At an `A` gate the reader square is the grade-zero
product of Lemma 14.13 at `a, a, b`; the copies have `c_(v,A) = v`, `v_a = s_a|_(D A)` and `σ_X(v_a) = v_b`
(Lemma 14.24);
Lemma 14.13 gives the rectangle `χ_ab` with the blocks `q⁻¹ |ρ_(xz)⟩⟨ρ_(xz)|`, `ρ_(xz)(y) = conj(H^a_(xy)) H^b_(zy)`,
and `χ_ad (I ⊗ m) = (m ⊗ I)(I ⊗ χ_bd)(χ_ab ⊗ I)` read on coefficients, with the column orthogonality of `H^b`; and
the variant `v_a` is the restriction of the source crossing `s_a` to the class range (Lemma 14.24).

**The grade-zero product on coefficients** (`leftRatio_gradeZero_entry`): for the blocks `B_(im) = q⁻¹ |ρ_(mi)⟩⟨ρ_(mi)|`
of the four-cycle of the units `a, b` and the coordinate projections `E_z` of the colours of `A_R`,
`B_(im) E_z = Σ_(u, m') (s_a)ᴴ((u, m'), (m, z)) E_u B_(im')`, `s_a` the source crossing of the unit
`a`; this is Lemma 14.13 at the units `a, a, b`, the coordinate product `m` read as the projections
`E_z`, and `χ_aa = (s_a)ᴴ`.

**Restriction to the classes** (`classChart_readerSquare`): for a chart `J` whose class columns have disjoint supports
of `w` colours with entries of modulus `w^(-1/2)`, whose range the blocks keep (`B J = J (Jᴴ B J)`), the compressed
blocks and the class projections `E_j` satisfy
`(Jᴴ B_(im) J) E_j = Σ_(j', m') r((j', m'), (m, j)) E_(j') (Jᴴ B_(im') J)`, `r` the compression of the coefficient
matrix by the neutral class chart. For the carrier of a tag this is the reader square of `θ(e_J) = E_J` at the gate of
`A_L` with `r = (v_a)ᴴ` (`carrierLeft_readerSquare`); the mate carrier has the opposite passage, the four-cycle of the
units `b, a` on the conjugate chart, and `r = (v_b)ᴴ` (`carrierLeft_readerSquare_dual`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

/-! ## The grade-zero product on coefficients -/

section GradeZero

variable {C : Type} [Fintype C] [DecidableEq C]

/-- **(Lemma 14.13) at the units `a, a, b`, on coefficients**: with the blocks `B_(km) = q⁻¹ |ρ_(mk)⟩⟨ρ_(mk)|`,
`ρ_(mk)(y) = conj(A_(my)) B_(ky)`, of a four-cycle and a Hadamard matrix `A`,
`B_(im)(x, z) [y = z] = Σ_(m') (s_A)ᴴ((x, m'), (m, z)) B_(im')(x, y)`: the column orthogonality of `A` at the shared
colour. -/
theorem leftRatio_gradeZero_entry (A B : Matrix C C ℂ) (hA : A.IsHadamard) (R : Matrix (C × C) (C × C) ℂ)
    (read : ∀ k z, passageBlock R k z = (Fintype.card C : ℂ)⁻¹ •
      Matrix.vecMulVec (poweredLeftRatio A B z k) (star (poweredLeftRatio A B z k)))
    (i m z x y : C) :
    passageBlock R i m x z * (if y = z then 1 else 0) =
      ∑ m', (checkerboardSourceCrossing A)ᴴ (x, m') (m, z) * passageBlock R i m' x y := by
  have : Nonempty C := ⟨i⟩
  have hn : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have unit : ∀ u v, star (A u v) * A u v = 1 := fun u v => Unitary.star_mul_self_of_mem (hA.apply_mem u v)
  have orth : ∑ m', star (A m' z) * A m' y = if z = y then (Fintype.card C : ℂ) else 0 := by
    have h := congrFun (congrFun hA.conjTranspose_mul z) y
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero] using h
  have term : ∀ m', (checkerboardSourceCrossing A)ᴴ (x, m') (m, z) * passageBlock R i m' x y =
      ((Fintype.card C : ℂ)⁻¹ * (Fintype.card C : ℂ)⁻¹ * star (A m x) * A m z * B i x * star (B i y)) *
        (star (A m' z) * A m' y) := by
    intro m'
    rw [read]
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, poweredLeftRatio, Pi.star_apply, smul_eq_mul,
      Matrix.conjTranspose_apply, checkerboardSourceCrossing, Matrix.of_apply, checkerboardEncoderPhase_apply,
      star_mul, star_star, star_inv₀, star_natCast]
    linear_combination ((Fintype.card C : ℂ)⁻¹ * (Fintype.card C : ℂ)⁻¹ * star (A m x) * A m z * B i x *
      star (B i y) * star (A m' z) * A m' y) * unit m' x
  rw [Finset.sum_congr rfl fun m' _ => term m', ← Finset.mul_sum, orth, read]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, poweredLeftRatio, Pi.star_apply, smul_eq_mul, star_mul,
    star_star]
  by_cases h : y = z
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
    linear_combination (-((Fintype.card C : ℂ)⁻¹ * star (A m x) * A m z * B i x * star (B i z))) *
      inv_mul_cancel₀ hn
  · simp only [h, Ne.symm h, ite_false, mul_zero]

/-- The opposite of a four-cycle is the four-cycle of the exchanged units: the transposed blocks of `ρ^(AB)` are the
blocks of `ρ^(BA)`. -/
theorem oppositeRatio_read (A B : Matrix C C ℂ) (R : Matrix (C × C) (C × C) ℂ)
    (read : ∀ k z, passageBlock R k z = (Fintype.card C : ℂ)⁻¹ •
      Matrix.vecMulVec (poweredLeftRatio A B z k) (star (poweredLeftRatio A B z k))) :
    ∀ k z, passageBlock (oppositeProbePassage R) k z = (Fintype.card C : ℂ)⁻¹ •
      Matrix.vecMulVec (poweredLeftRatio B A z k) (star (poweredLeftRatio B A z k)) := by
  intro k z
  rw [passageBlock_oppositeProbePassage, read]
  ext u v
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, poweredLeftRatio, Pi.star_apply,
    star_mul, star_star, smul_eq_mul]
  ring

end GradeZero

/-! ## Restriction to a class chart -/

section ClassChart

variable {Y C P : Type} [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]

/-- The turned passage of a compression is the compression of the turned passage by the conjugate chart. -/
theorem oppositeProbePassage_restrictProbePassage (J : Matrix C Y ℂ) (R : Matrix (C × P) (P × C) ℂ) :
    oppositeProbePassage (restrictProbePassage J R) =
      restrictProbePassage (J.map star) (oppositeProbePassage R) := by
  ext ⟨y, a⟩ ⟨b, y'⟩
  simp only [oppositeProbePassage, restrictProbePassage, Matrix.submatrix_apply, Matrix.transpose_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, star_star, passageBlock, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The conjugate of a chart supported on the classes is supported on the classes. -/
theorem classChart_map_star_zero {fine : C → Y} {J : Matrix C Y ℂ} (hJ : ∀ a c, fine a ≠ c → J a c = 0) :
    ∀ a c, fine a ≠ c → J.map star a c = 0 := by
  intro a c h
  rw [Matrix.map_apply, hJ a c h, star_zero]

/-- A chart supported on the classes, in the form `if fine a = c then κ a else 0`. -/
theorem classChart_entry {fine : C → Y} {J : Matrix C Y ℂ} {κ : C → ℂ} (hJ0 : ∀ a c, fine a ≠ c → J a c = 0)
    (hJ1 : ∀ a, J a (fine a) = κ a) (a : C) (c : Y) : J a c = if fine a = c then κ a else 0 := by
  by_cases h : fine a = c
  · rw [ite_eq_left h, ← h, hJ1]
  · rw [ite_eq_right h, hJ0 a c h]

/-- **A reader square of the colour projections restricts to the class projections of a class chart**
(Lemma 14.13 restricted to `W` and `D`): with `J` supported on the classes, `|J_(a, c)|² = w⁻¹` on its class, the
blocks keeping the range of `J`, and `V` the neutral class chart. -/
theorem classChart_readerSquare (fine : C → Y) (w : ℕ) (J V : Matrix C Y ℂ) (κ : C → ℂ) (ν : ℂ)
    (hJ0 : ∀ a c, fine a ≠ c → J a c = 0) (hJ1 : ∀ a, J a (fine a) = κ a) (hκ : ∀ a, star (κ a) * κ a = (w : ℂ)⁻¹)
    (hV0 : ∀ a c, fine a ≠ c → V a c = 0) (hV1 : ∀ a, V a (fine a) = ν) (hν : star ν * ν = (w : ℂ)⁻¹)
    (R X : Matrix (C × P) (P × C) ℂ)
    (slide : ∀ a b, passageBlock R a b * J = J * passageBlock (restrictProbePassage J R) a b)
    (sq : ∀ i m z x y, passageBlock R i m x z * (if y = z then 1 else 0) =
      ∑ m', X (x, m') (m, z) * passageBlock R i m' x y)
    (i m : P) (j : Y) :
    passageBlock (restrictProbePassage J R) i m * embeddedOperator (diagonalReaderOf (Equiv.refl Y)) j =
      ∑ j', ∑ m', restrictProbePassage V X (j', m') (m, j) •
        (embeddedOperator (diagonalReaderOf (Equiv.refl Y)) j' * passageBlock (restrictProbePassage J R) i m') := by
  have hJ : ∀ a c, J a c = if fine a = c then κ a else 0 := classChart_entry hJ0 hJ1
  have hV : ∀ a c, V a c = if fine a = c then ν else 0 := classChart_entry hV0 hV1
  let cf : P → C → ℂ := fun m' a => ∑ z, if fine z = j then X (a, m') (m, z) else 0
  have M1 : J * embeddedOperator (diagonalReaderOf (Equiv.refl Y)) j =
      Matrix.diagonal (fun z => if fine z = j then (1 : ℂ) else 0) * J := by
    ext a c
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single j]
    · by_cases hc : c = j
      · by_cases hf : fine a = j
        · simp [embeddedOperator_diagonalReaderOf, hJ, hc, hf]
        · simp [embeddedOperator_diagonalReaderOf, hJ, hc, hf]
      · by_cases hf : fine a = j
        · simp [embeddedOperator_diagonalReaderOf, hJ, hf, hc, Ne.symm hc]
        · simp [embeddedOperator_diagonalReaderOf, hJ, hc, hf]
    · intro x _ hx
      simp [embeddedOperator_diagonalReaderOf, hx]
    · simp
  have M2 : passageBlock R i m * Matrix.diagonal (fun z => if fine z = j then (1 : ℂ) else 0) =
      ∑ m', Matrix.diagonal (cf m') * passageBlock R i m' := by
    ext a b
    simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.diagonal_mul]
    have e1 : passageBlock R i m a b * (if fine b = j then (1 : ℂ) else 0) =
        ∑ z, if fine z = j then passageBlock R i m a z * (if b = z then 1 else 0) else 0 := by
      rw [Finset.sum_eq_single b]
      · by_cases hb : fine b = j <;> simp [hb]
      · intro z _ hz
        simp [Ne.symm hz]
      · simp
    have e2 : ∀ z, (if fine z = j then passageBlock R i m a z * (if b = z then 1 else 0) else 0) =
        ∑ m', (if fine z = j then X (a, m') (m, z) else 0) * passageBlock R i m' a b := by
      intro z
      by_cases hz : fine z = j
      · simp only [ite_eq_left hz]
        exact sq i m z a b
      · simp [hz]
    rw [e1, Finset.sum_congr rfl fun z _ => e2 z, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [cf, Finset.sum_mul]
  have M3 : ∀ c : C → ℂ, Jᴴ * Matrix.diagonal c * J =
      Matrix.diagonal (fun e => (w : ℂ)⁻¹ * ∑ a, if fine a = e then c a else 0) := by
    intro c
    ext e e'
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hJ]
    by_cases hee : e = e'
    · rw [ite_eq_left hee, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : fine a = e
      · have ha' : fine a = e' := ha.trans hee
        rw [ite_eq_left ha, ite_eq_left ha', ite_eq_left ha, ← hκ a]
        ring
      · have ha' : fine a ≠ e' := fun h => ha (h.trans hee.symm)
        rw [ite_eq_right ha, ite_eq_right ha', ite_eq_right ha]
        simp
    · rw [ite_eq_right hee]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : fine a = e
      · have hne : fine a ≠ e' := fun h => hee (ha.symm.trans h)
        rw [ite_eq_right hne, mul_zero]
      · simp [ha]
  have M4 : ∀ j' m', restrictProbePassage V X (j', m') (m, j) =
      (w : ℂ)⁻¹ * ∑ a, if fine a = j' then cf m' a else 0 := by
    intro j' m'
    change (Vᴴ * passageBlock X m' m * V) j' j = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hV, passageBlock, cf, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : fine a = j'
    · rw [ite_eq_left ha, ite_eq_left ha, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : fine z = j
      · rw [ite_eq_left hz, ite_eq_left hz, ← hν]
        ring
      · rw [ite_eq_right hz, ite_eq_right hz]
        simp
    · rw [ite_eq_right ha, ite_eq_right ha]
      simp
  calc passageBlock (restrictProbePassage J R) i m * embeddedOperator (diagonalReaderOf (Equiv.refl Y)) j
      = Jᴴ * (passageBlock R i m * Matrix.diagonal (fun z => if fine z = j then (1 : ℂ) else 0)) * J := by
        rw [restrictProbePassage_block, Matrix.mul_assoc, M1]
        simp only [Matrix.mul_assoc]
    _ = ∑ m', Jᴴ * Matrix.diagonal (cf m') * (passageBlock R i m' * J) := by
        rw [M2, Matrix.mul_sum, Matrix.sum_mul]
        simp only [Matrix.mul_assoc]
    _ = ∑ m', (Jᴴ * Matrix.diagonal (cf m') * J) * passageBlock (restrictProbePassage J R) i m' := by
        simp only [slide, Matrix.mul_assoc]
    _ = ∑ m', Matrix.diagonal (fun e => (w : ℂ)⁻¹ * ∑ a, if fine a = e then cf m' a else 0) *
          passageBlock (restrictProbePassage J R) i m' := by
        simp only [M3]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m' _ => ?_
        ext e e'
        rw [Matrix.diagonal_mul, Matrix.sum_apply, Finset.sum_eq_single e]
        · rw [M4, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_eq_single e]
          · simp [embeddedOperator_diagonalReaderOf]
          · intro x _ hx
            simp [embeddedOperator_diagonalReaderOf, hx]
          · simp
        · intro j' _ hj'
          rw [Matrix.smul_apply, Matrix.mul_apply]
          simp [embeddedOperator_diagonalReaderOf, Ne.symm hj']
        · simp

end ClassChart

/-! ## The carrier of a tag at the gate of `A_L` -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- The chart of the carrier of a tag: the fine classes with the phases of its power. -/
abbrev tagCarryChart (tag : RightCarryLabel period phasePeriod) : Matrix (Fin q) (carrierFine D DR) ℂ :=
  (FramedProductData.rightCarryChartForControl (half := tag.power.val) D DR.control C.positive C.hadamard C.fine
    (C.coarse tag.power)).carryChart

/-- The neutral chart of the fine classes. -/
abbrev baseNeutralChart : Matrix (Fin q) (carrierFine D DR) ℂ :=
  (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine
    C.fine).neutralChart

/-- The normalized four-cycle of the source path of a tag (Lemma 14.13). -/
abbrev tagLeftCycle (tag : RightCarryLabel period phasePeriod) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  (q : ℂ)⁻¹ • leftChargedCycleMatrix D.presentation.field.complexEmbedding tag.start.val tag.finish.val

/-- The blocks of the normalized four-cycle of a source path are the rank-one projections of the ratios. -/
theorem leftCycle_read (s f : NativeSourceUnit period phasePeriod) :
    ∀ z y, passageBlock ((q : ℂ)⁻¹ • leftChargedCycleMatrix D.presentation.field.complexEmbedding s.val f.val) z y =
      (Fintype.card (Fin q) : ℂ)⁻¹ • Matrix.vecMulVec
        (poweredLeftRatio (C.source DL.control s).matrix (C.source DL.control f).matrix y z)
        (star (poweredLeftRatio (C.source DL.control s).matrix (C.source DL.control f).matrix y z)) := by
  intro z y
  rw [Fintype.card_fin]
  change (q : ℂ)⁻¹ • passageBlock (leftChargedCycleMatrix _ _ _) z y = _
  rw [leftChargedCycleMatrix_block]
  rfl

/-- **The adjoint of the variant of a source is the compression of the adjoint source crossing by the neutral class
chart** (Lemma 14.24: `v_a = s_a|_(D A)`). -/
theorem codeStrandL_classCode_adjoint (t : NativeSourceUnit period phasePeriod) :
    (codeStrandL D DL DR C t .classCode)ᴴ =
      restrictProbePassage (baseNeutralChart D DR C) (checkerboardSourceCrossing (C.source DL.control t).matrix)ᴴ := by
  change ((restrictProbePassage (baseNeutralChart D DR C)
    (checkerboardSourceCrossing (C.source DL.control t).matrixᴴ))ᴴ)ᴴ = _
  rw [Matrix.conjTranspose_conjTranspose, checkerboardSourceCrossing_conjTranspose]


/-- The carry chart of every power has the fine classes of the colours of `A_R`. -/
theorem tagChart_fine (tag : RightCarryLabel period phasePeriod) :
    (FramedProductData.rightCarryChartForControl (half := tag.power.val) D DR.control C.positive C.hadamard C.fine
      (C.coarse tag.power)).fine =
      SymPlGH.Envelope.fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) :=
  rfl

/-- The carry chart of every power has the width of the fine classes. -/
theorem tagChart_fineWidth (tag : RightCarryLabel period phasePeriod) :
    (FramedProductData.rightCarryChartForControl (half := tag.power.val) D DR.control C.positive C.hadamard C.fine
      (C.coarse tag.power)).fineWidth = C.fine.width :=
  rfl

/-- The base chart has the fine classes of the colours of `A_R`. -/
theorem baseChart_fine :
    (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine C.fine).fine =
      SymPlGH.Envelope.fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) :=
  rfl

/-- The base chart has the width of the fine classes. -/
theorem baseChart_fineWidth :
    (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine
      C.fine).fineWidth = C.fine.width :=
  rfl

/-- The chart of the carrier of a tag is supported on the fine classes. -/
theorem tagCarryChart_zero (tag : RightCarryLabel period phasePeriod) (a : Fin q) (c : carrierFine D DR)
    (h : SymPlGH.Envelope.fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) a ≠
      c) :
    tagCarryChart D DR C tag a c = 0 := by
  simp only [tagCarryChart, NativeCarryChart.carryChart, phasedClassChart, Matrix.of_apply]
  rw [tagChart_fine, ite_eq_right h]

/-- The class entries of the chart of the carrier of a tag. -/
theorem tagCarryChart_class (tag : RightCarryLabel period phasePeriod) (a : Fin q) :
    tagCarryChart D DR C tag a
        (SymPlGH.Envelope.fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) a) =
      (balancedCopyScale C.fine.width)⁻¹ * D.presentation.field.complexEmbedding
        ((FramedProductData.rightCarryChartForControl (half := tag.power.val) D DR.control C.positive C.hadamard
          C.fine (C.coarse tag.power)).finePhase a) := by
  simp only [tagCarryChart, NativeCarryChart.carryChart, phasedClassChart, Matrix.of_apply, Function.comp_apply]
  rw [tagChart_fine, tagChart_fineWidth, ite_eq_left rfl]

/-- The neutral chart is supported on the fine classes. -/
theorem baseNeutralChart_zero (a : Fin q) (c : carrierFine D DR)
    (h : SymPlGH.Envelope.fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) a ≠
      c) :
    baseNeutralChart D DR C a c = 0 := by
  simp only [baseNeutralChart, NativeCarryChart.neutralChart, phasedClassChart, Matrix.of_apply]
  rw [baseChart_fine, ite_eq_right h]

/-- The class entries of the neutral chart. -/
theorem baseNeutralChart_class (a : Fin q) :
    baseNeutralChart D DR C a
        (SymPlGH.Envelope.fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) a) =
      (balancedCopyScale C.fine.width)⁻¹ * 1 := by
  simp only [baseNeutralChart, NativeCarryChart.neutralChart, phasedClassChart, Matrix.of_apply]
  rw [baseChart_fine, baseChart_fineWidth, ite_eq_left rfl]

/-- The class entries of the chart of a tag have modulus `w^(-1/2)`. -/
theorem tagCarryChart_norm (tag : RightCarryLabel period phasePeriod) (a : Fin q) :
    star ((balancedCopyScale C.fine.width)⁻¹ * D.presentation.field.complexEmbedding
        ((FramedProductData.rightCarryChartForControl (half := tag.power.val) D DR.control C.positive C.hadamard
          C.fine (C.coarse tag.power)).finePhase a)) *
      ((balancedCopyScale C.fine.width)⁻¹ * D.presentation.field.complexEmbedding
        ((FramedProductData.rightCarryChartForControl (half := tag.power.val) D DR.control C.positive C.hadamard
          C.fine (C.coarse tag.power)).finePhase a)) = (C.fine.width : ℂ)⁻¹ := by
  rw [star_mul, star_inv₀, balancedCopyScale_star]
  have unit := (FramedProductData.rightCarryChartForControl (half := tag.power.val) D DR.control C.positive
    C.hadamard C.fine (C.coarse tag.power)).fineUnit a
  calc _ = ((balancedCopyScale C.fine.width)⁻¹ * (balancedCopyScale C.fine.width)⁻¹) *
        (star (D.presentation.field.complexEmbedding ((FramedProductData.rightCarryChartForControl
          (half := tag.power.val) D DR.control C.positive C.hadamard C.fine (C.coarse tag.power)).finePhase a)) *
          D.presentation.field.complexEmbedding ((FramedProductData.rightCarryChartForControl
            (half := tag.power.val) D DR.control C.positive C.hadamard C.fine (C.coarse tag.power)).finePhase a)) := by
        ring
    _ = _ := by
        rw [← mul_inv, balancedCopyScale_sq, unit, mul_one]

/-- The entries of the neutral chart have modulus `w^(-1/2)`. -/
theorem baseNeutralChart_norm :
    star ((balancedCopyScale C.fine.width)⁻¹ * 1) * ((balancedCopyScale C.fine.width)⁻¹ * 1) =
      (C.fine.width : ℂ)⁻¹ := by
  rw [mul_one, star_inv₀, balancedCopyScale_star, ← mul_inv, balancedCopyScale_sq]

/-- **The reader square of a carrier at the gate of `A_L`** (Lemma 14.24; at an `A` gate the reader square
is the grade-zero product of Lemma 14.13 at `a, a, b`): with `h` the passage of `A_L` through the carrier of a
tag on the path `a → b` and `θ(e_J) = E_J`, `h_(k c) E_j = Σ_(j', d) (v_a)ᴴ((j', d), (c, j)) E_(j') h_(k d)`. -/
theorem carrierLeft_readerSquare (tag : RightCarryLabel period phasePeriod) (k c : Fin q) (j : carrierFine D DR) :
    passageBlock (C.packetAt DL.control tag).val.left.operator k c *
        embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) j =
      ∑ j', ∑ d, (codeStrandL D DL DR C tag.start .classCode)ᴴ (j', d) (c, j) •
        (embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) j' *
          passageBlock (C.packetAt DL.control tag).val.left.operator k d) := by
  have leftW : (C.packetAt DL.control tag).val.left.operator =
      restrictProbePassage (tagCarryChart D DR C tag) (tagLeftCycle D tag) :=
    C.packetAt_leftRead DL.control tag
  have Pblocks := powered_left_ratio_block_projections (C.source DL.control tag.start).hadamard
    (C.source DL.control tag.finish).hadamard _ (leftCycle_read D DL DR C tag.start tag.finish)
  have Wunit : (restrictProbePassage (tagCarryChart D DR C tag) (tagLeftCycle D tag))ᴴ *
      restrictProbePassage (tagCarryChart D DR C tag) (tagLeftCycle D tag) = 1 := by
    rw [← leftW]
    exact (C.packetAt DL.control tag).val.left.blocks.unitary.1
  have slide := restrictProbePassage_block_slide_of_isometry _
    (FramedProductData.rightCarryChartForControl (half := tag.power.val) D DR.control C.positive C.hadamard C.fine
      (C.coarse tag.power)).carryChart_isometry _ Pblocks.unitary.1 Wunit
  rw [codeStrandL_classCode_adjoint, leftW]
  exact classChart_readerSquare _ _ _ _ _ _ (tagCarryChart_zero D DR C tag) (tagCarryChart_class D DR C tag)
    (tagCarryChart_norm D DR C tag) (baseNeutralChart_zero D DR C) (baseNeutralChart_class D DR C)
    (baseNeutralChart_norm D DR C) _ _ slide
    (fun i m z x y => leftRatio_gradeZero_entry _ _ (C.source DL.control tag.start).hadamard _
      (leftCycle_read D DL DR C tag.start tag.finish) i m z x y) k c j

/-- **The reader square of the mate carrier at the gate of `A_L`** (Lemma 14.24: `D_(v_b)` on the
carried side; Lemma 14.13 at the units `b, b, a`): the mate passage is the four-cycle of the path
`b → a` on the conjugate chart, and
`h_(k c) E_j = Σ_(j', d) (v_b)ᴴ((j', d), (c, j)) E_(j') h_(k d)`. -/
theorem carrierLeft_readerSquare_dual (tag : RightCarryLabel period phasePeriod) (k c : Fin q)
    (j : carrierFine D DR) :
    passageBlock (oppositeProbePassage (C.packetAt DL.control tag).val.left.operator) k c *
        embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) j =
      ∑ j', ∑ d, (codeStrandL D DL DR C tag.finish .classCode)ᴴ (j', d) (c, j) •
        (embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) j' *
          passageBlock (oppositeProbePassage (C.packetAt DL.control tag).val.left.operator) k d) := by
  have leftW : (C.packetAt DL.control tag).val.left.operator =
      restrictProbePassage (tagCarryChart D DR C tag) (tagLeftCycle D tag) :=
    C.packetAt_leftRead DL.control tag
  have Pblocks := powered_left_ratio_block_projections (C.source DL.control tag.start).hadamard
    (C.source DL.control tag.finish).hadamard _ (leftCycle_read D DL DR C tag.start tag.finish)
  have oppW : oppositeProbePassage (C.packetAt DL.control tag).val.left.operator =
      restrictProbePassage ((tagCarryChart D DR C tag).map star) (oppositeProbePassage (tagLeftCycle D tag)) := by
    rw [leftW, oppositeProbePassage_restrictProbePassage]
  have iso : ((tagCarryChart D DR C tag).map star)ᴴ * (tagCarryChart D DR C tag).map star = 1 :=
    map_star_iso (FramedProductData.rightCarryChartForControl (half := tag.power.val) D DR.control C.positive
      C.hadamard C.fine (C.coarse tag.power)).carryChart_isometry
  have Wunit : (restrictProbePassage ((tagCarryChart D DR C tag).map star)
      (oppositeProbePassage (tagLeftCycle D tag)))ᴴ *
      restrictProbePassage ((tagCarryChart D DR C tag).map star) (oppositeProbePassage (tagLeftCycle D tag)) = 1 := by
    rw [← oppW]
    exact (CheckerboardBlockProjections.opposite (C.packetAt DL.control tag).val.left.blocks).unitary.1
  have slide := restrictProbePassage_block_slide_of_isometry _ iso _
    (CheckerboardBlockProjections.opposite Pblocks).unitary.1 Wunit
  rw [codeStrandL_classCode_adjoint, oppW]
  exact classChart_readerSquare _ _ _ _ _ _ (classChart_map_star_zero (tagCarryChart_zero D DR C tag))
    (fun a => by rw [Matrix.map_apply, tagCarryChart_class])
    (fun a => by rw [star_star, mul_comm]; exact tagCarryChart_norm D DR C tag a)
    (baseNeutralChart_zero D DR C) (baseNeutralChart_class D DR C) (baseNeutralChart_norm D DR C) _ _ slide
    (fun i m z x y => leftRatio_gradeZero_entry _ _ (C.source DL.control tag.finish).hadamard _
      (oppositeRatio_read _ _ _ (leftCycle_read D DL DR C tag.start tag.finish)) i m z x y) k c j

end SymPlGH.Record.Direct
