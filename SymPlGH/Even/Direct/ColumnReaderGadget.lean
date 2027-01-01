module

public import SymPlGH.Even.Direct.FieldDecoderColumn
public import SymPlGH.Problem.Placed.PlacedFieldEnvelopeJoin
public import SymPlGH.Problem.Placed.PlacedFieldRange
public import SymPlGH.Problem.Field.FieldReaderRangeIsometry
public import SymPlGH.Problem.Placed.PlacedFieldDecoderRead
public import SymPlGH.Problem.Marked.MarkedTypedCutRead
public import SymPlGH.Problem.NativeField.NativeFieldDecoderAlignedCurrents

@[expose] public section

attribute [local simp] Function.swap

/-!
# The native column decoder gadget

Lemmas 14.13 and 14.21. At a carry label `tag` of
power `r` and a right field `mark` read by the placed reader `F` at exponents `(a, b)` with `a + 2r ≡ b`, the carry
projector `W` of the label, `F` and the gathered decoder of `W` and the Gram of `F` sew to one placed gadget
`B = ((W ⊗ F̄)^† ; k_f)` from the carry port and the two left ports of the reader to one right port
(`table_placedFieldDecoder_onEnvelope`). Its table at the output colour `x` is a nonzero multiple of the range
projector of the carry read at `x` times the field rows of `(a, b)` at `x` on the two left ports, in the port order of
the reader (`columnReaderPlaced`, `exists_columnReaderGadget`).

* `MarkedRectangularOperator.withShoreResidues`: the same gadget with currents of equal residues on the shores.
* `columnReaderPlaced`: the placed matrix of the gadget.
* `exists_columnReaderGadget`: the gadget.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Envelope
open scoped BigOperators Matrix Kronecker

/-- The same placed gadget with the current of each port replaced by one of the same residue on its shore. -/
def _root_.SymPlGH.TwoSorted.MarkedRectangularOperator.withShoreResidues {l r n m : ℕ} {P : Presentation l r}
    {R : ResiduePalette P} {u : Fin n → Bool} {v : Fin m → Bool} {p p' : Fin n → R.PortCurrent}
    {s s' : Fin m → R.PortCurrent} (G : MarkedRectangularOperator R u v p s)
    (source : ∀ i, if u i then (p i).2 = (p' i).2 else (p i).1 = (p' i).1)
    (target : ∀ i, if v i then (s i).2 = (s' i).2 else (s i).1 = (s' i).1) :
    MarkedRectangularOperator R u v p' s' where
  gadget := G.gadget
  entry i := by
    have same := source i
    cases side : u i <;> simp only [side, Bool.false_eq_true, ite_false, ite_true] at same
    all_goals simpa only [ResiduePalette.CurrentNeutral, side, Bool.false_eq_true, ite_false, ite_true,
      Prod.fst_add, Prod.snd_add, same] using G.entry i
  exit i := by
    have same := target i
    cases side : v i <;> simp only [side, Bool.false_eq_true, ite_false, ite_true] at same
    all_goals simpa only [ResiduePalette.CurrentNeutral, side, Bool.false_eq_true, ite_false, ite_true,
      Prod.fst_sub, Prod.snd_sub, same] using G.exit i

/-- Adding shore residues to a marked rectangular operator keeps its table. -/
theorem _root_.SymPlGH.TwoSorted.MarkedRectangularOperator.table_withShoreResidues {l r n m : ℕ}
    {P : Presentation l r} {R : ResiduePalette P} {u : Fin n → Bool} {v : Fin m → Bool}
    {p p' : Fin n → R.PortCurrent} {s s' : Fin m → R.PortCurrent} (G : MarkedRectangularOperator R u v p s)
    (source : ∀ i, if u i then (p i).2 = (p' i).2 else (p i).1 = (p' i).1)
    (target : ∀ i, if v i then (s i).2 = (s' i).2 else (s i).1 = (s' i).1) :
    (G.withShoreResidues source target).table = G.table := rfl

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DR : NativeBankShoreData T}

/-- **The placed matrix of the column reader gadget** (Lemma 14.13): at the colour `x`, the range projector of the
carry of `tag` read at the pin of `x` (divided by its scale), times the field rows at `x` on the two left ports in
the port order of the reader. -/
def columnReaderPlaced (DL : NativeBankShoreData L) (C : D.RightEntranceCarriers DR.control period phasePeriod)
    (tag : RightCarryLabel period phasePeriod)
    (rows : Fin q → Fin q × Fin q → D.presentation.field.K) (x : Fin q) (y : Fin (1 + 2) → Fin q ⊕ Fin q) :
    D.presentation.field.K :=
  ((((C.packetAt DL.control tag).val.cut.projectorScale)⁻¹ : D.presentation.field.Kˣ) : D.presentation.field.K) *
      (C.packetAt DL.control tag).val.cut.projector.table (controlEmbedding q q x) (fun i => y (Fin.castAdd 2 i)) *
    ∑ p : Fin q × Fin q, if (fun i => y (Fin.natAdd 1 i)) = outputEmbedding q q p then rows x p else 0

omit [Nonempty (Fin q)] in
/-- **The reader order is the transposed field** (Lemma 14.13): the placed matrix of the column reader gadget at the
rows `V` is the placed matrix of the column decoder at the transposed rows `p ↦ V y p.swap`. -/
theorem columnReaderPlaced_eq_columnPlaced (DL : NativeBankShoreData L)
    (C : D.RightEntranceCarriers DR.control period phasePeriod) (tag : RightCarryLabel period phasePeriod)
    (rows : Fin q → Fin q × Fin q → D.presentation.field.K) (x : Fin q) (y : Fin (1 + 2) → Fin q ⊕ Fin q) :
    columnReaderPlaced DL C tag rows x y = columnPlaced DL C tag (fun c p => rows c p.swap) x y := by
  unfold columnReaderPlaced columnPlaced
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
  have hp : outputEmbedding q q p = physicalChannelNumbering
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) ((Equiv.prodComm _ _) p) := by
    funext i
    fin_cases i <;> rfl
  rw [hp]
  simp

omit [Nonempty (Fin q)] in
/-- A chart through the pins of the right colours, read at two pins. -/
theorem pinChart_gram_pin {X : Type} [Fintype X] (N : Matrix (Fin q) X ℂ) (a b : Fin q) :
    ((physicalPinChart (controlEmbedding q q) * N) * (physicalPinChart (controlEmbedding q q) * N)ᴴ)
      (controlEmbedding q q a) (controlEmbedding q q b) = (N * Nᴴ) a b := by
  rw [Matrix.mul_assoc, physicalPinChart_mul_pin, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, physicalPinChart_mul_pin]

section Gadget

variable (DL : NativeBankShoreData L) (C : D.RightEntranceCarriers DR.control period phasePeriod)

local notation "embed" => D.presentation.field.complexEmbedding
local notation "conj" => DR.control.conjugate
local notation "Kd" => D.presentation.field.K

omit [Nonempty (Fin q)] in
/-- **The native column reader gadget** (Lemmas 14.13 and 14.21): at a carry label `tag` of power `r` and a right field
`mark` read by the placed reader `F` at exponents `(a, b)` with `a + 2r ≡ b` (the reader's current then cancels the
carry's), the sewn decoder `((W ⊗ F̄)^†; k_f)` of the carry projector `W` and `F` is a placed gadget from the carry
port and the two left ports of the reader to one right port, a nonzero multiple of `columnReaderPlaced` at the rows
of `(a, b)` at every output colour. At the exponents of the label, `(a, b) = (finish, start)`, it reads the field
rows of the label in the port order of the reader; at the negated exchanged exponents it reads them in the order of
the bank (`transposedRows_rightRequestedRows`). -/
theorem exists_columnReaderGadget (tag : RightCarryLabel period phasePeriod) (a b : Fin period)
    (difference : a.val + 2 * tag.power.val ≡ b.val [MOD period])
    (mark : Fin D.presentation.rightFields.length)
    (grade : fieldDegree a b % period ≡ D.residuePalette.right_grade mark [MOD D.residuePalette.rightOrder])
    {mass : ℕ} (chart : FieldReaderClassChart DR.control.conjugate
      (rightRequestedRows DR.control.conjugate (D.presentation.rightFields.get mark) a b) mass)
    [Fintype (FieldReaderClass (rightRequestedRows DR.control.conjugate (D.presentation.rightFields.get mark) a b))]
    (positive : 0 < mass) :
    ∃ B : MarkedRectangularOperator D.residuePalette (Fin.append (fun _ : Fin 1 => true) leftOutputs) rightControl
        (Fin.append (fun _ : Fin 1 => -((2 * tag.power.val : ℕ) : D.residuePalette.PortCurrent)) 0) 0,
      ∃ c : Kd, c ≠ 0 ∧ ∀ x y, B.table (controlEmbedding q q x) y =
        c * columnReaderPlaced DL C tag
          (rightRequestedRows DR.control.conjugate (D.presentation.rightFields.get mark) a b) x y := by
  classical
  set rows := rightRequestedRows DR.control.conjugate (D.presentation.rightFields.get mark) a b with hrows
  let W := (C.packetAt DL.control tag).val
  let J := (D.rightCarryChartForControl (half := tag.power.val) DR.control C.positive C.hadamard C.fine
    (C.coarse tag.power)).carryChart
  have chartW : W.cut.chart = physicalPinChart (controlEmbedding q q) * J := by
    rw [(C.packetAt DL.control tag).property]
    rfl
  have isoJ : Jᴴ * J = 1 := (D.rightCarryChartForControl (half := tag.power.val) DR.control C.positive C.hadamard
    C.fine (C.coarse tag.power)).carryChart_isometry
  let M := DR.control.mirror
  have edge (a b : Fin q) : D.presentation.block a b ^ (M.period-1) = conj (D.presentation.block a b) :=
    (embed).injective ((DR.control.edge a b).trans (DR.control.compatible _).symm)
  have left (m : Fin D.presentation.leftFields.length) (a : Fin q) :
      D.presentation.leftFields.get (M.leftLabel m) a = conj (D.presentation.leftFields.get m a) :=
    (embed).injective ((DR.control.left m a).trans (DR.control.compatible _).symm)
  have right (m : Fin D.presentation.rightFields.length) (b : Fin q) :
      D.presentation.rightFields.get (M.rightLabel m) b = conj (D.presentation.rightFields.get m b) :=
    (embed).injective ((DR.control.right m b).trans (DR.control.compatible _).symm)
  have periodPositive : 0 < period := by have := C.large; omega
  let F₀ := placedReader D.residuePalette a b periodPositive C.leftDivides C.rightDivides mark grade
  have cancels := fieldReaderCurrent_cancels_rightCarry (R := D.residuePalette) a b (2 * tag.power.val)
    C.rightDivides difference
  let F : MarkedRectangularOperator D.residuePalette rightControl leftOutputs
      (fun _ : Fin 1 => -((2 * tag.power.val : ℕ) : D.residuePalette.PortCurrent)) 0 :=
    F₀.withShoreResidues (fun i => by
      have h := cancels i
      simp only [Pi.neg_apply, Prod.snd_neg, neg_inj] at h
      simpa only [rightControl, ite_true, Prod.snd_neg] using h) (fun i => by simp [leftOutputs])
  have read : ∀ y p, F.table (outputEmbedding q q p) (controlEmbedding q q y) = (q : Kd) * rows y p := by
    intro y p
    rw [table_withShoreResidues]
    exact placedReader_table_eq_current D.residuePalette a b periodPositive C.leftDivides
      C.rightDivides mark grade C.positive C.torsion embed conj DR.control.compatible y p.1 p.2
  let Kc := fieldClassInclusion chart embed
  let Vr := fieldRangeInclusion embed rows mass
  let t : ℂ := star (embed (q : Kd)) * ((Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (chart.width : ℝ) : ℂ))
  have fieldRead : ((F.conjugate M).table.submatrix (outputEmbedding q q) (controlEmbedding q q)).map embed =
      t • (Vr * Kcᴴ) := by
    rw [placedConjugateFieldMatrix_table F M embed conj DR.control.compatible edge left right rows (q : Kd) read,
      conjugatedFieldMatrix_factor chart embed positive, smul_smul]
  let sW : ℂ := embed (W.cut.projectorScale : Kd)
  have squareRead : (W.cut.projector.table.submatrix (controlEmbedding q q) (controlEmbedding q q)).map embed =
      sW • (J * Jᴴ) := by
    ext a b
    have h := congrFun (congrFun W.cut.projectorRead (controlEmbedding q q a)) (controlEmbedding q q b)
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, h, chartW]
    rw [pinChart_gram_pin]
  have sewn := table_placedFieldDecoder_onEnvelope W.cut.projector F W.cut.projector M embed
    DR.control.edge DR.control.left DR.control.right (controlEmbedding q q) J J Kc Vr sW t 1
    (occupiedFieldDecoder W.cut.projector (placedReaderGram F M) embed J Kc) squareRead fieldRead
    (one_smul _ _).symm
  let sY : ℂ := embed ((q : Kd) * conj (q : Kd)) * ((mass : ℂ) * (chart.width : ℂ))
  have gramRead : ((placedReaderGram F M).table.submatrix (controlEmbedding q q) (controlEmbedding q q)).map embed =
      sY • (Kc * Kcᴴ) := by
    rw [placedReaderGram_table F M embed conj DR.control.compatible edge left right rows (q : Kd) read]
    ext a b
    have h := congrFun (congrFun (fieldReaderGram_eq_classInclusion_projector chart embed DR.control.compatible) a) b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
    rw [map_mul, h]
    simp only [sY, Kc]
    ring
  have Dd := occupiedFieldDecoder_apply W.cut.projector (placedReaderGram F M) embed J Kc isoJ
    (fieldClassInclusion_isometry chart embed DR.control.compatible) sW sY squareRead gramRead
  have hJJ : ∀ x j, (J * Jᴴ) x j = embed ((((W.cut.projectorScale)⁻¹ : Kdˣ) : Kd) *
      W.cut.projector.table (controlEmbedding q q x) (controlEmbedding q q j)) := by
    intro x j
    rw [carryProjector_read DL C tag x (controlEmbedding q q j)]
    change _ = (J * W.cut.chartᴴ) x (controlEmbedding q q j)
    rw [chartW, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, physicalPinChart_mul_pin]
  have occRead : ∀ x j p, (occupiedFieldDecoder W.cut.projector (placedReaderGram F M) embed J Kc *
      (J ⊗ₖ Vr)ᴴ) x (j, p) = (sW * sY) * ((J * Jᴴ) x j * (Kc * Vrᴴ) x p) := by
    intro x j p
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Dd x a b, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, star_mul']
    ring
  have placedRead : ∀ x j p, columnReaderPlaced DL C tag rows x
      (Fin.append (controlEmbedding q q j) (outputEmbedding q q p)) =
        (((W.cut.projectorScale)⁻¹ : Kdˣ) : Kd) *
          W.cut.projector.table (controlEmbedding q q x) (controlEmbedding q q j) * rows x p := by
    intro x j p
    unfold columnReaderPlaced
    simp only [Fin.append_left, Fin.append_right]
    congr 1
    rw [Finset.sum_eq_single p (fun p' _ hp' => by
      rw [ite_eq_right_iff]
      intro h
      exact absurd ((outputEmbedding q q).injective (by exact h)).symm hp') (by simp)]
    simp
  let B₀ := ((W.cut.projector.parallel (F.conjugate M)).adjoint M).series
    (placedFieldDecoder W.cut.projector (placedReaderGram F M))
  let κ : ℂ := star (sW * t) * (sW * sY) * ((Real.sqrt (chart.width : ℝ) : ℂ)⁻¹ * (Real.sqrt (mass : ℝ) : ℂ)⁻¹)
  have image : ∀ x j p, embed (B₀.table (controlEmbedding q q x)
      (Fin.append (controlEmbedding q q j) (outputEmbedding q q p))) =
        κ * embed (columnReaderPlaced DL C tag rows x
          (Fin.append (controlEmbedding q q j) (outputEmbedding q q p))) := by
    intro x j p
    have e := congrFun (congrFun sewn x) (j, p)
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at e
    refine e.trans ?_
    rw [occRead, placedRead, map_mul, ← hJJ,
      show (Kc * Vrᴴ) x p = _ from fieldClassInclusion_mul_rangeInclusion chart embed x p]
    simp only [κ]
    ring
  have all : ∀ x y, embed (B₀.table (controlEmbedding q q x) y) =
      κ * embed (columnReaderPlaced DL C tag rows x y) := by
    intro x y
    by_cases typed : ∀ i, shoreSide (y i) = Fin.append (fun _ : Fin 1 => true) leftOutputs i
    · obtain ⟨j, hj⟩ := controlEmbedding_complete (l := q) (r := q) (fun i => y (Fin.castAdd 2 i)) (fun i => by
        have h := typed (Fin.castAdd 2 i)
        rwa [Fin.append_left] at h)
      obtain ⟨p, hp⟩ := outputEmbedding_complete (l := q) (r := q) (fun i => y (Fin.natAdd 1 i)) (fun i => by
        have h := typed (Fin.natAdd 1 i)
        rwa [Fin.append_right] at h)
      have hy : y = Fin.append (controlEmbedding q q j) (outputEmbedding q q p) := by
        rw [hj, hp]
        exact Fin.append_castAdd_natAdd.symm
      rw [hy]
      exact image x j p
    · rw [table_eq_zero_of_wrong_input B₀ _ _ typed, map_zero]
      have hz : columnReaderPlaced DL C tag rows x y = 0 := by
        unfold columnReaderPlaced
        by_cases t1 : ∀ i, shoreSide (y (Fin.castAdd 2 i)) = (fun _ : Fin 1 => true) i
        · have t2 : ¬ ∀ i, shoreSide (y (Fin.natAdd 1 i)) = leftOutputs i := fun t2 => typed (fun i => by
            refine Fin.addCases (fun i => ?_) (fun i => ?_) i
            · rw [Fin.append_left]
              exact t1 i
            · rw [Fin.append_right]
              exact t2 i)
          rw [Finset.sum_eq_zero, mul_zero]
          intro p _
          rw [ite_eq_right_iff]
          intro h
          exact absurd (fun i => by
            rw [show y (Fin.natAdd 1 i) = outputEmbedding q q p i from congrFun h i]
            fin_cases i <;> rfl) t2
        · rw [table_eq_zero_of_wrong_input _ _ _ t1, mul_zero, zero_mul]
      rw [hz, map_zero, mul_zero]
  have κne : κ ≠ 0 := by
    have hw : (Real.sqrt (chart.width : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr chart.width_pos)).ne'
    have hm : (Real.sqrt (mass : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr positive)).ne'
    have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
    have hsW : sW ≠ 0 := (map_ne_zero embed).mpr W.cut.projectorScale.ne_zero
    have hwN : (chart.width : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr chart.width_pos.ne'
    have hmN : (mass : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
    simp only [κ, t, sY, map_mul, map_natCast, star_mul', ne_eq, mul_eq_zero, star_eq_zero, inv_eq_zero, not_or]
    exact ⟨⟨⟨hsW, hq, hm, hw⟩, hsW, ⟨hq, hq⟩, hmN, hwN⟩, hw, hm⟩
  let B : MarkedRectangularOperator D.residuePalette (Fin.append (fun _ : Fin 1 => true) leftOutputs) rightControl
      (Fin.append (fun _ : Fin 1 => -((2 * tag.power.val : ℕ) : D.residuePalette.PortCurrent)) 0) 0 :=
    B₀.withShoreResidues (fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.append_left, Fin.append_right])
      (fun i => by simp)
  by_cases zero : ∀ x y, columnReaderPlaced DL C tag rows x y = 0
  · refine ⟨B, 1, one_ne_zero, fun x y => ?_⟩
    apply (embed).injective
    rw [table_withShoreResidues, all, zero x y, one_mul, map_zero, mul_zero]
  · push Not at zero
    obtain ⟨x₀, y₀, h₀⟩ := zero
    let c := B₀.table (controlEmbedding q q x₀) y₀ / columnReaderPlaced DL C tag rows x₀ y₀
    have hc : embed c = κ := by
      simp only [c, map_div₀, all]
      field_simp [(map_ne_zero embed).mpr h₀]
    refine ⟨B, c, fun h => κne (by rw [← hc, h, map_zero]), fun x y => ?_⟩
    apply (embed).injective
    rw [table_withShoreResidues, all, map_mul, hc]

end Gadget

end SymPlGH.Record.Direct
