module

public import SymPlGH.Even.Direct.Route.RouteActuals
public import SymPlGH.Problem.Native.NativeCodeHostCup
public import SymPlGH.Problem.Native.NativeOriginalBankRoots
public import SymPlGH.Problem.NativeRight.NativeRightCarryChart
public import SymPlGH.Problem.Placed.PlacedUnaryField
public import SymPlGH.Problem.Marked.MarkedDiscControlledSeries
public import SymPlGH.Evaluation.Odd.Typed.ThetaWire

/-!
# The units of the codes of the route datum

Lemma 14.24 (the code family with its COPY, units and crossings), Theorem 13.6 and Lemma 13.19.

The unit of a maximal code `Q_s` is the sum of its atoms, read in the chart of the code: the atoms sum to the identity
of the strand, so the unit column of the chart is the identity read in the pins of the strand, divided by the atom
length of the root (`physicalCodeAtomProbeChart_unit`). The cup of the identity wire of the strand reads exactly this
identity (`MarkedRectangularOperator.nativeMatrixHostCup_read`), so the unit of the code is a member of the residue
palette at the field scale of the wire times the atom length of the root (`pointedCodeUnit_mem`), which lies in the
field of the datum (`FramedProductData.exists_originalBankRootCoefficients`).

The unit of the class code `D_R` is the normalized sum of its fine classes: since each right colour belongs to a
single fine class, the unit column of its chart is the indicator of the right colours over the square root of
the fine width. On a right site the bare root, the isolated root with the empty word of fields
(`PlacedUnaryField.ofWord`), reads `1` at each right colour; read from the empty word
(`PlacedUnaryField.nullary`) it puts the unit of `D_R` at the square root of the fine width
(`classCodeUnit_mem`), an element of the field of the datum.

* `pointedCodeUnit_mem`, `localPointedCodeUnit_mem`, `classCodeUnit_mem`, `localCodeUnit_mem`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.PlacedUnaryField

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

/-- The one-site word read from the empty word is the one-site word. -/
theorem nullaryWord_one {X : Type} (s : X) :
    (fun _ : Fin 1 => s) ∘ Fin.cast (Nat.zero_add 1) =
      operatorContour (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => s) := by
  funext i
  fin_cases i
  rfl

/-- **A unary of grade zero read from the empty word**: the placed unary as a nullary operator of its site, with no
current. -/
def nullary {g : ZMod (R.shoreOrder side)} {table : Colour l r side → P.field.K} (U : PlacedUnaryField R side g table)
    (hg : g = 0) : MarkedRectangularOperator R (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => side) 0 0 where
  gadget := U.gadget.retypeMarkedBoundary (Nat.zero_add 1) (nullaryWord_one side)
  entry i := i.elim0
  exit i := by
    have hc : U.gadget.unaryCurrent = 0 := neg_eq_zero.mp (U.compensated.trans hg)
    rw [ResidueBoundaryGadget.retypeMarkedBoundary_current, Function.comp_apply, Pi.zero_apply, sub_zero]
    have e : Fin.cast (Nat.zero_add 1) (Fin.natAdd 0 i) = 0 := Subsingleton.elim _ _
    rw [e]
    cases side
    · rw [ResidueBoundaryGadget.unaryCurrent_left] at hc
      exact hc
    · rw [ResidueBoundaryGadget.unaryCurrent_right] at hc
      exact hc

/-- The table of the nullary unit is the tensor of the gadget. -/
theorem table_nullary {g : ZMod (R.shoreOrder side)} {table : Colour l r side → P.field.K}
    (U : PlacedUnaryField R side g table) (hg : g = 0) (x : Fin l ⊕ Fin r) (x₀ : Fin 0 → Fin l ⊕ Fin r) :
    (U.nullary hg).table (fun _ => x) x₀ = U.gadget.tensor (fun _ => x) := by
  have e : x₀ = fun i : Fin 0 => i.elim0 := Subsingleton.elim _ _
  subst e
  change (U.gadget.retypeMarkedBoundary (Nat.zero_add 1) (nullaryWord_one side)).tensor
    (operatorContour (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => x)) = _
  rw [← nullaryWord_one x, ResidueBoundaryGadget.retypeMarkedBoundary_tensor]

end SymPlGH.TwoSorted.PlacedUnaryField

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open SymPlGH.ChannelProjection (entries)
open scoped Matrix

/-! ## The unit of a maximal code -/

section Pointed

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {side : Bool} {colour : I ↪ (Fin q ⊕ Fin q)} {C : NativeUniformCodeModel R side colour P.field.complexEmbedding}

/-- **The unit column of the chart of a maximal code** (Section 13): the atoms sum to the identity, so the unit
column is the identity read in the pins of the strand, divided by the atom length. -/
theorem physicalCodeAtomProbeChart_unit (anchor : Fin C.split.blockCount) (y : Fin 2 → Fin q ⊕ Fin q) (u : Unit) :
    (C.physicalCodeAtomProbeChart anchor * unitColumn (Fin C.split.blockCount)) y u =
      (C.codeAtomLength anchor)⁻¹ *
        (physicalPinChart (physicalChannelNumbering colour) *ᵥ entries (1 : Matrix I I ℂ)) y := by
  unfold NativeUniformCodeModel.physicalCodeAtomProbeChart
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsum : (C.codeAtomProbeChart anchor * unitColumn (Fin C.split.blockCount)) p u =
      (C.codeAtomLength anchor)⁻¹ * entries (1 : Matrix I I ℂ) p := by
    rw [Matrix.mul_apply]
    simp only [unitColumn, Matrix.of_apply, mul_one]
    change ∑ a, (C.codeAtomLength anchor)⁻¹ * C.split.codeAtom a p.1 p.2 = _
    rw [← Finset.mul_sum, ← Matrix.sum_apply, C.split.codeAtom_sum]
    rfl
  rw [hsum]
  ring

/-- **The unit of a maximal code is a member** (for Lemma 14.32): the cup of the identity wire of its strand reads
the identity, the sum of the atoms, at the field scale of the wire times the atom length of the root. -/
theorem pointedCodeUnit_mem (Bk : NativeBankShoreData C) (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (rootK : P.field.K) (rootRead : P.field.complexEmbedding rootK = C.codeAtomLength Bk.root) :
    unitColumn (Fin C.split.blockCount) ∈ R.currentCodeMapBank (fun i : Fin 0 => i.elim0) (neutralChannelWord side) 0 0
      (emptyChart q) (C.physicalCodeAtomProbeChart Bk.root) := by
  have hword : (fun _ : Fin 2 => side) = neutralChannelWord side := by
    funext i
    fin_cases i <;> rfl
  have live : rootK ≠ 0 := fun h => C.atomChartLength_live Bk.root (by rw [← rootRead, h, map_zero])
  have hℓ := C.atomChartLength_live Bk.root
  refine ⟨Bk.control.wire.nativeMatrixHostCup.castWordsAndCurrents (funext fun i => i.elim0) hword rfl rfl,
    (Bk.control.wireScale : P.field.K) * rootK, mul_ne_zero Bk.control.wireScale.ne_zero live, ?_⟩
  ext y x
  rw [Matrix.map_apply, table_castWordsAndCurrents,
    Bk.control.wire.nativeMatrixHostCup_read colour complete P.field.complexEmbedding _ Bk.control.readWire y x,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_unique, physicalCodeAtomProbeChart_unit, map_mul,
    rootRead]
  simp only [emptyChart, Matrix.conjTranspose_apply, star_one, mul_one]
  field_simp

end Pointed

/-- A left colour of a two-sided palette is a left shore colour. -/
theorem inlColour_complete (q : ℕ) (x : Fin q ⊕ Fin q) (typed : shoreSide x = false) :
    x ∈ Set.range (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) := by
  rcases x with i | i
  · exact ⟨i, rfl⟩
  · cases typed

/-! ## The units of the local codes -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root =
    balancedCopyScale n)

include fixed in
/-- **The units of the maximal codes of the local family are members** (for Lemma 14.32): `Q_L` and `Q_R`, at the atom
lengths of their roots, which lie in the field of the datum. -/
theorem localPointedCodeUnit_mem (b : Bool) :
    unitColumn ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).X (.inr b)) ∈
      D.residuePalette.currentCodeMapBank (fun i : Fin 0 => i.elim0)
        ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).word (.inr b)) 0 0
        (emptyChart q)
        ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).chart (.inr b)) := by
  obtain ⟨lRoot, rRoot, -, lRead, rRead, -⟩ := D.exists_originalBankRootCoefficients DL DR C fixed
  cases b
  · exact pointedCodeUnit_mem DL (inlColour_complete q) lRoot lRead
  · exact pointedCodeUnit_mem DR (rightCarryColour_complete q q) rRoot rRead

include DL fixed in
/-- **The unit of the class code is a member** (for Lemma 14.32): the bare root on a right site reads `1` at every
right colour, and the unit column of the chart of `D_R` is the indicator of the right colours divided by the square
root of the fine width, which lies in the field of the datum. -/
theorem classCodeUnit_mem :
    unitColumn (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) ∈
      D.residuePalette.currentCodeMapBank (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => true) 0 0 (emptyChart q)
        (D.classCodeChart DR C) := by
  obtain ⟨-, -, dRoot, -, -, dRead⟩ := D.exists_originalBankRootCoefficients DL DR C fixed
  have hw : balancedCopyScale (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive
      C.hadamard C.fine C.fine).fineWidth ≠ 0 :=
    balancedCopyScale_ne_zero _ (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive
      C.hadamard C.fine C.fine).finePositive
  have live : dRoot ≠ 0 := fun h => hw (by rw [← dRead, h, map_zero])
  have hrow : ∀ i : Fin q, ∑ f, (NativeCarryChart.neutralChart (FramedProductData.rightCarryChartForControl (half := 1)
      D DR.control C.positive C.hadamard C.fine C.fine)) i f =
        (balancedCopyScale (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard
          C.fine C.fine).fineWidth)⁻¹ := by
    intro i
    simp [NativeCarryChart.neutralChart, phasedClassChart]
  have hcol : ∀ y : Fin 1 → Fin q ⊕ Fin q,
      (D.classCodeChart DR C * unitColumn (FieldReaderClass (rightPowerConjugateRows (P := D.presentation)
        DR.control.conjugate 2))) y () =
        (balancedCopyScale (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive
          C.hadamard C.fine C.fine).fineWidth)⁻¹ *
          ∑ i, physicalPinChart (singleHostNumbering (rightCarryColour q q)) y i := by
    intro y
    simp only [Matrix.mul_apply, unitColumn, Matrix.of_apply, mul_one]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hrow, mul_comm]
  let U := PlacedUnaryField.ofWord D.residuePalette true []
  have hg : (EffectiveProduct.markGrade D.residuePalette true [] : ZMod (D.residuePalette.shoreOrder true)) = 0 := by
    simp [EffectiveProduct.markGrade]
  refine ⟨U.nullary hg, dRoot, live, ?_⟩
  ext y x
  have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
  rw [hy, Matrix.map_apply, PlacedUnaryField.table_nullary, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_unique, hcol, dRead]
  simp only [emptyChart, Matrix.conjTranspose_apply, star_one, mul_one]
  rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
  rcases hc : y 0 with j | j
  · have h0 : (U.nullary hg).table (fun _ => Sum.inl j) (fun i : Fin 0 => i.elim0) = 0 :=
      SymPlGH.Evaluation.Odd.Typed.table_eq_zero_of_untyped D.residuePalette (U.nullary hg) _ _ (fun h => by
        have := h.2 0
        simp [shoreSide] at this)
    rw [PlacedUnaryField.table_nullary] at h0
    rw [h0, map_zero]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [physicalPinChart, singleHostNumbering, rightCarryColour, funext_iff]
  · have h1 := U.read ⟨Sum.inr j, rfl⟩
    change U.gadget.tensor (fun _ => Sum.inr j) = _ at h1
    have hs : U.scale = 1 := rfl
    rw [h1, hs, one_mul]
    simp [shoreWordValue, physicalPinChart, singleHostNumbering, rightCarryColour, funext_iff]

include DL fixed in
/-- **The units of the codes of the local family are members** (for Lemma 14.32): the copies of
`D_R`, `Q_L` and `Q_R`. -/
theorem localCodeUnit_mem (s : LocalCode (ClassVariant D DL DR C)) :
    unitColumn ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).X s) ∈
      D.residuePalette.currentCodeMapBank (fun i : Fin 0 => i.elim0)
        ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).word s) 0 0
        (emptyChart q) ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).chart s) := by
  rcases s with v | b
  · exact classCodeUnit_mem D DL DR C fixed
  · exact localPointedCodeUnit_mem D DL DR C ex opposite fixes probes fixed b

end Route

end SymPlGH.Record.Direct
