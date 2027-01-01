module

public import SymPlGH.Even.Direct.BankCodeFamily
public import SymPlGH.Even.Direct.CarrierCodePassage
public import SymPlGH.Even.Direct.EntranceLetters
public import SymPlGH.Even.Direct.CodeAtomAlgebraic

/-!
# The code family of an even datum and its passages through every letter

Lemma 14.24: the family `F` of codes is `Q_R`, `Q_L`, `D_R`, on the
charts of the record frame. Every letter of the table (Lemma 14.21: the carriers `W` and the currents
of both banks) is passed by every code with a placed crossing (`CodeLetterRead`, Lemma 14.24).

* `EntranceCode`: the three codes; `entranceCodeLength`, `entranceCodeWord`, `EntranceCodeType`,
  `entranceCodeChart`: their physical words and charts.
* `CarrierMaximalCodeReads`: the passages of the maximal codes through the carriers Corollary 13.8.
* `exists_entranceCodeReads`: given `CarrierMaximalCodeReads`, every code passes every letter, on the
  chart of the packet of the letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open scoped Matrix

/-- **The three codes of the family** (for Lemma 14.24): the maximal codes of the right and the left
strand, and the class code. -/
inductive EntranceCode
  | right
  | left
  | classCode
  deriving DecidableEq, Fintype

/-- The number of the code in the table: `Q_R`, `Q_L`, `D_R` are the codes `0`, `1`, `2`, the sorts
of the record frame. -/
def EntranceCode.index : EntranceCode → ℕ
  | .right => 0
  | .left => 1
  | .classCode => 2

section Datum

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- The length of the physical word of a code. -/
def entranceCodeLength : EntranceCode → ℕ
  | .right => 2
  | .left => 2
  | .classCode => 1

/-- The physical word of a code: two sites of its strand for a maximal code, one right site for the
class code. -/
def entranceCodeWord : (c : EntranceCode) → Fin (entranceCodeLength c) → Bool
  | .right => neutralChannelWord true
  | .left => neutralChannelWord false
  | .classCode => fun _ => true

/-- The colours of a code: the atoms of a maximal code, the fine classes of the class code. -/
def EntranceCodeType : EntranceCode → Type
  | .right => Fin T.split.blockCount
  | .left => Fin L.split.blockCount
  | .classCode => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

instance (c : EntranceCode) : Fintype (EntranceCodeType D (L := L) (T := T) DR c) := by
  cases c <;> unfold EntranceCodeType <;> infer_instance

instance (c : EntranceCode) : DecidableEq (EntranceCodeType D (L := L) (T := T) DR c) := by
  cases c <;> unfold EntranceCodeType <;> infer_instance

/-- **The chart of a code** (the charts of the record frame, `exists_originalGroupedRegularBank`):
the normalized atoms of `Q_R` at the root of `Bank_R`, those of `Q_L` at the root of `Bank_L`, and the
neutral fine class chart. -/
def entranceCodeChart : (c : EntranceCode) →
    Matrix (Fin (entranceCodeLength c) → Fin q ⊕ Fin q) (EntranceCodeType D (L := L) (T := T) DR c) ℂ
  | .right => T.physicalCodeAtomProbeChart DR.root
  | .left => L.physicalCodeAtomProbeChart DL.root
  | .classCode => D.classCodeChart DR C

/-- **The passages of the maximal codes through the carriers** (Section 13): for every
carrier `W`, the code passages of `Q_R` and of `Q_L` through its packet. -/
def CarrierMaximalCodeReads : Prop :=
  ∀ tag : RightCarryLabel period phasePeriod,
    Nonempty (CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding
      (C.original DL.control tag).word (C.original DL.control tag).currents
      (C.original DL.control tag).packet.cut.chart (neutralChannelWord true) 0 (T.physicalCodeAtomProbeChart DR.root)) ∧
    Nonempty (CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding
      (C.original DL.control tag).word (C.original DL.control tag).currents
      (C.original DL.control tag).packet.cut.chart (neutralChannelWord false) 0 (L.physicalCodeAtomProbeChart DL.root))

/-- A code passage read on equal charts of the letter. -/
def CodeLetterRead.castChart {l r n b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
    {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {chart chart' : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}
    {codeWord : Fin b → Bool} {codeCurrent : Fin b → R.PortCurrent} {J : Matrix (Fin b → Fin l ⊕ Fin r) Z ℂ}
    (W : CodeLetterRead R embed u p chart codeWord codeCurrent J) (h : chart = chart') :
    CodeLetterRead R embed u p chart' codeWord codeCurrent J :=
  h ▸ W

set_option maxHeartbeats 700000 in
/-- **Every code passes every letter** (Lemma 14.24): the passages of the maximal codes through the
carriers given, every code of the family passes every letter of the datum with a placed crossing on
the chart of the packet of the letter. -/
theorem exists_entranceCodeReads
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (carriers : CarrierMaximalCodeReads D DL DR C) (k : EntranceLetterKey D period phasePeriod DL DR)
    (c : EntranceCode) :
    Nonempty (CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding
      (entranceSegment D DL DR C k).word (entranceSegment D DL DR C k).currents
      (entranceSegment D DL DR C k).packet.cut.chart (entranceCodeWord c) 0 (entranceCodeChart D DL DR C c)) := by
  have : Nonempty (Fin q) := ⟨⟨0, C.positive⟩⟩
  rcases k with tag | x | y
  · cases c
    · exact (carriers tag).1
    · exact (carriers tag).2
    · obtain ⟨W⟩ := C.exists_classCodeRead DL.control tag
      have code : (C.originalNeutralCarryReader DL.control tag).chart = D.classCodeChart DR C :=
        D.originalNeutralCarryReader_chart_classCode DR C DL.control tag
      have W' : CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding
          (fun _ : Fin 1 => true) (fun _ : Fin 1 => -((2*tag.power.val : ℕ) : D.residuePalette.PortCurrent))
          (C.packetAt DL.control tag).val.cut.chart (fun _ : Fin 1 => true) 0 (D.classCodeChart DR C) := code ▸ W
      exact ⟨W'⟩
  · obtain ⟨rr, ll, cc⟩ := D.exists_bankCodeReads_left DL DR C fixed
      (C.source DL.control (nativeSourceOne C.large)) x
    have chart : (entranceSegment D DL DR C (.inr (.inl x))).packet.cut.chart =
        L.physicalCarriedAtomChart x.selected.representative DL.root := DL.labelPacketCut_chart x
    cases c
    · obtain ⟨W⟩ := ll
      exact ⟨W.castChart chart.symm⟩
    · obtain ⟨W⟩ := rr
      exact ⟨W.castChart chart.symm⟩
    · obtain ⟨W⟩ := cc
      exact ⟨W.castChart chart.symm⟩
  · obtain ⟨ll, rr, cc⟩ := D.exists_bankCodeReads_right DL DR C fixed
      ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control) y
    have chart : (entranceSegment D DL DR C (.inr (.inr y))).packet.cut.chart =
        T.physicalCarriedAtomChart y.selected.representative DR.root := DR.labelPacketCut_chart y
    cases c
    · obtain ⟨W⟩ := rr
      exact ⟨W.castChart chart.symm⟩
    · obtain ⟨W⟩ := ll
      exact ⟨W.castChart chart.symm⟩
    · obtain ⟨W⟩ := cc
      exact ⟨W.castChart chart.symm⟩


omit [Nonempty (Fin q)] in
/-- The entrance code chart is an isometry. -/
theorem entranceCodeChart_isometry (c : EntranceCode) :
    (entranceCodeChart D DL DR C c)ᴴ * entranceCodeChart D DL DR C c = 1 := by
  cases c
  · exact T.physicalCodeAtomProbeChart_isometry DR.root
  · exact L.physicalCodeAtomProbeChart_isometry DL.root
  · let Tf := FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine C.fine
    show (physicalPinChart (singleHostNumbering (rightCarryColour q q)) * Tf.neutralChart)ᴴ *
      (physicalPinChart (singleHostNumbering (rightCarryColour q q)) * Tf.neutralChart) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (physicalPinChart _)ᴴ,
      physicalPinChart_isometry, Matrix.one_mul]
    exact Tf.neutralChart_isometry

omit [Nonempty (Fin q)] in
/-- The entrance code chart is self dual. -/
theorem entranceCodeChart_selfDual (c : EntranceCode) :
    reverseDualProbeChart (entranceCodeChart D DL DR C c) = entranceCodeChart D DL DR C c := by
  cases c
  · exact T.physicalCodeAtomProbeChart_selfDual DR.root
  · exact L.physicalCodeAtomProbeChart_selfDual DL.root
  · let Tf := FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine C.fine
    apply reverseDualProbeChart_oneSite
    intro x y
    show star ((physicalPinChart (singleHostNumbering (rightCarryColour q q)) * Tf.neutralChart) x y) =
      (physicalPinChart (singleHostNumbering (rightCarryColour q q)) * Tf.neutralChart) x y
    rw [Matrix.mul_apply, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases atPin : x = singleHostNumbering (rightCarryColour q q) i <;> by_cases inside : Tf.fine i = y <;>
      simp [physicalPinChart, NativeCarryChart.neutralChart, phasedClassChart, atPin, inside, star_inv₀]

private theorem sqrt_nat_algebraic (w : ℕ) : IsAlgebraic ℚ (((Real.sqrt (w : ℝ)) : ℝ) : ℂ) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ((w : ℕ) : ℚ), ?_, ?_⟩
  · intro h
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_X_pow_sub_C] at this
    simp at this
  · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp

omit [Nonempty (Fin q)] in
/-- The entries of the entrance code chart are algebraic. -/
theorem entranceCodeChart_algebraic (c : EntranceCode) (y : Fin (entranceCodeLength c) → Fin q ⊕ Fin q)
    (z : EntranceCodeType D (L := L) (T := T) DR c) : IsAlgebraic ℚ (entranceCodeChart D DL DR C c y z) := by
  cases c
  · exact T.physicalCodeAtomProbeChart_algebraic DR.root y z
  · exact L.physicalCodeAtomProbeChart_algebraic DL.root y z
  · let Tf := FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine C.fine
    show IsAlgebraic ℚ ((physicalPinChart (singleHostNumbering (rightCarryColour q q)) * Tf.neutralChart) y z)
    rw [Matrix.mul_apply]
    refine mem_algebraicClosure_iff.mp (sum_mem fun i _ => mul_mem ?_ ?_)
    · unfold physicalPinChart
      rw [Matrix.of_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · show phasedClassChart Tf.fine Tf.fineWidth (fun _ => (1 : ℂ)) i z ∈ algebraicClosure ℚ ℂ
      unfold phasedClassChart
      rw [Matrix.of_apply]
      split_ifs
      · exact mul_mem (inv_mem (mem_algebraicClosure_iff.mpr (sqrt_nat_algebraic _))) (one_mem _)
      · exact zero_mem _

end Datum

end SymPlGH.Record.Direct
