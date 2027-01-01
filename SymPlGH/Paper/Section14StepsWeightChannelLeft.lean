module

public import SymPlGH.Paper.Section14StepsWeightChannel
public import SymPlGH.Problem.Marked.MarkedShoreSwap

@[expose] public section

attribute [local simp] Function.swap

/-!
# The channel of a weight of the left side (Section 14.6, Lemma 14.18, `The matrices of the weight', mirror)

The family `V_x / √n_f` of a weight `f` of the left side, formed with `Cᵀ`, is the value of a four-cycle with `f`
at one vertex and the terminal `x` opposite; its two right terminals are neutral, its left terminal carries the
current `b - a`. The four-cycle is the charged passage of the exchanged palette with its two shores exchanged back.

* `twoExpPassL_bank` : the passage formed with two exponents `a, b` of `Cᵀ` is realisable, its left legs at the
  current `b - a`; `twoExpPassL_markIn_bank`, `twoExpPassL_markOut_bank` : with marks of left fields at a left leg,
  which becomes neutral.
* `chargedLeft` : the left colour wire at the current `b - a`; `capLeft_bank` : its cap.
* `sopWL_bank`, `sopWL_eq` : the Stinespring isometry of the weight closed against its turned conjugate by the cap,
  `n²` times the matrix of `X ↦ ∑_x V_x X V_x^*`.
* `isMatrixChannel_weightFamilyL` (**Lemma 14.18**, the channel of a weight of the left side): the family
  `V_x / √n_f` is a channel on the right colour wire, read on its matrices.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsWeightChannelLeft

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWeightChannel
open scoped Kronecker ComplexConjugate

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "pinL" => singleHostNumbering (⟨Sum.inl, Sum.inl_injective⟩ : Fin q ↪ Fin q ⊕ Fin q)
local notation "pinR" => singleHostNumbering (FieldReaderCycle.rightCarryColour q q)
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "C" => blockMatrix D
local notation "nn" => (Fintype.card (Fin q) : ℂ)

theorem not_leftRight : (Bool.not ∘ Fin.append (one[false]) (one[true])) = Fin.append (one[true]) (one[false]) := by
  funext k; fin_cases k <;> rfl

theorem not_rightLeft : (Bool.not ∘ Fin.append (one[true]) (one[false])) = Fin.append (one[false]) (one[true]) := by
  funext k; fin_cases k <;> rfl

theorem swap_pins {α β : Type} (s : α) (t : β) :
    Fin.append (one[(Sum.inl s : α ⊕ β)]) (one[(Sum.inr t : α ⊕ β)]) =
      Sum.swap ∘ Fin.append (one[(Sum.inr s : β ⊕ α)]) (one[(Sum.inl t : β ⊕ α)]) := by
  funext k; fin_cases k <;> rfl

theorem swap_pins' {α β : Type} (s : β) (t : α) :
    Fin.append (one[(Sum.inr s : α ⊕ β)]) (one[(Sum.inl t : α ⊕ β)]) =
      Sum.swap ∘ Fin.append (one[(Sum.inl s : β ⊕ α)]) (one[(Sum.inr t : β ⊕ α)]) := by
  funext k; fin_cases k <;> rfl

theorem bank_congr {a b : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {u u' : Fin a → Bool} {w w' : Fin b → Bool}
    {p p' : Fin a → D.residuePalette.PortCurrent} {r r' : Fin b → D.residuePalette.PortCurrent}
    {A : Matrix (Fin a → Fin q ⊕ Fin q) X ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) Y ℂ} {M : Matrix Y X ℂ}
    (hu : u = u') (hw : w = w') (hp : p = p') (hr : r = r')
    (h : M ∈ D.residuePalette.currentCodeMapBank u w p r A B) :
    M ∈ D.residuePalette.currentCodeMapBank u' w' p' r' A B := by
  subst hu hw hp hr; exact h

variable {period : ℕ} (periodPositive : 0 < period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
  (had : (blockMatrix D).IsHadamard)

/-- The current of the left leg of the two-exponent passage of `Cᵀ`. -/
def passCurL (a b : ℤ) : D.residuePalette.PortCurrent := (((b - a : ℤ) : ZMod D.residuePalette.leftOrder), 0)

/-- The two-exponent passage of `Cᵀ` in the colour coordinates, the right colour `x` and the left colour `y` at
the input, the left colour `v` and the right colour `z` at the output. -/
def twoExpPassL (a b : ℤ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun o i => StepsRuns.pw Cᵀ a i.1 i.2 * star (StepsRuns.pw Cᵀ b o.2 i.2) * StepsRuns.pw Cᵀ b o.2 o.1 *
    star (StepsRuns.pw Cᵀ a i.1 o.1)

/-- The current of the exchanged palette whose exchange is `passCurL`. -/
def passCurT (a b : ℤ) : D.residuePalette.transpose.PortCurrent :=
  (0, ((b - a : ℤ) : ZMod D.residuePalette.leftOrder))

theorem gradeT (leftDivides : D.residuePalette.leftOrder ∣ period) (a b : ℤ) :
    (passCurT D a b).2 = ((StepsSquareRange.finMod periodPositive b).val : ZMod D.residuePalette.transpose.rightOrder) -
      ((StepsSquareRange.finMod periodPositive a).val : ZMod D.residuePalette.transpose.rightOrder) := by
  change ((b - a : ℤ) : ZMod D.residuePalette.leftOrder) =
    ((StepsSquareRange.finMod periodPositive b).val : ZMod D.residuePalette.leftOrder) -
      ((StepsSquareRange.finMod periodPositive a).val : ZMod D.residuePalette.leftOrder)
  rw [StepsSquareRange.finMod_cast leftDivides periodPositive, StepsSquareRange.finMod_cast leftDivides periodPositive]
  push_cast; ring

/-- The charged passage of the exchanged palette. -/
def passT (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (a b : ℤ) :=
  AllBoundaryFourCycle.chargedPassage D.residuePalette.transpose (StepsSquareRange.finMod periodPositive a)
    (StepsSquareRange.finMod periodPositive b) rightDivides leftDivides (gradeT D periodPositive leftDivides a b)

theorem swap_in (a b : ℤ) :
    (Prod.swap ∘ Fin.append (one[(0 : D.residuePalette.transpose.PortCurrent)]) (one[passCurT D a b]) :
      Fin 2 → D.residuePalette.PortCurrent) = Fin.append (one[0]) (one[passCurL D a b]) := by
  funext k; fin_cases k <;> rfl

theorem swap_out (a b : ℤ) :
    (Prod.swap ∘ Fin.append (one[passCurT D a b]) (one[(0 : D.residuePalette.transpose.PortCurrent)]) :
      Fin 2 → D.residuePalette.PortCurrent) = Fin.append (one[passCurL D a b]) (one[0]) := by
  funext k; fin_cases k <;> rfl

include torsion in
theorem table_passT (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (a b : ℤ) (x z : Fin q) (y v : Fin q) :
    emb ((passT D periodPositive leftDivides rightDivides a b).table
      (Fin.append (one[Sum.inr v]) (one[Sum.inl z])) (Fin.append (one[Sum.inl x]) (one[Sum.inr y]))) =
      StepsRuns.pw C a y x * emb (D.presentation.block y z ^ (period - (StepsSquareRange.finMod periodPositive b).val)) *
        StepsRuns.pw C b v z * emb (D.presentation.block v x ^ (period - (StepsSquareRange.finMod periodPositive a).val)) := by
  have e := AllBoundaryFourCycle.chargedPassage_table D.residuePalette.transpose
    (StepsSquareRange.finMod periodPositive a) (StepsSquareRange.finMod periodPositive b) rightDivides leftDivides
    (gradeT D periodPositive leftDivides a b) x z y v
  rw [show (passT D periodPositive leftDivides rightDivides a b).table
      (Fin.append (one[Sum.inr v]) (one[Sum.inl z])) (Fin.append (one[Sum.inl x]) (one[Sum.inr y])) = _ from e]
  have h1 : emb (D.presentation.transpose.block x y ^ (period + (StepsSquareRange.finMod periodPositive a).val)) =
      StepsRuns.pw C a y x := emb_pow_add D periodPositive torsion a y x
  have h2 : emb (D.presentation.transpose.block z v ^ (period + (StepsSquareRange.finMod periodPositive b).val)) =
      StepsRuns.pw C b v z := emb_pow_add D periodPositive torsion b v z
  erw [map_mul, map_mul, map_mul, h1, h2]
  rfl

include periodPositive torsion had in
/-- **The two-exponent passage of `Cᵀ` is realisable** at the currents `0` on the right legs and `b - a` on the
left legs. -/
theorem twoExpPassL_bank (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (a b : ℤ) :
    twoExpPassL D a b ∈ D.residuePalette.currentCodeMapBank (Fin.append (one[true]) (one[false]))
      (Fin.append (one[false]) (one[true]))
      (Fin.append (one[0]) (one[passCurL D a b])) (Fin.append (one[passCurL D a b]) (one[0]))
      (orderedProductChart (physicalPinChart pinR) (physicalPinChart pinL))
      (orderedProductChart (physicalPinChart pinL) (physicalPinChart pinR)) := by
  let G := (passT D periodPositive leftDivides rightDivides a b).swapShores
  have h := bank_of_pinTable G (pinProd pinR pinL) (pinProd pinL pinR)
    (fun x hx => complete_prod pinR pinL complete_pinR complete_pinL x fun k => (hx k).trans (congrFun not_leftRight k))
    (fun x hx => complete_prod pinL pinR complete_pinL complete_pinR x fun k => (hx k).trans (congrFun not_rightLeft k))
  replace h := bank_congr D not_leftRight not_rightLeft (swap_in D a b) (swap_out D a b) h
  rw [orderedProductChart_pin, orderedProductChart_pin]
  convert h using 1
  ext ⟨v, z⟩ ⟨x, y⟩
  simp only [twoExpPassL, Matrix.of_apply]
  change _ = emb (G.table (Fin.append (one[Sum.inl v]) (one[Sum.inr z])) (Fin.append (one[Sum.inr x]) (one[Sum.inl y])))
  rw [swap_pins v z, swap_pins' x y]
  erw [table_swapShores]
  rw [table_passT D periodPositive torsion leftDivides rightDivides a b x z y v,
    emb_pow_sub D periodPositive torsion had b y z, emb_pow_sub D periodPositive torsion had a v x]
  rfl

include periodPositive torsion had in
/-- **The two-exponent passage of `Cᵀ` with marks at its input left leg** (of the grade `a - b`, so that the leg
becomes neutral). -/
theorem twoExpPassL_markIn_bank (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (a b : ℤ)
    (marks : List (Fin D.presentation.leftFields.length))
    (hg : (((marks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.leftOrder)) :
    (Matrix.of fun o i => emb (gradedProductTable D.presentation.leftFields marks i.2) * twoExpPassL D a b o i) ∈
      D.residuePalette.currentCodeMapBank (Fin.append (one[true]) (one[false])) (Fin.append (one[false]) (one[true]))
      (Fin.append (one[0]) (one[0])) (Fin.append (one[passCurL D a b]) (one[0]))
      (orderedProductChart (physicalPinChart pinR) (physicalPinChart pinL))
      (orderedProductChart (physicalPinChart pinL) (physicalPinChart pinR)) := by
  let G0 := passT D periodPositive leftDivides rightDivides a b
  let G1 := StepsRightMarks.markInput G0 1 rfl marks
  let G := G1.swapShores
  have h := bank_of_pinTable G (pinProd pinR pinL) (pinProd pinL pinR)
    (fun x hx => complete_prod pinR pinL complete_pinR complete_pinL x fun k => (hx k).trans (congrFun not_leftRight k))
    (fun x hx => complete_prod pinL pinR complete_pinL complete_pinR x fun k => (hx k).trans (congrFun not_rightLeft k))
  replace h := bank_congr D (p' := Fin.append (one[0]) (one[0])) not_leftRight not_rightLeft (by
    funext k
    fin_cases k
    · rfl
    · refine Prod.ext ?_ rfl
      change ((b - a : ℤ) : ZMod D.residuePalette.leftOrder) +
        (((marks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) = 0
      rw [hg]; push_cast; ring) (swap_out D a b) h
  rw [orderedProductChart_pin, orderedProductChart_pin]
  convert h using 1
  ext ⟨v, z⟩ ⟨x, y⟩
  simp only [twoExpPassL, Matrix.of_apply]
  change _ = emb (G.table (Fin.append (one[Sum.inl v]) (one[Sum.inr z])) (Fin.append (one[Sum.inr x]) (one[Sum.inl y])))
  rw [swap_pins v z, swap_pins' x y]
  erw [table_swapShores]
  erw [StepsRightMarks.markInput_table G0 1 rfl marks]
  erw [map_mul]
  change emb (gradedProductTable D.presentation.leftFields marks y) * _ = _
  rw [table_passT D periodPositive torsion leftDivides rightDivides a b x z y v,
    emb_pow_sub D periodPositive torsion had b y z, emb_pow_sub D periodPositive torsion had a v x]
  rfl

include periodPositive torsion had in
/-- **The two-exponent passage of `Cᵀ` with marks at its output left leg** (of the grade `b - a`, so that the leg
becomes neutral). -/
theorem twoExpPassL_markOut_bank (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (a b : ℤ)
    (marks : List (Fin D.presentation.leftFields.length))
    (hg : (((marks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.leftOrder)) :
    (Matrix.of fun o i => emb (gradedProductTable D.presentation.leftFields marks o.1) * twoExpPassL D a b o i) ∈
      D.residuePalette.currentCodeMapBank (Fin.append (one[true]) (one[false])) (Fin.append (one[false]) (one[true]))
      (Fin.append (one[0]) (one[passCurL D a b])) (Fin.append (one[0]) (one[0]))
      (orderedProductChart (physicalPinChart pinR) (physicalPinChart pinL))
      (orderedProductChart (physicalPinChart pinL) (physicalPinChart pinR)) := by
  let G0 := passT D periodPositive leftDivides rightDivides a b
  let G1 := StepsRightMarks.markOutput G0 0 rfl marks
  let G := G1.swapShores
  have h := bank_of_pinTable G (pinProd pinR pinL) (pinProd pinL pinR)
    (fun x hx => complete_prod pinR pinL complete_pinR complete_pinL x fun k => (hx k).trans (congrFun not_leftRight k))
    (fun x hx => complete_prod pinL pinR complete_pinL complete_pinR x fun k => (hx k).trans (congrFun not_rightLeft k))
  replace h := bank_congr D (r' := Fin.append (one[0]) (one[0])) not_leftRight not_rightLeft (swap_in D a b) (by
    funext k
    fin_cases k
    · refine Prod.ext ?_ rfl
      change ((b - a : ℤ) : ZMod D.residuePalette.leftOrder) -
        (((marks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) = 0
      rw [hg]; push_cast; ring
    · rfl) h
  rw [orderedProductChart_pin, orderedProductChart_pin]
  convert h using 1
  ext ⟨v, z⟩ ⟨x, y⟩
  simp only [twoExpPassL, Matrix.of_apply]
  change _ = emb (G.table (Fin.append (one[Sum.inl v]) (one[Sum.inr z])) (Fin.append (one[Sum.inr x]) (one[Sum.inl y])))
  rw [swap_pins v z, swap_pins' x y]
  erw [table_swapShores]
  erw [StepsRightMarks.markOutput_table G0 0 rfl marks]
  erw [map_mul]
  change emb (gradedProductTable D.presentation.leftFields marks v) * _ = _
  rw [table_passT D periodPositive torsion leftDivides rightDivides a b x z y v,
    emb_pow_sub D periodPositive torsion had b y z, emb_pow_sub D periodPositive torsion had a v x]
  rfl

/-- **Closing the right legs of `twoExpPassL^* twoExpPassL`**: `n³` times the identity of the left leg. -/
theorem trace_twoExpPassL {a b : ℤ} (hA : (StepsRuns.pw Cᵀ a).IsHadamard) (hB : (StepsRuns.pw Cᵀ b).IsHadamard) :
    traceFirstFactor ((twoExpPassL D a b)ᴴ * twoExpPassL D a b) = nn ^ 3 • (1 : Matrix (Fin q) (Fin q) ℂ) := by
  ext y' y
  simp only [traceFirstFactor, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, twoExpPassL,
    Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have e : ∀ x v z, star (StepsRuns.pw Cᵀ a x y' * star (StepsRuns.pw Cᵀ b z y') * StepsRuns.pw Cᵀ b z v *
      star (StepsRuns.pw Cᵀ a x v)) * (StepsRuns.pw Cᵀ a x y * star (StepsRuns.pw Cᵀ b z y) * StepsRuns.pw Cᵀ b z v *
      star (StepsRuns.pw Cᵀ a x v)) =
      (star (StepsRuns.pw Cᵀ a x y') * StepsRuns.pw Cᵀ a x y) * (star (StepsRuns.pw Cᵀ b z y) * StepsRuns.pw Cᵀ b z y') := by
    intro x v z
    have hb := StepsRuns.had_abs hB z v
    have ha := StepsRuns.had_abs hA x v
    simp only [star_mul', star_star]
    simp only [Complex.star_def] at *
    linear_combination ((starRingEnd ℂ) (StepsRuns.pw Cᵀ a x y') * StepsRuns.pw Cᵀ a x y *
      ((starRingEnd ℂ) (StepsRuns.pw Cᵀ b z y) * StepsRuns.pw Cᵀ b z y')) *
      ((StepsRuns.pw Cᵀ a x v * (starRingEnd ℂ) (StepsRuns.pw Cᵀ a x v)) * hb) +
      ((starRingEnd ℂ) (StepsRuns.pw Cᵀ a x y') * StepsRuns.pw Cᵀ a x y *
      ((starRingEnd ℂ) (StepsRuns.pw Cᵀ b z y) * StepsRuns.pw Cᵀ b z y')) * (by linear_combination ha :
        StepsRuns.pw Cᵀ a x v * (starRingEnd ℂ) (StepsRuns.pw Cᵀ a x v) - 1 = 0)
  simp only [e]
  have hcA := StepsRuns.had_col hA y' y
  have hcB := StepsRuns.had_col hB y y'
  simp only [Complex.star_def]
  rw [show (∑ x, ∑ v, ∑ z, (starRingEnd ℂ) (StepsRuns.pw Cᵀ a x y') * StepsRuns.pw Cᵀ a x y *
      ((starRingEnd ℂ) (StepsRuns.pw Cᵀ b z y) * StepsRuns.pw Cᵀ b z y')) =
      nn * ((∑ x, (starRingEnd ℂ) (StepsRuns.pw Cᵀ a x y') * StepsRuns.pw Cᵀ a x y) *
        (∑ z, (starRingEnd ℂ) (StepsRuns.pw Cᵀ b z y) * StepsRuns.pw Cᵀ b z y')) by
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [← Finset.sum_mul]
    ring]
  rw [hcA, hcB]
  by_cases h : y' = y
  · subst h; simp; ring
  · simp [h, Ne.symm h]

include periodPositive torsion had in
/-- **The left leg at the current of the two-exponent passage of `Cᵀ`**: the identity of the left colour wire is
realisable at the current `b - a`. -/
theorem chargedLeft_unit [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    {a b : ℤ} (hA : (StepsRuns.pw Cᵀ a).IsHadamard) (hB : (StepsRuns.pw Cᵀ b).IsHadamard) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ D.residuePalette.currentCodeMapBank (one[false]) (one[false])
      (one[passCurL D a b]) (one[passCurL D a b]) (physicalPinChart pinL) (physicalPinChart pinL) := by
  have hq : Fintype.card (Fin q) ≠ 0 := Fintype.card_ne_zero
  have M := twoExpPassL_bank D periodPositive torsion had leftDivides rightDivides a b
  have Ma := D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate
    lc.compatible M
  have S := D.residuePalette.currentCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ (physicalPinChart_isometry _) (physicalPinChart_isometry _)]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) M Ma
  have T := D.residuePalette.currentCodeMapBank_traceFirstCharged (physicalPinChart_isometry _) S
  rw [trace_twoExpPassL D hA hB] at T
  have T' := D.residuePalette.currentCodeMapBank_invNatSmul T (n := Fintype.card (Fin q) ^ 3) (pow_ne_zero _ hq)
  rw [smul_smul, Nat.cast_pow, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq)), one_smul] at T'
  exact T'

theorem ones_left_current [Nonempty (Fin q)]
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) :
    (Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ)) ∈ D.residuePalette.currentCodeMapBank
      (Fin.elim0 : Fin 0 → Bool) (one[false]) Fin.elim0 (one[0]) emptyPacketChart (physicalPinChart pinL) := by
  have h := StepsFiveWire.controlWire_ones_current D lc
  have e : (Fin.elim0 : Fin 0 → D.residuePalette.PortCurrent) = 0 := funext fun i => i.elim0
  rw [e]
  exact h

theorem wire_right_current [Nonempty (Fin q)]
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ D.residuePalette.currentCodeMapBank (one[true]) (one[true]) (one[0]) (one[0])
      (physicalPinChart pinR) (physicalPinChart pinR) := by
  have h := StepsFiveWire.controlWire_wire_current D rc
  convert h using 3 <;> first | rfl | (funext i; rfl)

/-- The Stinespring isometry of a weight of the left side, in colour coordinates: `n² V_x(y, z)` at `((y, x), z)`. -/
def stineWL (a b : ℤ) (f : Fin q → ℂ) : Matrix (Fin q × Fin q) (Fin q) ℂ :=
  Matrix.of fun o z => ∑ v, f v * star (twoExpPassL D a b (v, z) o)

/-- Its turned conjugate, in colour coordinates, at `((v, z), y)`. -/
def stineWBarL (a b : ℤ) (f : Fin q → ℂ) : Matrix (Fin q × Fin q) (Fin q) ℂ :=
  Matrix.of fun o x => ∑ y, star (f y) * twoExpPassL D b a o (x, y)

include periodPositive torsion had in
/-- **The Stinespring isometry of a weight of the left side is realisable**, with its auxiliary left leg at the
current `b - a`. -/
theorem stineWL_bank [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    (a b : ℤ) {f : Fin q → ℂ} (conjMarks : List (Fin D.presentation.leftFields.length))
    (hf' : ∀ x, emb (gradedProductTable D.presentation.leftFields conjMarks x) = star (f x))
    (hg : (((conjMarks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.leftOrder)) :
    stineWL D a b f ∈ D.residuePalette.currentCodeMapBank (one[true]) (Fin.append (one[true]) (one[false]))
      (one[0]) (Fin.append (one[0]) (one[passCurL D a b])) (physicalPinChart pinR)
      (orderedProductChart (physicalPinChart pinR) (physicalPinChart pinL)) := by
  have M := twoExpPassL_markOut_bank D periodPositive torsion had leftDivides rightDivides a b conjMarks hg
  have Ma := D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate
    lc.compatible M
  have I := insertLeft_current (wire_right_current D rc) (ones_left_current D lc)
  have S := D.residuePalette.currentCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ (physicalPinChart_isometry _) (physicalPinChart_isometry _)]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) I Ma
  convert S using 1
  ext ⟨x, y⟩ z
  simp only [stineWL, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type, hf',
    mul_ite, mul_one, mul_zero, star_mul', star_star]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
  simp [mul_comm]

include periodPositive torsion had in
/-- **The turned conjugate of the Stinespring isometry of a weight of the left side is realisable**, with its
auxiliary left leg at the current `a - b`. -/
theorem stineWBarL_bank [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    (a b : ℤ) {f : Fin q → ℂ} (conjMarks : List (Fin D.presentation.leftFields.length))
    (hf' : ∀ x, emb (gradedProductTable D.presentation.leftFields conjMarks x) = star (f x))
    (hg : (((conjMarks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.leftOrder)) :
    stineWBarL D a b f ∈ D.residuePalette.currentCodeMapBank (one[true]) (Fin.append (one[false]) (one[true]))
      (one[0]) (Fin.append (one[passCurL D b a]) (one[0])) (physicalPinChart pinR)
      (orderedProductChart (physicalPinChart pinL) (physicalPinChart pinR)) := by
  have M := twoExpPassL_markIn_bank D periodPositive torsion had leftDivides rightDivides b a conjMarks hg
  have I := insertRight_current (wire_right_current D rc) (ones_left_current D lc)
  have S := D.residuePalette.currentCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ (physicalPinChart_isometry _) (physicalPinChart_isometry _)]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) I M
  convert S using 1
  ext ⟨v, z⟩ x
  simp only [stineWBarL, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, hf',
    mul_ite, mul_one, mul_zero]
  symm
  rw [Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun y _ => by simp [hb]) (by simp)]
  simp

include periodPositive torsion had in
/-- **The charged left leg** at the current `b - a` of the two-exponent passage of `Cᵀ`, as a charged wire. -/
def chargedLeft [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    {a b : ℤ} (hA : (StepsRuns.pw Cᵀ a).IsHadamard) (hB : (StepsRuns.pw Cᵀ b).IsHadamard) :
    ChargedWire D (Fin q) where
  len := 1
  word := one[false]
  cur := one[passCurL D a b]
  chart := physicalPinChart pinL
  iso := physicalPinChart_isometry _
  unit := chargedLeft_unit D periodPositive torsion had leftDivides rightDivides lc hA hB

theorem pinL_real (p : Fin 1 → Fin q ⊕ Fin q) (i : Fin q) :
    star (physicalPinChart pinL p i) = physicalPinChart pinL p i := by
  simp only [physicalPinChart, Matrix.of_apply]
  split_ifs <;> simp

theorem neg_passCurL (a b : ℤ) : -(passCurL D a b) = passCurL D b a := by
  simp only [passCurL]
  ext
  · simp only [Prod.fst_neg]; push_cast; ring
  · simp

include periodPositive torsion had in
/-- **The cap of the charged left leg and its dual**: `e_x ⊗ e_x̂ ↦ [x = x̂]`, at the currents `b - a` and
`a - b`. -/
theorem capLeft_bank [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    {a b : ℤ} (hA : (StepsRuns.pw Cᵀ a).IsHadamard) (hB : (StepsRuns.pw Cᵀ b).IsHadamard) :
    (coordinateCupColumn : Matrix (Fin q × Fin q) Unit ℂ)ᴴ ∈ D.residuePalette.currentCodeMapBank
      (Fin.append (one[false]) (one[false])) (Fin.elim0 : Fin 0 → Bool)
      (Fin.append (one[passCurL D a b]) (one[passCurL D b a]))
      Fin.elim0 (orderedProductChart (physicalPinChart pinL) (physicalPinChart pinL)) emptyPacketChart := by
  let K := chargedLeft D periodPositive torsion had leftDivides rightDivides lc hA hB
  have h := K.cupS_holds
  have ha := D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate
    lc.compatible h
  have e1 : K.matrices.cur = Fin.append (one[passCurL D a b]) (one[passCurL D b a]) := by
    change Fin.append (one[passCurL D a b]) K.dualCur = _
    congr 1
    funext i
    change -(passCurL D a b) = passCurL D b a
    exact neg_passCurL D a b
  have e2 : K.matrices.chart = orderedProductChart (physicalPinChart pinL) (physicalPinChart pinL) := by
    change orderedProductChart (physicalPinChart pinL) (reverseDualProbeChart (physicalPinChart pinL)) = _
    rw [reverseDualProbeChart_oneSite _ (pinL_real (q := q))]
  rw [e1, e2] at ha
  exact ha

/-- The closed product of the two Stinespring pieces: `∑_x S((p, x), y) S̄((x, p'), y')`. -/
def sopWL (a b : ℤ) (f : Fin q → ℂ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun o i => ∑ y, stineWL D a b f (o.1, y) i.1 * stineWBarL D a b f (y, o.2) i.2

include periodPositive torsion had in
/-- **The closed product of the Stinespring pieces of a weight of the left side is realisable on the matrices of
the right colour wire**, the charged legs closed by the cap. -/
theorem sopWL_bank [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {a b : ℤ} (hA : (StepsRuns.pw Cᵀ a).IsHadamard) (hB : (StepsRuns.pw Cᵀ b).IsHadamard) {f : Fin q → ℂ}
    (conjMarks : List (Fin D.presentation.leftFields.length))
    (hf' : ∀ x, emb (gradedProductTable D.presentation.leftFields conjMarks x) = star (f x))
    (hg : (((conjMarks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.leftOrder)) :
    sopWL D a b f ∈ D.residuePalette.currentCodeMapBank (Fin.append (one[true]) (one[true]))
      (Fin.append (one[true]) (one[true])) (Fin.append (one[0]) (one[0])) (Fin.append (one[0]) (one[0]))
      (orderedProductChart (physicalPinChart pinR) (physicalPinChart pinR))
      (orderedProductChart (physicalPinChart pinR) (physicalPinChart pinR)) := by
  have S1 := stineWL_bank D periodPositive torsion had leftDivides rightDivides lc rc a b conjMarks hf' hg
  have S2 := stineWBarL_bank D periodPositive torsion had leftDivides rightDivides lc rc a b conjMarks hf' hg
  have X1 := D.residuePalette.currentCodeMapBank_parallel S1 S2
  have X2 := D.residuePalette.currentCodeMapBank_assocOutputRight X1
  have cap := capLeft_bank D periodPositive torsion had leftDivides rightDivides lc hA hB
  have Q0 := D.residuePalette.currentCodeMapBank_parallel cap (wire_right_current D rc)
  have Q1 := D.residuePalette.currentCodeMapBank_assocInputRight Q0
  have Q2 := D.residuePalette.currentCodeMapBank_recastCuts Q1 rfl (show 1 = 0 + 1 from rfl) rfl ?_ rfl ?_
    (Equiv.refl _) (Equiv.punitProd (Fin q)).symm (v' := one[true]) (q' := one[0])
    (B' := physicalPinChart pinR) rfl ?_
  · have Q := D.residuePalette.currentCodeMapBank_parallel (wire_right_current D rc) Q2
    have Y := D.residuePalette.currentCodeMapBank_series
      (by rw [orderedProductChart_isometry _ _ (physicalPinChart_isometry _) (orderedProductChart_isometry _ _
            (physicalPinChart_isometry _) (orderedProductChart_isometry _ _ (physicalPinChart_isometry _)
              (physicalPinChart_isometry _)))]
          ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) X2 Q
    convert Y using 1
    ext ⟨p, p'⟩ ⟨x, x'⟩
    simp only [sopWL, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Equiv.prodAssoc_symm_apply, id, conjTranspose_apply,
      coordinateCupColumn, Equiv.refl_apply, Equiv.punitProd_symm_apply]
    symm
    rw [Finset.sum_eq_single p (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single p' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · funext i; fin_cases i; rfl
  · funext i; fin_cases i; rfl
  · ext pins x
    rw [Matrix.submatrix_apply]
    simp only [Equiv.punitProd_symm_apply]
    rw [oPC_apply]
    simp only [emptyPacketChart, Matrix.of_apply, one_mul]
    congr 1
    funext k
    simp only [Function.comp_apply]
    congr 1
    exact Fin.ext (by simp)

theorem stineWL_eq [Nonempty (Fin q)] (a b : ℤ) (f : Fin q → ℂ) (p y x : Fin q) :
    stineWL D a b f (p, y) x = nn * StepsWeight.Vm (StepsRuns.pw Cᵀ a) (StepsRuns.pw Cᵀ b) f y p x := by
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [stineWL, twoExpPassL, Matrix.of_apply, StepsWeight.Vm_apply, StepsWeight.Tm_apply, star_mul',
    star_star]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Complex.star_def]
  field_simp

theorem stineWBarL_eq [Nonempty (Fin q)] (a b : ℤ) (f : Fin q → ℂ) (y p x : Fin q) :
    stineWBarL D a b f (y, p) x = nn * star (StepsWeight.Vm (StepsRuns.pw Cᵀ a) (StepsRuns.pw Cᵀ b) f y p x) := by
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [stineWBarL, twoExpPassL, Matrix.of_apply, StepsWeight.Vm_apply, StepsWeight.Tm_apply, star_mul',
    star_star, star_sum, star_inv₀, star_natCast]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Complex.star_def, Complex.conj_conj]
  field_simp

/-- `sopWL = n² sop(V)`. -/
theorem sopWL_eq [Nonempty (Fin q)] (a b : ℤ) (f : Fin q → ℂ) :
    sopWL D a b f = (nn * nn) • StepsChannel.sop (StepsWeight.Vm (StepsRuns.pw Cᵀ a) (StepsRuns.pw Cᵀ b) f) := by
  ext ⟨p, p'⟩ ⟨x, x'⟩
  simp only [sopWL, Matrix.of_apply, stineWL_eq, stineWBarL_eq, StepsChannel.sop, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Complex.star_def]
  ring

include periodPositive torsion had in
/-- **Lemma 14.18, the channel of a weight of the left side** (`The matrices of the weight`, mirror): for a
weight `f ≠ 0` of the left side, a product of left fields whose conjugate `conj f` is a product of left fields of
the degree `b - a`, the family `V_x / √n_f` formed with `Cᵀ` is a channel on the right colour wire read on its
matrices: the Stinespring isometry is the two-exponent passage of `Cᵀ` with `conj f` at its far left leg, closed
by `𝟙`, and its auxiliary left leg, at the current `b - a`, is closed against the turned conjugate by the cap. -/
theorem isMatrixChannel_weightFamilyL [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {a b : ℤ} (hA : (StepsRuns.pw Cᵀ a).IsHadamard) (hB : (StepsRuns.pw Cᵀ b).IsHadamard) {f : Fin q → ℂ}
    (hf : f ≠ 0) (conjMarks : List (Fin D.presentation.leftFields.length))
    (hf' : ∀ x, emb (gradedProductTable D.presentation.leftFields conjMarks x) = star (f x))
    (hg : (((conjMarks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.leftOrder)) :
    IsMatrixChannel D (controlWire D rc) (StepsWeight.weightFamily (StepsRuns.pw Cᵀ a) (StepsRuns.pw Cᵀ b) f) := by
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, StepsWeight.weightFamily_unital hA hB hf, StepsWeight.weightFamily_tp hA hB hf,
    StepsWeight.weightFamily_ones hA hB hf⟩
  have h := sopWL_bank D periodPositive torsion had leftDivides rightDivides lc rc hA hB conjMarks hf' hg
  rw [appendZero_pair D] at h
  have h0 := neutralBank_of_currentBank h
  have hs := D.neutralCodeMapBank_smul h0 ((StepsWeight.nf f)⁻¹ * (nn * nn)⁻¹)
    (mul_ne_zero (inv_ne_zero (StepsWeight.nf_ne_zero hf)) (inv_ne_zero (mul_ne_zero hn hn)))
  rw [sopWL_eq, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hn hn), mul_one] at hs
  unfold RealisableOnMatrices FramedWire.matricesWord FramedWire.matricesChart
  rw [controlWire_dualChart]
  have e : StepsChannel.sop (StepsWeight.weightFamily (StepsRuns.pw Cᵀ a) (StepsRuns.pw Cᵀ b) f) =
      (StepsWeight.nf f)⁻¹ • StepsChannel.sop (StepsWeight.Vm (StepsRuns.pw Cᵀ a) (StepsRuns.pw Cᵀ b) f) := by
    unfold StepsWeight.weightFamily
    rw [sop_smul]
    congr 1
    rw [show star (StepsWeight.snf f)⁻¹ = (StepsWeight.snf f)⁻¹ by
      rw [star_inv₀]; exact congrArg _ (StepsWeight.conj_snf f)]
    exact StepsWeight.inv_snf_sq hf
  rw [e]
  exact hs

end SymPlGH.Paper.StepsWeightChannelLeft
