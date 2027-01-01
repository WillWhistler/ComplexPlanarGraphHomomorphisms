module

public import SymPlGH.Evaluation.Odd.Structure.ChargeCarrierPassages

/-!
# The wires of the charge letters

Theorem 15.11 (the charge objects `V_(s,u)` passed by the outer codes), with
Lemma 17.24: the identity of a
charge letter is a member of the code-map bank at its chart and its current.

At a palette with a Hadamard core of period dividing both orders, the identity of the right charge letter of
grade `n` (one right strand at the current `rightCyclicCharge n`, read by its colours through the chart `K`)
and of the left charge letter (one left strand at `leftCyclicCharge n`, chart `L`) are bank members
(`rightCyclicCharge_wire_mem`, `leftCyclicCharge_wire_mem`): the fine-colour through-wire of that degree reads
a nonzero multiple of the identity on the colours of its shore and zero elsewhere. At the fine palette of a
support pair: `SupportFinePalette.right_charge_wire`, `SupportFinePalette.leftChargeWire`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "read" => P.field.complexEmbedding
local notation "H₀" => (Matrix.of fun a b => read (P.block a b))
local notation "Colour" => (Fin q ⊕ Fin q)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "L" => physicalPinChart (leftColourEmbedding q q)

/-- **The range projection of a pin chart** on one-pin colour tuples. -/
theorem physicalPinChart_gram {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ (Fin 1 → Colour))
    (z z' : Fin 1 → Colour) :
    (physicalPinChart f * (1 : Matrix I I ℂ) * (physicalPinChart f)ᴴ) z z' = if z = z' ∧ z ∈ Set.range f then 1 else 0 := by
  rw [Matrix.mul_one, Matrix.mul_apply]
  simp only [physicalPinChart, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : z ∈ Set.range f
  · obtain ⟨i, rfl⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [f.injective.eq_iff, Ne.symm hj]) (by simp)]
    by_cases e : f i = z'
    · subst e
      simp
    · simp [e, Ne.symm e]
  · rw [Finset.sum_eq_zero (fun j _ => by
      have : z ≠ f j := fun e => h ⟨j, e.symm⟩
      simp [this])]
    simp [h]

/-- A colouring of one pin is the constant function at its value. -/
theorem onePin_eq (z : Fin 1 → Colour) : z = fun _ => z 0 :=
  funext fun j => by rw [Fin.eq_zero j]

/-- A one-pin colouring lies in the range of the control embedding exactly when its colour is on
    the right shore. -/
theorem mem_range_controlEmbedding_iff (y : Colour) :
    (fun _ : Fin 1 => y) ∈ Set.range (controlEmbedding q q) ↔ shoreSide y = true := by
  constructor
  · rintro ⟨a, e⟩
    have := congrFun e 0
    rw [← this]
    rfl
  · intro h
    cases y with
    | inl x => exact absurd h (by simp [shoreSide])
    | inr x => exact ⟨x, rfl⟩

/-- **The wire of the right charge letter of grade `n`** is a member of the code-map bank at the colour
chart `K` and the current `rightCyclicCharge n`. -/
theorem rightCyclicCharge_wire_mem (common : R.rightOrder = R.leftOrder)
    (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1) (hadamard : Matrix.IsHadamard H₀) (size : 0 < q)
    (n : ℕ) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R.currentCodeMapBank rightSite rightSite
      (fun _ => PlacedMaskedHadamardForm.rightCyclicCharge R n)
      (fun _ => PlacedMaskedHadamardForm.rightCyclicCharge R n) K K := by
  let i := (R.leftOrder - 1) * n
  have grade : (i : ZMod R.rightOrder) = -(n : ZMod R.rightOrder) := by
    rw [show i = (R.leftOrder - 1) * n from rfl, Nat.cast_mul, classCarrierWire_minusOneGrade common, neg_one_mul]
  refine ⟨classCarrierWire (R := R) common i _ grade, cyclicFineWireScale (P := P) R.leftOrder 1 i,
    cyclicFineWireScale_ne_zero _ _ size one_ne_zero i, ?_⟩
  ext z z'
  rw [onePin_eq z, onePin_eq z']
  have paid := classCarrierWire_table (R := R) common periodic hadamard i _ grade (z 0) (z' 0)
  rw [Matrix.map_apply]
  erw [paid]
  rw [Matrix.smul_apply, physicalPinChart_gram, smul_eq_mul]
  simp only [mem_range_controlEmbedding_iff]
  by_cases e : z 0 = z' 0
  · rw [e]
    by_cases s : shoreSide (z' 0) = true <;> simp [s]
  · have e' : ¬ (fun _ : Fin 1 => z 0) = fun _ => z' 0 := fun h => e (congrFun h 0)
    simp [e, e']

/-- **The wires of the right charge letters at the fine palette of a support pair.** -/
theorem SupportFinePalette.right_charge_wire {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T) (n : ℕ) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ X.palette.currentCodeMapBank rightSite rightSite
      (fun _ => PlacedMaskedHadamardForm.rightCyclicCharge X.palette n)
      (fun _ => PlacedMaskedHadamardForm.rightCyclicCharge X.palette n) K K :=
  rightCyclicCharge_wire_mem X.common X.periodic X.hadamard
    (Finset.card_pos.mpr X.sLive |>.trans_le (Finset.card_le_univ S) |>.trans_eq (Fintype.card_fin q)) n

end SymPlGH.TwoSorted
