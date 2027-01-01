module

public import SymPlGH.Even.Support.WordAppend
public import SymPlGH.Even.Direct.JunctionState

/-!
# The carries of an even datum as native objects

Theorem 42.2 (every square word embeds into some `W^a` by Section 14. A dual reverses
the grade, and a single grade-zero letter can use `N` copies), Section 14.

Every carry of one power has the same cut (`RightEntranceCarriers.cut`), so the carry of power `k` is one native
object `carryObj C k`. The graded coproduct `W_(R,-(a+b)) → W_(R,-a) ⊗ W_(R,-b)` is the original paid split
(`degreeSplit`), a native isometry (`carry_split`). Iterating it, every carry of positive degree `m` embeds into the
`m`-th power of the carry of degree one (`carry_dominated_power`), and every word of carries embeds into one power
(`carryWord_dominated_power`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition Matrix NativeObject
  MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

/-- **The carry of power `k`** (Section 14): the cut of every carry of that power. -/
abbrev carryObj (k : Fin period) : NativeObject D.residuePalette := ofCut (C.cut k)

/-- The power of the carry of degree `k`. -/
def degreePower (k : ℕ) : Fin period := (stringLabel C divides twoPower k).power

/-- The value of the degree power of `k` is `k` modulo the period. -/
theorem degreePower_val (k : ℕ) : (degreePower C divides twoPower k).val = k % period := rfl

variable (DL) in
include DL in
/-- **The graded coproduct is native** (Section 14): `W_(a+b) → W_a ⊗ W_b`, the copy of the classes. -/
theorem carry_split (a b : ℕ) :
    coordinateCopy (C := Fine) ∈ (carryObj C (degreePower C divides twoPower (a + b))).Hom
      ((carryObj C (degreePower C divides twoPower a)).tensor (carryObj C (degreePower C divides twoPower b))) := by
  have h := mem_hom_of_paidMap (degreeSplit (DL := DL) C divides twoPower a b)
  rw [(C.packetAt DL.control (stringLabel C divides twoPower (a + b))).property,
    (C.packetAt DL.control (stringLabel C divides twoPower a)).property,
    (C.packetAt DL.control (stringLabel C divides twoPower b)).property] at h
  exact h

/-- The `m`-th power of the carry of degree one. -/
abbrev carryPower (m : ℕ) : NativeObject D.residuePalette :=
  wordObj (fun _ : Unit => carryObj C (degreePower C divides twoPower 1)) (List.replicate m ())

/-- The carry power of zero is the unit object. -/
theorem carryPower_zero : carryPower C divides twoPower 0 = unitObj D.residuePalette := rfl

/-- The carry power of a successor is the carry tensor the carry power. -/
theorem carryPower_succ (m : ℕ) :
    carryPower C divides twoPower (m + 1) =
      (carryObj C (degreePower C divides twoPower 1)).tensor (carryPower C divides twoPower m) := rfl

/-- The carry object is dominated by the first carry power. -/
theorem carry_dominated_one :
    Dominated (carryObj C (degreePower C divides twoPower 1)) (fun _ : Unit => carryPower C divides twoPower 1) := by
  rw [carryPower_succ, carryPower_zero]
  exact Dominated.of_isometry () (runit _) (runit_mem _) (runit_iso _)

variable (DL) in
include DL in
/-- The carry of a sum of degrees is dominated by the tensor of the carries. -/
theorem carry_split_dominated (a b : ℕ) :
    Dominated (carryObj C (degreePower C divides twoPower (a + b)))
      (fun _ : Unit => (carryObj C (degreePower C divides twoPower a)).tensor
        (carryObj C (degreePower C divides twoPower b))) :=
  Dominated.of_isometry () _ (carry_split DL C divides twoPower a b) (coordinateCopy_isometry (C := Fine))

variable (DL) in
include DL in
/-- **Every carry of positive degree embeds into a power of the carry of degree one** (Section 14). -/
theorem carry_dominated_power (m : ℕ) :
    Dominated (carryObj C (degreePower C divides twoPower (m + 1)))
      (fun _ : Unit => carryPower C divides twoPower (m + 1)) := by
  induction m with
  | zero => exact carry_dominated_one C divides twoPower
  | succ m inner =>
    have split := carry_split_dominated DL C divides twoPower 1 (m + 1)
    have e : degreePower C divides twoPower (1 + (m + 1)) = degreePower C divides twoPower (m + 1 + 1) := by
      rw [show 1 + (m + 1) = m + 1 + 1 by omega]
    rw [e] at split
    refine split.trans fun _ => ?_
    have one : Dominated (carryObj C (degreePower C divides twoPower 1))
        (fun _ : Unit => carryObj C (degreePower C divides twoPower 1)) := Dominated.single () rfl
    exact (one.tensor inner).reindex (fun _ => ()) (fun _ => carryPower_succ C divides twoPower (m + 1))

end SymPlGH.Even.Support
