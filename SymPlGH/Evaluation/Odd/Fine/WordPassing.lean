module

public import SymPlGH.Evaluation.Odd.Fine.TensorPassing
public import SymPlGH.Evaluation.Odd.Fine.CarrierWords

/-!
# A passing component passes every word carrier (Lemmas 13.19 and 15.16)

Lemma 15.16 (the components pass every word), Lemma 13.19. A
central projection of the reference passes the unit carrier, whose compressed passage is literal
(`passesCarrier_unitC`), and a component passing two carriers passes their tensor
(`passesCarrier_tensor`); so a component passing the carriers of the letters passes the carrier of
every word (`passesCarrier_word`): the hypothesis `pass` of the actual class on the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Decision.Spaces
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

include hV hp in
/-- **A central projection passes the unit carrier.** -/
theorem passesCarrier_unitC :
    PassesCarrier (F.compMulOf sort R.ι) R.unitCol
      (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) (V * Vᴴ) := by
  have laws := R.specialDaggerFrobenius
  have hb : ∀ l' l : Fin k, passageBlock (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) l' l =
      if l' = l then 1 else 0 := by
    intro l' l
    have h := compPass_block_unit R (CodeFamily.Carrier.unitC F) (CodeFamily.Carrier.Hom.id _) l' l
    rw [Matrix.mul_one] at h
    exact h
  refine passesCarrier_of_literal laws (R.compPass_unitary' _).1 (R.compPass_mul' _) hp hV.central ?_
  rintro ⟨⟩ t ⟨⟩
  have e : ∀ x : Fin k, F.compPass (CodeFamily.Carrier.unitC F) sort R.ι ((), t) (x, ()) =
      if t = x then 1 else 0 := by
    intro x
    have := congrFun (congrFun (hb t x) ()) ()
    simp only [passageBlock] at this
    rw [this]
    split_ifs <;> rfl
  simp [e]

variable {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (P : ∀ a, F.Carrier (Y a))

include hV hp in
/-- **A component passing the letters passes every word carrier.** -/
theorem passesCarrier_word
    (passL : ∀ a, PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P a) sort R.ι) (V * Vᴴ)) :
    ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
      (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)
  | .empty => passesCarrier_unitC R hV hp
  | .letter a => passL a
  | .tensor u v => passesCarrier_tensor R hV hp (wordCar P u) (wordCar P v)
      (passesCarrier_word passL u) (passesCarrier_word passL v)

end SymPlGH.Evaluation.Odd.Fine
