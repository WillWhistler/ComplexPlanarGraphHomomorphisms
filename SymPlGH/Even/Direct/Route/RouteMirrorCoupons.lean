module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessSmall
public import SymPlGH.Evaluation.Odd.Record.Row.RowSlotCodes

/-!
# The output selections of the coupons of the datum with mirrors

Lemmas 14.36 and 14.37, read along the embedding of a datum into the datum with mirrors.

A coupon output of the datum, extended to the datum with mirrors by the first slots of the output word at the coupon
types off the kept ones (`mirrorExtSel`), agrees with it at the kept coupon types (`mirrorExtSel_embedIdx`) and reads
the output word of every coupon type from its input word (`mirrorExtSel_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Mirrors

variable {L : ExactFieldPresentation} (R : RecordDatum L) {readers : Fin R.letters → ℕ}
  (hpos : ∀ a, 0 < readers a)

open Classical in
/-- **A coupon output of selected words extended to the datum with mirrors**: at a kept coupon type the output of its
coupon type, at any other coupon type the first slots of its output word. -/
def mirrorExtSel {H α : Type} (out : H → Fin R.signature.coupons → α → TSel readers → TSel readers) :
    H → Fin R.withMirrors.signature.coupons → α → TSel readers → TSel readers :=
  fun ρ k g tu => if h : ∃ j, R.embedIdx j = k then out ρ h.choose g tu
    else TSel.orFirst hpos (R.withMirrors.signature.output k) tu

/-- **The extended coupon output agrees at the kept coupon types.** -/
theorem mirrorExtSel_embedIdx {H α : Type} (out : H → Fin R.signature.coupons → α → TSel readers → TSel readers)
    (ρ : H) (k : Fin R.signature.coupons) (g : α) (tu : TSel readers) :
    mirrorExtSel R hpos out ρ (R.embedIdx k) g tu = out ρ k g tu := by
  have h : ∃ j, R.embedIdx j = R.embedIdx k := ⟨k, rfl⟩
  unfold mirrorExtSel
  split
  · rename_i h'
    exact congrArg (fun j => out ρ j g tu) (embedIdx_injective R h'.choose_spec)
  · exact absurd h ‹_›

/-- **The extended coupon output reads the output word of every coupon type from its input word**, when the coupon
output does at the coupon types of the datum. -/
theorem mirrorExtSel_letters {H α : Type} (out : H → Fin R.signature.coupons → α → TSel readers → TSel readers)
    (hout : ∀ ρ k g (tu : TSel readers), tu.letters = R.signature.input k →
      (out ρ k g tu).letters = R.signature.output k)
    (ρ : H) (k : Fin R.withMirrors.signature.coupons) (g : α) (tu : TSel readers)
    (hu : tu.letters = R.withMirrors.signature.input k) :
    (mirrorExtSel R hpos out ρ k g tu).letters = R.withMirrors.signature.output k := by
  unfold mirrorExtSel
  split
  · rename_i h
    have hk := h.choose_spec
    obtain ⟨j, hj⟩ : ∃ j, j = h.choose := ⟨_, rfl⟩
    rw [← hj] at hk ⊢
    subst hk
    rw [R.output_embedIdx]
    exact hout ρ j g tu (hu.trans (R.input_embedIdx j))
  · exact TSel.letters_orFirst hpos _ _

end Mirrors

end SymPlGH.Record.Direct
