module

public import SymPlGH.Evaluation.Odd.Record.Row.RowWalkCongruence

/-!
# The label of a union is a congruence on each of its tables

Lemma 14.36 (the decoration clause at the left outer identity: the union over the members of the
fibres of the top label), Lemma 14.36.

The label read at the union of a left outer identity is, at every tuple, the code of the top label of the visit under
an injective code. The top label is a congruence on the domain of the walk, and every table of the union lies in that
domain, so the label is a congruence on each table (`labelCongruence_of_code_top`), the premise `hcong` of
`preFacts_unionBlocks`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Core (LabelCongruence)

section Union

variable {D' : Type} {N : ℕ} {op : D' → D' → D' → D'}

/-- **A label that is everywhere an injective code of a congruence is a congruence on every smaller support**
(Lemma 14.36): the top label `top` a congruence on the domain `D`, the label `lab` the code `enc` of
`top` at every tuple,
and the support `R` inside `D`. -/
theorem labelCongruence_of_code_top {Q T : Type} {D R : (Fin N → D') → Prop} {lab : (Fin N → D') → Q}
    {top : (Fin N → D') → T} {enc : T → Q} (hR : ∀ z, R z → D z) (hlab : ∀ z, lab z = enc (top z))
    (henc : Function.Injective enc) (htop : LabelCongruence op D top) : LabelCongruence op R lab := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  rw [hlab, hlab] at e₁ e₂ e₃ ⊢
  exact congrArg enc (htop a b c a' b' c' (hR a ha) (hR b hb) (hR c hc) (hR a' ha') (hR b' hb') (hR c' hc')
    (henc e₁) (henc e₂) (henc e₃))

end Union

end SymPlGH.Evaluation.Odd.Record
