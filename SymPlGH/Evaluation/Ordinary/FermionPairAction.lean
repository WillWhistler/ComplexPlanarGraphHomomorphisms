module

public import SymPlGH.Evaluation.Ordinary.FermionPairSplit

/-!
# A group acting on the pairs of an involution up to the involution

Lemma 17.16. Let maps `act g` of a type commute with an involution `σ`, and compose by the group law
up to `σ`: `act 1 x` is
`x` or `σ x`, and `act (g h) x` is `act g (act h x)` or its image under `σ`. Then the group acts on the classes
`{x, σ x}` of the pairs by the classes of the images (`pairQuotAction`, `pairQuotAction_mk`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

variable {α : Type} (σ : α → α) (hσ : ∀ x, σ (σ x) = x)
  {G : Type} [Monoid G] (act : G → α → α) (hcomm : ∀ g x, act g (σ x) = σ (act g x))

omit [Monoid G] in
include hcomm in
/-- The images of the two elements of a pair are a pair. -/
theorem pairQuot_mk_act (g : G) {x y : α} (h : y = x ∨ y = σ x) :
    Quotient.mk (pairSetoid σ hσ) (act g x) = Quotient.mk (pairSetoid σ hσ) (act g y) := by
  rcases h with h | h
  · rw [h]
  · rw [h, hcomm, pairQuot_mk_flip]

/-- **A group acting on the pairs of an involution through maps commuting with it and composing up to it.** -/
@[instance_reducible]
def pairQuotAction (hone : ∀ x, act 1 x = x ∨ act 1 x = σ x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x) ∨ act (g * h) x = σ (act g (act h x))) :
    MulAction G (PairQuot σ hσ) where
  smul g := Quotient.map (act g) fun _ _ h => (pairQuot_eq_iff σ hσ).mp (pairQuot_mk_act σ hσ act hcomm g h)
  one_smul c := by
    induction c using Quotient.inductionOn with
    | h x =>
      show Quotient.mk (pairSetoid σ hσ) (act 1 x) = Quotient.mk (pairSetoid σ hσ) x
      rcases hone x with h | h
      · rw [h]
      · rw [h, pairQuot_mk_flip]
  mul_smul g h c := by
    induction c using Quotient.inductionOn with
    | h x =>
      show Quotient.mk (pairSetoid σ hσ) (act (g * h) x) =
        Quotient.mk (pairSetoid σ hσ) (act g (act h x))
      rcases hmul g h x with e | e
      · rw [e]
      · rw [e, pairQuot_mk_flip]

end SymPlGH.Evaluation.Ordinary
