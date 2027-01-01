module

public import SymPlGH.Even.Direct.Route.RouteZstarLabels
public import SymPlGH.Evaluation.Odd.Record.Row.RowSlotCodes

/-!
# The labels of the gate of the carried positions combine on the domain

Lemma 14.36 (the return condition is the identity of the slot image of its accumulated word; both are slot images of
group words, homomorphisms on `Z`, so each condition is the pullback of the equality relation, preserved by
phi_kappa), Section 14.

On a preserved domain, the two codes compared by the test of a carried position (`crSlotA`, `crSlotB`) combine under
the operation (`crSlot_combine`) when the data of the test either fail its guards everywhere on the domain (both codes
are then constant) or pass them everywhere with two slots whose codes combine. The slots read on the domain at a fixed
position of the text (the image of the start of a reader variable under the value of a fixed free word at the stored
lists of the leaves) have combining codes (`LiftedLetters.slotCode_combine`), so `crSlotPositions_combine` gives the
two codes at such positions. Over all carried positions, the labels of the gate combine (`crLabel_combine`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Combine

variable {n q : ℕ} (op : Fin q → Fin q → Fin q → Fin q) (D : (Fin n → Fin q) → Prop)

/-- **A label combines on a domain**: at the combination of three points of the domain it is the combination of
their labels. -/
def LabelCombines {A : Type} (f : (Fin n → Fin q) → A) (g : A → Fin q) : Prop :=
  ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ →
    g (f fun i => op (z₁ i) (z₂ i) (z₃ i)) = op (g (f z₁)) (g (f z₂)) (g (f z₃))

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))) {d : ℕ}
  (hq : RT.slotWidth ≤ q) (h2 : 2 ≤ q)

/-- **The data of a carried position on a domain read at two positions**: everywhere on the domain the test fails its
guards, or everywhere it compares the slots `PA z` and `PB z`. -/
def CrDataAtPositions (Dz : (Fin n → Fin q) → CrData R₀ RT H d)
    (PA PB : (Fin n → Fin q) → Σ s, Fin (RT.slots s)) : Prop :=
  (∀ z, D z → crSlots T τ (Dz z) = none) ∨ ∀ z, D z → crSlots T τ (Dz z) = some (PA z, PB z)

variable {op D T τ hq}

/-- **The two codes compared by the test combine** (Lemma 14.36): constant off the guards, the codes of the two slots
on them. -/
theorem crSlot_combine (hpres : PreservesRelation op D) (malTsev : IsMalTsev op)
    {Dz : (Fin n → Fin q) → CrData R₀ RT H d} {PA PB : (Fin n → Fin q) → Σ s, Fin (RT.slots s)}
    (H : CrDataAtPositions D T τ Dz PA PB)
    (hA : LabelCombines op D PA fun x => Fin.castLE hq (RT.globalSlot x))
    (hB : LabelCombines op D PB fun x => Fin.castLE hq (RT.globalSlot x)) :
    LabelCombines op D Dz (crSlotA T τ hq h2) ∧ LabelCombines op D Dz (crSlotB T τ hq h2) := by
  have idem : ∀ x, op x x x = x := fun x => malTsev.1 x x
  rcases H with H | H
  · refine ⟨fun z₁ z₂ z₃ d₁ d₂ d₃ => ?_, fun z₁ z₂ z₃ d₁ d₂ d₃ => ?_⟩ <;>
      simp only [crSlotA, crSlotB, H _ (hpres _ _ _ d₁ d₂ d₃), H z₁ d₁, H z₂ d₂, H z₃ d₃, idem]
  · refine ⟨fun z₁ z₂ z₃ d₁ d₂ d₃ => ?_, fun z₁ z₂ z₃ d₁ d₂ d₃ => ?_⟩
    · simp only [crSlotA, H _ (hpres _ _ _ d₁ d₂ d₃), H z₁ d₁, H z₂ d₂, H z₃ d₃]
      exact hA z₁ z₂ z₃ d₁ d₂ d₃
    · simp only [crSlotB, H _ (hpres _ _ _ d₁ d₂ d₃), H z₁ d₁, H z₂ d₂, H z₃ d₃]
      exact hB z₁ z₂ z₃ d₁ d₂ d₃

end Combine

/-! ## The member as a free word, and the positions of the text -/

section Text

attribute [local instance] Classical.propDecidable

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]

omit [Fintype H] in
/-- **The list of the value of a group word in `G ⋊ H` is the value of its free word at the stored lists of the
leaves** (Section 14). -/
theorem listHom_pairValue_lift {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
    (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
    (words : List GroupWordNode) (leaf : ℕ → RT.Perms × H) (w : ℕ) :
    RT.slotSigma (pairValue hact hmul words leaf w).left * τ (pairValue hact hmul words leaf w).right =
      FreeGroup.lift (fun j => twSlotList τ (leaf j).1 (leaf j).2) (groupWordValue words FreeGroup.of w) := by
  rw [← pairValue_list hact hmul, map_groupWordValue]
  unfold liftValue
  congr 1

variable (T : LiftedLetters RT R₀.letters H) {S : CouponSignature R₀.letters} (laws : RT.Laws) {q : ℕ}
  (hq : RT.slotWidth ≤ q) (h2 : 2 ≤ q) (E : SymPlGH.Evaluation.Odd.Record.Expr S [] []) {m : ℕ}
  (sel : Fin m ↪ Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity E)) (Φ : Finset RT.sorts)
  (τ : H → Equiv.Perm (Σ s, Fin (RT.slots s)))
  (tw : Fin (Fintype.card (T.OccVar E sel)) → H) (π : Fin (Fintype.card (T.OccVar E sel)) → Equiv.Perm RT.sorts)
  (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (G : Fin (Fintype.card (T.OccVar E sel)) → Set RT.Perms)
  (hΦ : ∀ r, RT.letterSort (T.rdLetter E sel r) ∈ Φ) (words : List GroupWordNode)

end Text

end SymPlGH.Record.Direct
