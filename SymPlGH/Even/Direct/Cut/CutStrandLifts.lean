module

public import SymPlGH.Even.Direct.Cut.CutOwnerLifts

/-!
# The lifts of the two ends of an uncut letter of an owner

Lemma 14.23 (the position of a strand at a piece is its start variable carried along the strand,
unchanged through the continuations of Lemma 14.23), at the typed datum (Lemma 14.24).

The lift of an end of a letter of an owner recipe is the lift at which the recipe reads the letter forward
(`cutLift`): both ends of the letter give the same end read forward (`endLift_forward_flip`). So the two ends of a
letter carry one lift and one letter (`cutLift_aPartner`), and the lifts at the ends pass across every uncut letter
(`hletter_cutLift`: the hypothesis `hletter` of `endPuts_ends`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Forward

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

/-- **The two ends of a letter of a recipe give one end read forward**, and so one lift. -/
theorem endLift_forward_flip : ∀ (r : Recipe) (ρ : H) (x : ℕ × ℕ) (b : Bool),
    endLift T X ws NT ra cutsAt r ρ (x, if endDual r (x, !b) then b else !b) =
      endLift T X ws NT ra cutsAt r ρ (x, if endDual r (x, b) then !b else b)
  | .coupon _ _ _, _, _, _ => rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, b => by cases b <;> rfl
  | .cap _, _, _, b => by cases b <;> rfl
  | .comp f g, ρ, x, b => by
      by_cases hx : x.1 ∈ f.addresses
      · simp only [endDual, endLift, hx, ↓reduceIte]
        exact endLift_forward_flip f ρ x b
      · simp only [endDual, endLift, hx, ↓reduceIte]
        exact endLift_forward_flip g ρ x b
  | .tensor f g, ρ, x, b => by
      by_cases hx : x.1 ∈ f.addresses
      · simp only [endDual, endLift, hx, ↓reduceIte]
        exact endLift_forward_flip f _ x b
      · simp only [endDual, endLift, hx, ↓reduceIte]
        exact endLift_forward_flip g ρ x b

end Forward

namespace CutGraph

section Letters

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (rail : Letter → Bool) (p : MacroState) {RT : RecordDatum L} {H : Type} [Group H]
  (TL : LiftedLetters RT R.letters H) (ρ : ℕ → H) (lt : ℕ → ℕ → ℕ → H)

/-- **The two ends of a letter of an owner carry one lift.** -/
theorem cutLift_aPartner (x : ℕ × ℕ) (b : Bool) :
    cutLift X NT Dd p TL ρ lt (.own x (!b)) = cutLift X NT Dd p TL ρ lt (.own x b) := by
  rcases h : ownerOf p x.1 with _ | ⟨v, r⟩
  · simp only [cutLift, h]
  · simp only [cutLift, h, Bool.not_not]
    exact endLift_forward_flip TL X (Dd.words p) NT (Dd.raOf p) (Dd.cutsAt p) r (ρ v) x b

/-- **The lifts at the ends pass across every uncut letter** (Lemma 14.23; the hypothesis `hletter` of `endPuts_ends`):
the two ends of a letter of an owner carry one lift and one letter. -/
theorem hletter_cutLift :
    ∀ e ∈ endsOf (fun _ => false) p, ∀ e', aPartner listOne tsrc rail p e = some e' →
      RT.letterSort (TL.lo (cutLift X NT Dd p TL ρ lt e') (X.letterOf (endLetter Dd p e').1)) =
        RT.letterSort (TL.lo (cutLift X NT Dd p TL ρ lt e) (X.letterOf (endLetter Dd p e).1)) := by
  intro e _ e' h
  cases e with
  | own x b =>
      rcases ho : ownerOf p x.1 with _ | ⟨v, r⟩
      · simp [aPartner, ho] at h
      · simp only [aPartner, ho] at h
        split_ifs at h with hc
        all_goals first
          | exact Option.noConfusion h
          | (have h' := Option.some.inj h
             subst h'
             rw [cutLift_aPartner X NT Dd p TL ρ lt x b]
             all_goals rfl)
  | term _ _ _ => simp [aPartner] at h

end Letters

end CutGraph

end SymPlGH.Record.Direct
