module

public import SymPlGH.Even.Direct.Cut.CutInputLifts
public import SymPlGH.Even.Direct.Elim.ElimOwnerWalk

/-!
# The ends of the owners typed by the strands of their recipes

Lemmas 14.23 and 14.34, at the typed datum (Lemmas 14.24 and 14.37).

The lift of an end of a letter of an owner recipe is the lift at which the recipe reads the letter forward: the lift of
the end, or of the other end of the letter at an end reading it dualized (`cutLift`); the lift of an end of a coupon
node is given. An end of an owner typed in its recipe (`EndTyped`: the port of its one-letter piece typed at its lift
times its value) is typed by a solution of the cut graph whose value at the end is the start of the letter of the piece
with the value times the decorations of the letter (`endPuts_of_endTyped`): the port is typed exactly when its letter is
put at its lift (`typesPort_iff_putsAtLift`), and the letter of a piece read dualized is put at the lift after it
exactly when the letter is put at the lift before it (`sort_dual_shift`). So the typing of the owners along the strands
of their recipes (`endTyped_owner`) gives the hypothesis `hends` of `inputPuts_of_ends` at the ends of the owners.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section OwnerLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState)
  {RT : RecordDatum L} {H : Type} [Group H] (TL : LiftedLetters RT R.letters H)

/-- **The lift of an end of the cut graph** (Lemma 14.24): at an end of a letter of an owner recipe the lift at
which the recipe, read at the right lift `ρ` of the vertex of the owner, reads the letter forward: the lift of the
end, or of the other end of the letter at an end reading it dualized; at the end of a coupon node the given lift `lt`
of its port position. -/
def cutLift (ρ : ℕ → H) (lt : ℕ → ℕ → ℕ → H) : CEnd → H
  | .own x b =>
      match ownerOf p x.1 with
      | some (v, r) =>
          endLift TL X (Dd.words p) NT (Dd.raOf p) (Dd.cutsAt p) r (ρ v) (x, if endDual r (x, b) then !b else b)
      | none => 1
  | .term v k i => lt v k i

variable {X NT Dd p TL} {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}

/-- **A dual letter at the lift after the letter has the sort of the letter** (Lemma 14.24). -/
theorem sort_dual_shift (hlo : ∀ x l, loT (tl x l) = TL.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (a : Letter) (l : H) :
    RT.letterSort (TL.lo (TL.σ (X.letterOf a) * l) (X.letterOf (dualLetter a))) =
      RT.letterSort (TL.lo l (X.letterOf a)) := by
  rw [← hlo, hdual, hsd, hlo]

/-- **An end of an owner typed in its recipe is typed by a solution of the cut graph** (Lemmas 14.23 and 14.37):
the port of the one-letter piece of the end typed at the lift of the end times a value, the solution at the end has
the start of the letter of the piece and the value times the decorations of that letter, the letter of the piece being
the letter of the program at the end, dualized at an end reading it dualized. -/
theorem endPuts_of_endTyped [Fintype H]
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    (st : ℕ × ℕ → H × Fin R.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
    (ρ : ℕ → H) (lt : ℕ → ℕ → ℕ → H) {x : ℕ × ℕ} {b : Bool} {vi : ℕ} {r : Recipe}
    (hown : ownerOf p x.1 = some (vi, r)) (hm : x.1 ∈ r.addresses)
    (hx : x.2 < ((Dd.words p).word (Dd.raOf p x.1)).length) (val : H) (v : CEnd → CutValG H)
    (hT : EndTyped TL X (Dd.words p) NT (Dd.raOf p) (Dd.cutsAt p) st tw P segs r (ρ vi) val (x, b))
    (hone : 0 < (decoWordAt P (endPort (Dd.raOf p) segs r (x, b)).1 (endPort (Dd.raOf p) segs r (x, b)).2).length)
    (hlab : (v (.own x b)).2.1 = ((decoWordAt P (endPort (Dd.raOf p) segs r (x, b)).1
      (endPort (Dd.raOf p) segs r (x, b)).2).getD 0 ((0, false), (0, 0), [])).2.1)
    (hval : (v (.own x b)).2.2 = val * ((((decoWordAt P (endPort (Dd.raOf p) segs r (x, b)).1
      (endPort (Dd.raOf p) segs r (x, b)).2).getD 0 ((0, false), (0, 0), [])).2.2.map tw).prod))
    (hlet : X.letterOf ((decoWordAt P (endPort (Dd.raOf p) segs r (x, b)).1
      (endPort (Dd.raOf p) segs r (x, b)).2).getD 0 ((0, false), (0, 0), [])).1 =
        X.letterOf (if endDual r (x, b) then dualLetter (endLetter Dd p (.own x b)).1
          else (endLetter Dd p (.own x b)).1))
    (hσ : TL.σ (X.letterOf ((Dd.words p).word (Dd.raOf p x.1))[x.2]) =
      TL.σ (X.letterOf (endLetter Dd p (.own x b)).1)) :
    EndPuts X Dd p TL st (cutLift X NT Dd p TL ρ lt) v (.own x b) := by
  have h := (typesPort_iff_putsAtLift (tl := tl) (loT := loT) st tw hsortR hlo hdual hsd hmate P
    (endPort (Dd.raOf p) segs r (x, b)).1 (endPort (Dd.raOf p) segs r (x, b)).2
    (endLift TL X (Dd.words p) NT (Dd.raOf p) (Dd.cutsAt p) r (ρ vi) (x, b)) val).mp hT 0 hone
  have hg : (decoWordAt P (endPort (Dd.raOf p) segs r (x, b)).1 (endPort (Dd.raOf p) segs r (x, b)).2)[0] =
      (decoWordAt P (endPort (Dd.raOf p) segs r (x, b)).1 (endPort (Dd.raOf p) segs r (x, b)).2).getD 0
        ((0, false), (0, 0), []) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hone]
    rfl
  simp only [hg, List.take_zero, List.map_nil] at h
  have hw1 : wordPerm TL.σ ([] : List (Fin R.letters)) = 1 := rfl
  unfold PutsAtLift at h
  rw [hw1, one_mul, ← hval, ← hlab] at h
  unfold EndPuts
  rw [h]
  simp only [cutLift, hown]
  cases hd : endDual r (x, b)
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hlet ⊢
    rw [hlet]
  · simp only [hd, ↓reduceIte] at hlet ⊢
    have hnd : endDual r (x, !b) = false := by
      rcases endDual_not_both r x with h1 | h1
      · cases b
        · exact h1
        · rw [hd] at h1; cases h1
      · cases b
        · rw [hd] at h1; cases h1
        · exact h1
    rw [endLift_letter_dual TL hmate r (ρ vi) x b hm hx hd hnd, hσ, hlet]
    exact sort_dual_shift hlo hdual hsd _ _

end OwnerLifts

end CutGraph

end SymPlGH.Record.Direct
