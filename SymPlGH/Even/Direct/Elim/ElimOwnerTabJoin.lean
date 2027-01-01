module

public import SymPlGH.Even.Direct.Elim.ElimOwnerAnchors

/-!
# The joined ends of a table read together

Lemmas 14.34 and 14.37, at the typed datum (Lemma 14.37: at a turn the order is reversed and the change of type
inverted).

An end of a letter of a coupon is read at the left lift of the part of its word from its place on
(`endLift_coupon_at`). So two joined ends of a table are read together (`TabJoined`) when they have one port and the
parts of their words from their places have one permutation (`tabJoined_same`), or when the port is flipped and the
permutations differ by the letters of the port (`tabJoined_flip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)} {P : DecoProgram}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}

/-- **An end of a letter of a coupon is read at the left lift of the part of its word from its place on.** -/
theorem endLift_coupon_at {c : ℕ × ℕ × ℕ} {x : (ℕ × ℕ) × Bool} (hx : x.1.1 = c.2.1 ∨ x.1.1 = c.2.2) (ρ : H) :
    endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ x =
      leftLift T.σ (((ws.word (ra x.1.1)).map X.letterOf).drop x.1.2) ρ := by
  obtain ⟨l, s, t⟩ := c
  simp only at hx
  unfold endLift
  split_ifs with h
  · rw [placeLift_eq_drop, h]
    rfl
  · have hs : x.1.1 = s := hx.resolve_right h
    rw [placeLift_eq_drop, hs]
    rfl

/-- **Joined ends of one port with parts of one permutation are read together.** -/
theorem tabJoined_same {c : ℕ × ℕ × ℕ} {e e' : (ℕ × ℕ) × Bool} (he : e.1.1 = c.2.1 ∨ e.1.1 = c.2.2)
    (he' : e'.1.1 = c.2.1 ∨ e'.1.1 = c.2.2)
    (hp : endPort ra segs (.coupon c.1 c.2.1 c.2.2) e' = endPort ra segs (.coupon c.1 c.2.1 c.2.2) e)
    (hw : wordPerm T.σ (((ws.word (ra e'.1.1)).map X.letterOf).drop e'.1.2) =
      wordPerm T.σ (((ws.word (ra e.1.1)).map X.letterOf).drop e.1.2)) :
    TabJoined T X ws NT ra cutsAt P segs c e e' :=
  Or.inl ⟨hp, fun ρ => by rw [endLift_coupon_at he', endLift_coupon_at he, leftLift, leftLift, hw]⟩

/-- **Joined ends at a flipped port are read together** when the permutations of the parts of their words from their
places differ by the letters of the port. -/
theorem tabJoined_flip {c : ℕ × ℕ × ℕ} {e e' : (ℕ × ℕ) × Bool} (he : e.1.1 = c.2.1 ∨ e.1.1 = c.2.2)
    (he' : e'.1.1 = c.2.1 ∨ e'.1.1 = c.2.2)
    (h1 : (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e').1 = (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e).1)
    (h2 : (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e').2 = !(endPort ra segs (.coupon c.1 c.2.1 c.2.2) e).2)
    (hw : (wordPerm T.σ (((ws.word (ra e'.1.1)).map X.letterOf).drop e'.1.2))⁻¹ =
      (if (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e).2 then
        wordPerm T.σ (((P.word (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e).1).map Prod.fst).map X.letterOf)
      else (wordPerm T.σ
        (((P.word (endPort ra segs (.coupon c.1 c.2.1 c.2.2) e).1).map Prod.fst).map X.letterOf))⁻¹) *
        (wordPerm T.σ (((ws.word (ra e.1.1)).map X.letterOf).drop e.1.2))⁻¹) :
    TabJoined T X ws NT ra cutsAt P segs c e e' :=
  Or.inr ⟨h1, h2, fun ρ => by
    rw [endLift_coupon_at he', endLift_coupon_at he, leftLift, leftLift, hw, mul_assoc]⟩

end SymPlGH.Record.Direct
