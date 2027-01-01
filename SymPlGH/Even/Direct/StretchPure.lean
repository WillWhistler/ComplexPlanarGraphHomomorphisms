module

public import SymPlGH.Even.Direct.TD.TDOracleMerge

/-!
# Pure stretches are single blocks

Lemmas 14.34, 14.36 and 14.37 (the rails are
summed letters, never selected at a block; a reader puts the rail letters back at their places).

A stretch of a decorated word is pure (`StretchPure`) when its letters are all on the rails or all off them, and a
piece of a key is pure (`PiecePure`) when it is an explicit word or a pure stretch. A pure stretch is a single block
(`railBlocks_of_pure`): the block of its common flag at its first place, its length, and no letter off the rails before
it; so it has at most one block (`length_railBlocks_le_one`), and the term of a pure piece is the term of that one
block (`pieceTerm_of_pure`). A stretch of at most one letter is pure (`stretchPure_of_length_le_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Pure stretches -/

section Stretch

/-- **A pure stretch** of the word `W` between the places `s` and `e`: its letters all on the rails or all off them. -/
def StretchPure (rail : Letter → Bool) (W : DecoWord) (s e : ℕ) : Prop :=
  ∃ f, ∀ t ∈ (W.drop s).take (e - s), rail t.1 = f

/-- **A pure stretch is one block** (Lemmas 14.36 and 14.37): the block of its common flag at its first place, of
its length,
with no letter off the rails before it; no block when the stretch is empty. -/
theorem railBlocks_of_pure (rail : Letter → Bool) (W : DecoWord) (s e : ℕ) {f : Bool}
    (h : ∀ t ∈ (W.drop s).take (e - s), rail t.1 = f) :
    railBlocks rail W s e =
      if (W.drop s).take (e - s) = [] then [] else [(f, s, ((W.drop s).take (e - s)).length, 0)] := by
  unfold railBlocks
  split
  · rename_i he
    rw [he]
    rfl
  · rename_i he
    have hc : ∀ x ∈ ((W.drop s).take (e - s)).map (fun t => rail t.1), x = f := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact h t ht
    rw [flagRuns_const f _ (by simpa using he) hc]
    simp [placeRuns]

/-- **A stretch of at most one letter is pure.** -/
theorem stretchPure_of_length_le_one (rail : Letter → Bool) (W : DecoWord) (s e : ℕ)
    (h : ((W.drop s).take (e - s)).length ≤ 1) : StretchPure rail W s e := by
  match hW : (W.drop s).take (e - s), h with
  | [], _ => exact ⟨false, by simp [hW]⟩
  | [t], _ => exact ⟨rail t.1, by simp [hW]⟩

end Stretch

/-! ## Pure pieces -/

section Pieces

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **A pure piece** of a key over a decorated program: an explicit word, or a pure stretch of the word of its node in
its orientation. -/
def PiecePure (P : DecoProgram) (rail : Letter → Bool) : KeyPiece R₀ → Prop
  | .inl _ => True
  | .inr (w, b, s, e, _) => StretchPure rail (decoWordAt P w b) s e

variable {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G)

/-- **The term of a pure stretch piece is the term of its one block** (Lemmas 14.36 and 14.37): the stretch read
from its node
under the unit when it is on the rails, from the reference of its part from the first letter of the part otherwise;
the empty word when the stretch is empty. -/
theorem pieceTerm_of_pure (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) {w : ℕ} {b : Bool} {s e : ℕ} {p : Option ℕ}
    {f : Bool} (h : ∀ t ∈ ((decoWordAt P w b).drop s).take (e - s), rail t.1 = f) :
    pieceTerm P dv rail τ (.inr (w, b, s, e, p)) =
      if ((decoWordAt P w b).drop s).take (e - s) = [] then catTerms []
      else catTerms [blockTerm P dv τ w b p (f, s, (((decoWordAt P w b).drop s).take (e - s)).length, 0)] := by
  simp only [pieceTerm]
  rw [railBlocks_of_pure rail _ s e h]
  split <;> rfl

end Pieces

end SymPlGH.Record.Direct
