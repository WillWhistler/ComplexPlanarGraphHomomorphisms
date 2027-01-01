module

public import SymPlGH.Even.Direct.NodeReadsFlow
public import SymPlGH.Even.Direct.Replay.ReplayElimOK

/-!
# The read layers of a node at a compatible reading

See Section 13. A read layer of a strand start reads one letter of its
port by a reader variable. At every compatible reading, not only at the readings whose read variables are the carried
positions, the read variable holds the position of the letter it reads (`readVarsAt_of_compat`), so the layer keeps its
input (`flowC_readLayer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)

variable (P : DecoProgram) (D : DecoReading R) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ))

/-- **A reader layer reads every tuple of slots in range.** -/
theorem readsLabels_isSome : ∀ (ls : List (Fin R.letters)) (y : List (Fin d)), ls.length ≤ y.length →
    (∀ k (hk : k < ls.length), slotVal y k < R.readerCount ls[k]) → ∃ ℓ, readsLabels ls y = some ℓ
  | [], _, _, _ => ⟨_, rfl⟩
  | _ :: _, [], h, _ => by simp at h
  | a :: ls, t :: y, h, hr => by
      have h0 := hr 0 (by simp)
      simp only [slotVal, List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.getElem_cons_zero] at h0
      obtain ⟨ℓ, hℓ⟩ := readsLabels_isSome ls y (by simpa using h) fun k hk => by
        have := hr (k + 1) (by simpa using hk)
        simpa [slotVal] using this
      exact ⟨((1 : R.Perms), ((1 : R.Perms), ⟨t.val, h0⟩), ℓ), by
        simp only [readsLabels, h0, ↓reduceDIte, hℓ]
        rfl⟩

end SymPlGH.Record.Direct
