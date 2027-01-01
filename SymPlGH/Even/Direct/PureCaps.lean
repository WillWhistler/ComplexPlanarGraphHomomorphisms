module

public import SymPlGH.Even.Direct.Replay.ReplayCircleCuts

/-!
# The pure caps of a recipe

Lemmas 14.36 and 14.37 (the genuine cap of a
word of rails reads no slot, the cap of every other word is read).

A word is pure (`PureWord`) when its letters are all rails or all off the rails: a word off the rails, a word of rails,
a word of at most one letter, and the dual of a pure word are pure. Every cap address of a recipe has a property
(`Expr.CapsIn`) when the property holds at every address of `Expr.capAddrs` (`Expr.capsIn_iff`). A recipe has pure caps
(`Expr.PureCaps`) when the word at every cap address is pure; appending words to the program keeps the pure caps of a
recipe read inside it (`Expr.PureCaps.append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## Pure words -/

/-- **A word of rails or a word off the rails** (Lemmas 14.36 and 14.37). -/
def PureWord (rail : Letter → Bool) (w : Word) : Prop :=
  (∀ a ∈ w, rail a = true) ∨ ∀ a ∈ w, rail a = false

variable {rail : Letter → Bool}

/-- A word off the rails is pure. -/
theorem pureWord_of_off {w : Word} (h : ∀ a ∈ w, rail a = false) : PureWord rail w :=
  Or.inr h

/-- **A word of at most one letter is pure.** -/
theorem pureWord_of_length_le_one {w : Word} (h : w.length ≤ 1) : PureWord rail w := by
  match w, h with
  | [], _ => exact Or.inr fun a ha => absurd ha List.not_mem_nil
  | [a], _ =>
      cases ha : rail a
      · exact Or.inr fun b hb => by rw [List.mem_singleton.mp hb, ha]
      · exact Or.inl fun b hb => by rw [List.mem_singleton.mp hb, ha]

/-- **The dual of a pure word is pure** when a letter and its dual are rails together. -/
theorem PureWord.dualWord (hdual : ∀ a, rail (dualLetter a) = rail a) {w : Word} (h : PureWord rail w) :
    PureWord rail (WordNode.dualWord w) := by
  have key : ∀ b : Bool, (∀ a ∈ w, rail a = b) → ∀ a ∈ WordNode.dualWord w, rail a = b := by
    intro b hb a ha
    simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    rw [hdual]
    exact hb c hc
  rcases h with h | h
  · exact Or.inl (key true h)
  · exact Or.inr (key false h)

/-! ## Pure caps -/

namespace Expr

/-- **Every cap address of a recipe has the property `P`.** -/
def CapsIn (P : ℕ → Prop) : SymPlGH.Record.Direct.Expr → Prop
  | .coupon _ _ _ => True
  | .identity _ => True
  | .cup _ => True
  | .cap w => P w
  | .comp f g => CapsIn P f ∧ CapsIn P g
  | .tensor f g => CapsIn P f ∧ CapsIn P g

/-- A recipe has its caps in `P` exactly when every cap address satisfies `P`. -/
theorem capsIn_iff {P : ℕ → Prop} : ∀ r : SymPlGH.Record.Direct.Expr, r.CapsIn P ↔ ∀ w ∈ capAddrs r, P w
  | .coupon _ _ _ => by simp [CapsIn, capAddrs]
  | .identity _ => by simp [CapsIn, capAddrs]
  | .cup _ => by simp [CapsIn, capAddrs]
  | .cap w => by simp [CapsIn, capAddrs]
  | .comp f g => by
      simp only [CapsIn, capAddrs, List.mem_append, capsIn_iff f, capsIn_iff g]
      exact ⟨fun h w hw => hw.elim (h.1 w) (h.2 w), fun h => ⟨fun w hw => h w (Or.inl hw), fun w hw => h w (Or.inr hw)⟩⟩
  | .tensor f g => by
      simp only [CapsIn, capAddrs, List.mem_append, capsIn_iff f, capsIn_iff g]
      exact ⟨fun h w hw => hw.elim (h.1 w) (h.2 w), fun h => ⟨fun w hw => h w (Or.inl hw), fun w hw => h w (Or.inr hw)⟩⟩

/-- Caps in `P` are caps in any weaker predicate. -/
theorem CapsIn.mono {P Q : ℕ → Prop} (hPQ : ∀ w, P w → Q w) {r : SymPlGH.Record.Direct.Expr} (h : r.CapsIn P) :
    r.CapsIn Q :=
  (capsIn_iff r).mpr fun w hw => hPQ w ((capsIn_iff r).mp h w hw)

/-- **The caps of a recipe are pure** (Lemmas 14.36 and 14.37): the word at every cap address is a word of rails or a
word off the rails. -/
def PureCaps (ws : WordProgram) (rail : Letter → Bool) (r : SymPlGH.Record.Direct.Expr) : Prop :=
  r.CapsIn fun w => PureWord rail (ws.word w)

/-- A recipe has pure caps exactly when every cap word is pure. -/
theorem pureCaps_iff {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr} :
    r.PureCaps ws rail ↔ ∀ w ∈ capAddrs r, PureWord rail (ws.word w) :=
  capsIn_iff r

/-- **Appending words to the program keeps the pure caps of a recipe read inside it.** -/
theorem PureCaps.append {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr} (h : r.PureCaps ws rail)
    (hin : r.Within ws.length) (more : WordProgram) : r.PureCaps (ws ++ more) rail := by
  refine pureCaps_iff.mpr fun w hw => ?_
  rw [WordProgram.word_append ws more (addresses_lt r hin w (capAddrs_sub r w hw))]
  exact pureCaps_iff.mp h w hw

end Expr

end SymPlGH.Record.Direct
