module

public import SymPlGH.Even.Direct.PositionsShort
public import SymPlGH.Even.Direct.TerminalValues

/-!
# The short forms of the members before the elimination: walks

Lemma 14.34. A member computed before the
elimination has a structural short form (`ShortForm`): a term `U` free of frames, equal to the member up to its frames,
the frames of the member being exactly those of `ε` (Lemma 14.34). The value of an end of an owner is carried along
a walk from the anchor of its strand, every step multiplying on the left by a factor free of frames (`walkVal`), so it
is short within the factors of its steps (`shortForm_walkVal`). A shortest walk to an end visits distinct states, since
the walk is determined by its state (`pairSeq_add`), so its length is below the number of states it can reach
(`find_lt_length`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Shortest walks -/

section Walk

variable {α : Type} (P : Bool → α → Option α)

end Walk

/-! ## Structural short forms -/

section Form

/-- **A structural short form of a term within `S`**: a term `U` free of frames and at most one frame `ε`, equal to
the term at every assignment in every group, the frames of the term being exactly that of `ε`. -/
def ShortForm (S : ℕ) (m : AccTerm) : Prop :=
  ∃ (U : AccTerm) (ε : Option ℕ), AccTerm.frames U = [] ∧
    (∀ {G : Type} [Group G] (leaf fr : ℕ → G), m.eval leaf fr = U.eval leaf fr * ε.elim 1 fr) ∧ U.size ≤ S ∧
    AccTerm.frames m = ε.toList

/-- **A term free of frames with a short form within `S`**, equal to it at every assignment in every group. -/
def FreeForm (S : ℕ) (m : AccTerm) : Prop :=
  AccTerm.frames m = [] ∧ ∃ F : AccTerm, AccTerm.frames F = [] ∧
    (∀ {G : Type} [Group G] (leaf fr : ℕ → G), m.eval leaf fr = F.eval leaf fr) ∧ F.size ≤ S

/-- Short forms hold for every larger bound. -/
theorem ShortForm.mono {S S' : ℕ} {m : AccTerm} (h : ShortForm S m) (hS : S ≤ S') : ShortForm S' m := by
  obtain ⟨U, ε, h1, h2, h3, h4⟩ := h
  exact ⟨U, ε, h1, h2, by omega, h4⟩

/-- Free forms hold for every larger bound. -/
theorem FreeForm.mono {S S' : ℕ} {m : AccTerm} (h : FreeForm S m) (hS : S ≤ S') : FreeForm S' m := by
  obtain ⟨h0, F, h1, h2, h3⟩ := h
  exact ⟨h0, F, h1, h2, by omega⟩

/-- The inverse of a free form is a free form. -/
theorem FreeForm.inv {S : ℕ} {m : AccTerm} (h : FreeForm S m) : FreeForm (S + 1) (.inv m) := by
  obtain ⟨h0, F, h1, h2, h3⟩ := h
  exact ⟨by simp [AccTerm.frames, h0], .inv F, by simp [AccTerm.frames, h1], fun leaf fr => by
    simp [AccTerm.eval, h2 leaf fr], by simp only [AccTerm.size]; omega⟩

/-- The product of free forms is a free form. -/
theorem FreeForm.mul {S S' : ℕ} {a b : AccTerm} (ha : FreeForm S a) (hb : FreeForm S' b) :
    FreeForm (S + S' + 1) (.mul a b) := by
  obtain ⟨a0, A, a1, a2, a3⟩ := ha
  obtain ⟨b0, B, b1, b2, b3⟩ := hb
  exact ⟨by simp [AccTerm.frames, a0, b0], .mul A B, by simp [AccTerm.frames, a1, b1], fun leaf fr => by
    simp [AccTerm.eval, a2 leaf fr, b2 leaf fr], by simp only [AccTerm.size]; omega⟩

/-- **Left multiplication of a structural short form by a term free of frames.** -/
theorem ShortForm.mul {S d : ℕ} {Q m : AccTerm} (hQ : FreeForm d Q) (hm : ShortForm S m) :
    ShortForm (S + d + 1) (.mul Q m) := by
  obtain ⟨q0, F, q1, q2, q3⟩ := hQ
  obtain ⟨U, ε, h1, h2, h3, h4⟩ := hm
  refine ⟨.mul F U, ε, by simp [AccTerm.frames, q1, h1], fun leaf fr => ?_, by simp only [AccTerm.size]; omega,
    by simp [AccTerm.frames, q0, h4]⟩
  simp only [AccTerm.eval, q2 leaf fr, h2 leaf fr, mul_assoc]

end Form

end SymPlGH.Record.Direct
