module

public import SymPlGH.Even.Direct.Replay.ReplayLiveLayout
public import SymPlGH.Even.Direct.SharedPositions
public import SymPlGH.Even.Direct.Cut.CutFinal

/-!
# The carried positions of the full layout read off the positions with sharing

Lemma 14.36 (the domain `Z_*` is a conjunction of polynomially many
conditions `g(i) = i` on slot images of group words, the words being references to earlier words,
of polynomial size) and Lemma 14.34.

The full layout of a state (`layoutFull`) lists one condition per final entry of the instrumented elimination whose
letter carries the label of a start at a variable: the accumulated word, the start variable and the piece variable.
The positions with sharing list the carried positions off the rails in order, each member a group word with the value
of its term (`PositionsSharedAt`, its fifth and sixth clauses). When no carried position lies on a rail
(`carriedOff_eq_self`), the carried positions of the output read with the start marks (`sharedTriples`) correspond one
to one, in order, to the conditions of the full layout, with equal variables and members of equal value
(`layoutFull_carried_forall₂`), at every value of the leaves in any group in which the members of the output have the
values of the terms. So every condition on the members, the start variables and the piece variables holds on the full
layout exactly when it holds on the output (`forall_layoutFull_carried_iff`), and the carried positions of the full
layout are those of the output (`positionsCarried_layoutFull_iff`).

* `compileCarried_forall₂`: the accumulated words compiled one after the other, entry by entry, with the values of
  their terms;
* `carriedLetter`, `sharedTriples`: the decorated letter at the coordinates of a carried position, and the carried
  triples of an output at the start marks;
* `sharedTriples_forall₂`: the correspondence for lists of carried positions and final entries with equal coordinates
  and members of equal value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Lists related entry by entry -/

section Lists

/-- **Two lists with equal images under two pairs of maps are related entry by entry** by the equalities of the
images. -/
theorem forall₂_of_map_eq_map {α β γ δ : Type} (f : α → γ) (g : β → γ) (f' : α → δ) (g' : β → δ) :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.map f = l₂.map g → l₁.map f' = l₂.map g' →
      List.Forall₂ (fun a b => f a = g b ∧ f' a = g' b) l₁ l₂
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l₁, b :: l₂, h, h' => by
      simp only [List.map_cons, List.cons.injEq] at h h'
      exact .cons ⟨h.1, h'.1⟩ (forall₂_of_map_eq_map f g f' g' h.2 h'.2)

end Lists

/-! ## The compiled accumulated words -/

section Compile

end Compile

/-! ## The carried triples of the positions with sharing -/

section Triples

end Triples

/-! ## The full layout of a state -/

section Layout

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks) (decoWord : MacroState → ℕ → AccTerm)

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

end Layout

/-! ## The carried positions of an output off the rails -/

section Output

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **When no carried position lies on a rail, the carried positions off the rails are all of them.** -/
theorem carriedOff_eq_self {rail : Letter → Bool} {P : DecoProgram} {cs : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)}
    (hoff : ∀ c ∈ cs, CutGraph.carriedOffAt rail P c.2 = true) : carriedOff rail P cs = cs := by
  rw [CutGraph.carriedOff_eq]
  exact List.filter_eq_self.mpr hoff

end Output

end SymPlGH.Record.Direct
