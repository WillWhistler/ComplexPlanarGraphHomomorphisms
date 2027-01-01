module

public import SymPlGH.Even.Direct.Elim.ElimShared

/-!
# The typing of the far words of the strips

Lemma 14.37 (the far word of a strip written once as one node of the extra
program, each segment under the decoration of its member) with Lemma 14.37.

The node of a far segment under a decoration types as its segment under the twist of the decoration
(`typesNode_pushDecoSeg`); so the node of a far word types exactly as the selection of its segments, each under the
twist of its decoration (`typesNode_pushFar`, `typesNode_pushMarks`). Renaming the decorations of a program is reading
the twists through the renaming (`typesNode_map_renameDeco`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Nodes of extensions -/

/-- An extension keeps the nodes at old addresses. -/
theorem Ext.node' {P Q : DecoProgram} (h : Ext P Q) {i : ℕ} (hi : i < P.length) : Q.node i = P.node i := by
  obtain ⟨E, rfl⟩ := h
  unfold DecoProgram.node
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-! ## The far words -/

section Far

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H)

end Far

/-! ## Renamed decorations -/

section Rename

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H)

/-- **The typing of a node reads the twists only at the decorations of the program.** -/
theorem typesNode_congr_tw (Q : DecoProgram) {tw₁ tw₂ : ℕ → H} (h : ∀ g ∈ Q.decos, tw₁ g = tw₂ g) :
    ∀ (i : ℕ) (u : H), TypesNode T lo st tw₁ Q i u ↔ TypesNode T lo st tw₂ Q i u := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro u
    conv_lhs => rw [TypesNode]
    conv_rhs => rw [TypesNode]
    have hmem := node_mem_or_empty Q i
    cases hq : Q.node i with
    | empty => rfl
    | letter p => rfl
    | cat l r =>
        dsimp only
        by_cases hl : l < i <;> by_cases hr : r < i
        · rw [dite_eq_left hl, dite_eq_left hr, dite_eq_left hl, dite_eq_left hr, ih l hl, ih r hr]
        · rw [dite_eq_left hl, dite_eq_right hr, dite_eq_left hl, dite_eq_right hr, ih l hl]
        · rw [dite_eq_right hl, dite_eq_left hr, dite_eq_right hl, dite_eq_left hr, ih r hr]
        · rw [dite_eq_right hl, dite_eq_right hr, dite_eq_right hl, dite_eq_right hr]
    | dual j =>
        dsimp only
        by_cases hj : j < i
        · rw [dite_eq_left hj, dite_eq_left hj, ih j hj]
        · rw [dite_eq_right hj, dite_eq_right hj]
    | deco g j =>
        dsimp only
        have hg : g ∈ Q.decos := by
          rcases hmem with hm | hm
          · rw [hq] at hm
            exact mem_decos hm
          · rw [hq] at hm
            cases hm
        by_cases hj : j < i
        · rw [dite_eq_left hj, dite_eq_left hj, h g hg, ih j hj]
        · rw [dite_eq_right hj, dite_eq_right hj]

end Rename

/-! ## The compact values of the strip keys -/

section Keys

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (P extra : DecoProgram) (decoWord : ℕ → AccTerm) (sd : ℕ → ℕ × Bool × AccTerm) (keys : List ℕ)

end Keys

/-! ## Typed at a lift and at the lifts of the letters -/

section Lifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram)

/-- **The lifts of the letters of a selection follow its letters from a lift** `l`: the lift of the letter `k` is the
permutation of the letters before it times `l`. -/
def LiftsFollow (σ : DecoSel R₀ H) (ls : List H) (l : H) : Prop :=
  ∀ k < (decoSelLetters lo P σ).length, ls.getD k 1 = wordPerm T.σ ((decoSelLetters lo P σ).take k) * l

end Lifts

end SymPlGH.Record.Direct
