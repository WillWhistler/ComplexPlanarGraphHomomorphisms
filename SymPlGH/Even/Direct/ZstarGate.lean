module

public import SymPlGH.Even.Direct.SharedCarriedLayout
public import SymPlGH.Even.Direct.TD.TDKappaP
public import SymPlGH.Even.Direct.LabelledTextLifts

/-!
# The carried positions at the lifts read off the positions with sharing

Lemma 14.34 (the domain `Z_*` is a conjunction of polynomially many
conditions `g(i) = i` on slot images of group words, and has a witness function), read at the typed
datum (Section 14: each leaf acting as its list `α_g A_t` on the disjoint union of the slots).

A carried triple `(m, s, i)` holds at the lifts (`CarriedAt`) when the variables `s` and `i` are reader variables, read
at the tuple by the readers of their kinds at the lifts, and the value of the group word `m` at the lifts carries the
global slot of the start to that of the piece. From the offsets of the variables the condition is a test
(`carriedLiftTest`, `carriedLiftTest_iff`): the kind at the lifts of a reader variable is the reader of the typed letter
of its letter at its offset (`offsetReader`, `kind_eq_offsetKind`). The carried positions of the full layout hold at
the lifts exactly when every carried triple of the positions with sharing at the start marks, inside the bound of the
variables, holds at the value of its member at the lifts (`forall_layoutFull_carriedAt_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The condition of a carried triple at the lifts -/

section Test

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)

variable {d : ℕ}

/-- **A carried triple at the lifts** (Lemma 14.34 at the typed datum, Section 14): the variables `s` and `i` are
reader variables, read at the tuple `y` by the readers `xs` and `xp` of their kinds, and the value `v` on the global
slots carries the principal global slot of the start to that of the piece. -/
def CarriedAt (kind : ℕ → LabShape RT.letters) (ps : List ℕ) (y : List (Fin d))
    (v : Equiv.Perm (Σ s, Fin (RT.slots s))) (s i : ℕ) : Prop :=
  ∃ (xs xp : Fin RT.letters) (is : Fin (RT.readerCount xs)) (ip : Fin (RT.readerCount xp)),
    kind (ps.getD s 0) = .reader xs ∧ (y[s]?).map Fin.val = some is.val ∧
    kind (ps.getD i 0) = .reader xp ∧ (y[i]?).map Fin.val = some ip.val ∧
    (⟨RT.letterSort xp, RT.readerSlot xp ip⟩ : Σ s, Fin (RT.slots s)) =
      v ⟨RT.letterSort xs, RT.readerSlot xs is⟩

/-- **The kinds at the lifts of the variables are those of their offsets** (`liftKinds_vars`,
`liftVarKinds_eq_offsets`): at the coordinate of every variable of a compressed expression with an expansion. -/
theorem kind_eq_offsetKind (X : CompressedExpansion R₀.signature) (ws : WordProgram) {c : CExpr R₀.signature}
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps)) :
    ∀ j < (CExpr.liftOffsets T X ws c).length,
      (fun p => (T.liftKinds 1 E.2.2).getD p .unit) (ps.getD j 0) =
        offsetKind T 1 ((CExpr.liftOffsets T X ws c).getD j (none, 1)) := by
  intro j hj
  have hk := liftKinds_vars T X ws c 1 hE
  rw [liftVarKinds_eq_offsets] at hk
  have hj' : j < ((CExpr.liftOffsets T X ws c).map (offsetKind T 1)).length := by rw [List.length_map]; exact hj
  obtain ⟨p, hp, hkp⟩ := forall₂_getElem? hk.flip (List.getElem?_eq_getElem hj')
  have hps : ps.getD j 0 = p := by rw [List.getD_eq_getElem?_getD, hp, Option.getD_some]
  simp only [hps, List.getD_eq_getElem?_getD, hkp, Option.getD_some, List.getElem_map]
  rw [List.getElem?_eq_getElem hj]
  rfl

end Test

/-! ## The carried positions of the full layout at the lifts -/

section Layout

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks) (decoWord : MacroState → ℕ → AccTerm)
  {RT : RecordDatum L} {H : Type} {d : ℕ}

end Layout

end SymPlGH.Record.Direct
