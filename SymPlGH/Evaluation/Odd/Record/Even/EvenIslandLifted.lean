module

public import SymPlGH.Even.Direct.Typed.TypedCoreNodes
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandHook
public import SymPlGH.Evaluation.Odd.Record.RowsUntwisted
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted

/-!
# The island cores at the lifts of the letters

Lemma 14.37 (the core of an island owner read as one block by the probe
evaluator and the read-off), Lemmas 13.25, 14.24 and 14.37.

The evaluator at the lifts reaches the core `J` of an island owner as the second arm of the owner's composite, at a
right lift `ρ`, the label `1` and the twist `1`. The core is untwisted, so its row at the lifts is the row of the typed
datum of the typed image of its expansion (`WordLines.fullRowOfL_typedImage`), and the typed node of the core at `ρ`
(`typedCExpr`) expands to that typed image (`expandVars_typedCExpr`). The hook at the lifts is the hook of the probe
evaluator at the typed datum on the typed node, the selected words read at their left lifts (`islandHL`); it represents
the row at the lifts of the core (`islandHL_rep`).

The typed node has the word nodes, the oracle turns and the coordinates of the labels fixed at the word nodes of the
core (`nWord_typedCExpr`, `oracleTurns_typedCExpr`, `oracleFits_typedCExpr`, `wordCoords_typedCExpr`, and over the
expansions with unread rail caps `wordCoords_typedCExprAt`), and the typed labels have the code of the labels
(`agrees_typedLabel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr OExpr WordProgram Letter Word dualLetter datumCup datumCap datumExpansion
  datumExpansionAt datumExpansionAt_noRail typedCExpr typedProgram typedWordAt expandVars_typedCExpr
  expandVars_typedCExprAt)
open SymPlGH SymPlGH.NativeOwner

/-! ## The word nodes, the oracle and the labels of the typed nodes -/

section Transfer

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : WordProgram) (outP : CExpr R₀.signature → H)

omit [Fintype H] in
/-- **The typed labels agree with a tuple where the labels do** (the typed labels have the code of the labels). -/
theorem agrees_typedLabel {d : ℕ} (code : R.Perms ↪ Fin d) (readers : Fin R₀.letters → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (hrL : ∀ a, readers a ≤ d)
    (hr : ∀ a, R.readerCount a ≤ d) (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v)
    (hU : Expr.Untwisted T.σ e) (ℓ : Expr.Labels R.Perms readers e) (ps : List ℕ) (y : List (Fin d)) :
    Agrees code hr (LiftedLetters.typedImage I ρ e hU) (LiftedLetters.typedLabel I readers hreaders ρ e hU ℓ) ps y ↔
      Agrees code hrL e ℓ ps y := by
  unfold Agrees
  rw [SymPlGH.Record.Direct.encode_typedLabel I code readers hreaders hrL hr ρ e hU ℓ]

variable {lo' : Letter → Fin R.letters} {tl : Letter → H → Letter} {hd₀ : ∀ a, lo (dualLetter a) = R₀.dual (lo a)}
  {hd : ∀ a, lo' (dualLetter a) = R.dual (lo' a)}
  {table : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo) (v.map lo))}
  {table' : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo') (v.map lo'))}

end Transfer

/-! ## The hook at the lifts -/

section Hook

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] [Fintype H] {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters}
  {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}

end Hook

end SymPlGH.Evaluation.Odd.Record
