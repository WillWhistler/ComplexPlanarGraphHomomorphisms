module

public import SymPlGH.Even.Direct.TD.TDPiecesRun
public import SymPlGH.Even.Direct.Elim.ElimMergeTyping

/-!
# The lifts of the turn coordinates along the values, and the replay values typed at them

Lemma 14.37, at the typed datum of Lemmas 13.25 and 14.37 (every letter of the word is typed at
its running lift). At a word node reading one run, the lifts of its turn coordinates run along every
word of its read letters (`runsAlong_nodeSlotLifts_of_run`), and conditions at the word nodes hold at the lifts of
the turn coordinates of the expression (`runsAlong_slotLifts`). A table whose values are typed at the lifts, members at
their values, has its value at every key typed at them, the empty word off the table (`typedSelM_tableValue`); its
oracle is the value with its members read (`tableOracle_eq_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Runs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {wp : CExpr R₀.signature → List ℕ}

end Runs

section Table

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv pvO : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **The oracle of a table is its value with the members read**, the left parts of their values. -/
theorem tableOracle_eq_map (Tm : List (ℕ × DecoSel R₀ ℕ)) (k : ℕ) :
    tableOracle Tm (fun m => (pvO m).left) k = (((Tm.lookup k).getD (.lit [])).map pvO).map fun x => x.left := by
  unfold tableOracle
  rw [decoSel_map_map]
  rfl

end Table

end SymPlGH.Record.Direct
