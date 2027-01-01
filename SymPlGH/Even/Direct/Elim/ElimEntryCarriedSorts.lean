module

public import SymPlGH.Even.Direct.Route.RouteZstarSorts
public import SymPlGH.Even.Direct.Elim.ElimFrameTyping
public import SymPlGH.Even.Direct.Lifted.LiftedLeafData
public import SymPlGH.Even.Direct.TD.TDLeafBridges

/-!
# The carried entries of a compiled state at their sorts, as the gate reads them

Lemmas 13.27 and 14.37.

The gate reads a carried entry at the letter of its index in the word of its letter, the variable at its offset in an
expression whose offsets are those of the compiled state, and the member at values whose twists are the member read at
the twists of the occurrences of the compiled state at the lift one and the frames at `ν`. When every word of a letter
of an entry is that letter alone, the entries at their sorts in the compiled state are at their sorts for the gate
(`carriedSortsL_of_entSorts`). The leaves at the lifts have the twists of the occurrences at the lift one
(`right_tdLeaf`), so the members read at the leaves at the lifts and the frames of twists `ν` are such values
(`carriedSortsL_of_entSorts_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters) (X : CompressedExpansion R₀.signature)

/-- **Entries at their sorts in a compiled state are at their sorts for the gate** (Lemmas 13.27 and 14.37): the
gate expression has the offsets of the compiled state, the words of the letters of the entries are one letter, and the
twists of the values of the members are the members read at the twists of the occurrences of the compiled state at the
lift one and the frames at `ν`. -/
theorem carriedSortsL_of_entSorts {c c' : CExpr R₀.signature} {ws ws' : WordProgram}
    {es : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)} {ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H} {ν : ℕ → H}
    (hoff : CExpr.liftOffsets T X ws' c' = CExpr.liftOffsets T X ws c)
    (hone : ∀ e ∈ es, ∀ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
      decoWordAt P e.2.1.1 e.2.1.2.2 = [t'])
    (hev : ∀ m, (ev m).right = m.eval (leafTwAt T X ws c 1) ν)
    (hE : ∀ e ∈ es, ∀ (a : Fin R₀.letters) (l : H), (CExpr.liftOffsets T X ws c)[e.2.2]? = some (some a, l) →
      ∀ t' : DecoLetter, decoWordAt P e.2.1.1 e.2.1.2.2 = [t'] →
        RT.letterSort (T.lo ((st t'.2.1).1 * (e.1.eval (leafTwAt T X ws c 1) ν)⁻¹) (st t'.2.1).2) =
          RT.letterSort (T.lo l a)) :
    CarriedSortsL T hτ P st X c' ws' es ev :=
  carriedSortsL_of_lifts T hτ P st X ws' c' es ev fun e he a₀ π ho t' ht' => by
    rw [hev]
    rw [hoff] at ho
    exact hE e he a₀ π ho t' (hone e he t' ht')

omit [RT.PrincipalReaders] in
/-- **The leaves at the lifts have the twists of the occurrences at the lift one.** -/
theorem right_tdLeaf {d : ℕ} (code : RT.Perms ↪ Fin d) (ws : WordProgram) (c : CExpr R₀.signature)
    (y : List (Fin d)) (j : ℕ) :
    (tdLeaf T hτ code (outPC T X ws) c y j).right = leafTwAt T X ws c 1 j := by
  show (liftLeaf T code (outPC T X ws) c y j).2 = varTwist T ((CExpr.occLifts (outPC T X ws) 1 c).getD j none)
  rw [liftLeaf_snd]
  unfold liftLeafTwist
  rw [List.getD_eq_getElem?_getD]
  rcases h : (CExpr.occLifts (outPC T X ws) 1 c)[j]? with _ | _ | ⟨k, ρ⟩ <;> rfl

/-- **Entries at their sorts in a compiled state are at their sorts for the gate at the leaves at the lifts**
(Lemmas 13.27 and 14.37): as `carriedSortsL_of_entSorts`, the members read at the leaves at the lifts of the
compiled state and the frames of twists `ν`. -/
theorem carriedSortsL_of_entSorts_td {d : ℕ} (code : RT.Perms ↪ Fin d) {c c' : CExpr R₀.signature}
    {ws ws' : WordProgram} {es : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)} {ν : ℕ → H} (y : List (Fin d))
    (hoff : CExpr.liftOffsets T X ws' c' = CExpr.liftOffsets T X ws c)
    (hone : ∀ e ∈ es, ∀ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
      decoWordAt P e.2.1.1 e.2.1.2.2 = [t'])
    (hE : ∀ e ∈ es, ∀ (a : Fin R₀.letters) (l : H), (CExpr.liftOffsets T X ws c)[e.2.2]? = some (some a, l) →
      ∀ t' : DecoLetter, decoWordAt P e.2.1.1 e.2.1.2.2 = [t'] →
        RT.letterSort (T.lo ((st t'.2.1).1 * (e.1.eval (leafTwAt T X ws c 1) ν)⁻¹) (st t'.2.1).2) =
          RT.letterSort (T.lo l a)) :
    CarriedSortsL T hτ P st X c' ws' es fun m =>
      m.eval (tdLeaf T hτ code (outPC T X ws) c y) (tdFrames T hτ ν) :=
  carriedSortsL_of_entSorts T hτ P st X hoff hone
    (fun m => right_eval_twists T hτ (fun j => right_tdLeaf T hτ X code ws c y j)
      (fun _ => SemidirectProduct.right_inr _) m) hE

end SymPlGH.Record.Direct
