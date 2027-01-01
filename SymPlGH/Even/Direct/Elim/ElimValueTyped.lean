module

public import SymPlGH.Even.Direct.Elim.ElimValueFollow
public import SymPlGH.Even.Direct.Elim.ElimTypingClose
public import SymPlGH.Even.Direct.Route.RouteTDKappa

/-!
# The typed values of the elimination at an expression with its ports moved

Lemmas 13.25 and 14.37, on the instrumented elimination of Lemma 14.37.

A value typed at the lifts of its letters with references of letters typed at their ports is typed as a term with
members at the lifts (`typedSelM_of_typedSelLM`). Moving the ports of an expression to ports carrying the same words
keeps the offsets of its variables (`liftOffsets_mapAddr`), hence the start readers of the labels
(`routeStart_mapAddr`), and the lifts of its turn coordinates. So the values of a state typed at the lifts of the
turn coordinates of their word nodes are typed at those of the expression with its ports moved, every value off the
listed keys being the empty word (`typedSelM_valueW_moved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct.KeyRuns
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The offsets and the start readers at moved ports -/

section Starts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) {ws ws' : WordProgram}
  {f : ℕ × Bool → ℕ × Bool}

/-- **Moving the ports to ports carrying the same words keeps the offsets of the variables.** -/
theorem liftOffsets_mapAddr : ∀ c : CExpr R₀.signature, c.PortsMoved ws ws' f →
    CExpr.liftOffsets T X ws' (c.mapAddr f) = CExpr.liftOffsets T X ws c
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .comp g h, hc => by
      simp only [CExpr.mapAddr, CExpr.liftOffsets, liftOffsets_mapAddr g hc.1, liftOffsets_mapAddr h hc.2]
  | .tensor g h, hc => by
      simp only [CExpr.mapAddr, CExpr.liftOffsets, liftOffsets_mapAddr g hc.1, liftOffsets_mapAddr h hc.2,
        outLettersC_mapAddr X h hc.2]

/-- **Moving the ports to ports carrying the same words keeps the start readers of the labels.** -/
theorem routeStart_mapAddr (c : CExpr R₀.signature) (hc : c.PortsMoved ws ws' f) (mk : StartMarks)
    (a₀ : ℕ × ℕ → Fin R₀.letters) : routeStart T X ws' (c.mapAddr f) mk a₀ = routeStart T X ws c mk a₀ := by
  funext lab
  unfold routeStart
  rw [liftOffsets_mapAddr T X c hc]

/-- **The start readers of the labels read only the first component of the start marks.** -/
theorem routeStart_marks_fst (c : CExpr R₀.signature) {mk mk' : StartMarks} (h : mk.1 = mk'.1)
    (a₀ : ℕ × ℕ → Fin R₀.letters) : routeStart T X ws c mk a₀ = routeStart T X ws c mk' a₀ := by
  funext lab
  unfold routeStart
  rw [h]

end Starts

/-! ## The typed values at moved ports -/

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {f : ℕ × Bool → ℕ × Bool} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {st : ℕ × ℕ → H × Fin R₀.letters} {P : DecoProgram}

omit [Fintype H] in
/-- **A value typed at the lifts of its letters is typed as a term with members at the lifts.** -/
theorem typedSelM_of_typedSelLM (lo : Letter → Fin R₀.letters) :
    ∀ (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls : List H),
      TypedSelLM hτ st pv P (lo := lo) σ ls → TypedSelM hτ pv lo P st σ ls
  | .lit _, _, _ => trivial
  | .ref _ _ _, _, h => fun _ => h
  | .cat x y, ls, h => ⟨typedSelM_of_typedSelLM lo x ls h.1, typedSelM_of_typedSelLM lo y _ h.2⟩
  | .dupRef _ _ _ _, _, _ => trivial

omit [Fintype H] in
/-- **The values of a state typed at the lifts of the turn coordinates of their word nodes are typed at those of the
expression with its ports moved** to ports of a second program carrying the same words Lemma 14.37, every
key off the listed ones carrying the empty word, for turn coordinates read off the words of the nodes. -/
theorem typedSelM_valueW_moved (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (W : NodeW R₀)
    (wp wp' : CExpr R₀.signature → List ℕ)
    (hwp : ∀ e : CExpr R₀.signature, e.PortsMoved ws ws' f → wp' (e.mapAddr f) = wp e)
    (hc : W.1.PortsMoved ws ws' f) (ρ : H)
    (h : ∀ t ∈ W.2.2.1, TypedSelLM hτ st pv P (lo := X.letterOf) (t.2.map ev) (slotLift T X ws wp W ρ t.1)) :
    ∀ off, TypedSelM hτ pv X.letterOf P st ((valueW W off).map ev)
      ((slotLiftsC T X ws' wp' (EvenProg.outPC T X ws') ρ (W.1.mapAddr f)).getD off []) := by
  intro off
  rw [slotLiftsC_mapAddr T X wp wp' hwp ρ W.1 hc]
  unfold valueW
  rcases hk : W.2.2.1.lookup off with _ | σ
  · trivial
  · exact typedSelM_of_typedSelLM hτ pv X.letterOf _ _ (h (off, σ) (lookup_mem hk))

end Typed

end SymPlGH.Record.Direct
