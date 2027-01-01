module

public import SymPlGH.Even.Direct.Elim.ElimPositions

/-!
# The typed output with sharing of an elimination

Lemma 14.37 with Lemma 14.37.

An elimination of ranked nodes in order for the typing, every row eliminated, closes to a state whose output with
sharing at the explicit strip data (`stripShared`) holds the statement of an output with sharing, within the size bound
of the positions, and whose compact values are typed at the lifts of their turn coordinates from the root lift
(`sharedTyped_closeNodesM`): every value of the closure is typed at the root lift with its members read at the twists
of their occurrences (`typedTurns_closeNodesM`), and at every strip key the lifts of the turn coordinates follow the
letters of its value. The compact values at the table nodes off the strips have references of at most one letter, and
every compact value has the letters of its value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Assembly

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {wp : CExpr R₀.signature → List ℕ}
  {st : ℕ × ℕ → H × Fin R₀.letters} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)}
  {e0 : ℕ} {addr : ℕ → ℕ} {ent rd : ℕ × Bool → List Bool} {rankOf : ℕ → ℕ} {rr : ℕ × Bool → ℕ → ℕ}

end Assembly

/-! ## The start readers at the root -/

section Root

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

omit [Group H] in
/-- In a list with distinct labels, finding by label gives the member. -/
theorem find?_label_of_nodup : ∀ (l : List ((ℕ × ℕ) × ℕ)), (l.map Prod.fst).Nodup → ∀ m ∈ l,
    l.find? (fun s => s.1 == m.1) = some m
  | [], _, _, h => by simp at h
  | s :: l, hnd, m, hm => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | hm
      · simp
      · have hne : s.1 ≠ m.1 := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨m, hm, rfl⟩)
        rw [List.find?_cons_of_neg (by simpa using hne)]
        exact find?_label_of_nodup l hnd.2 m hm

/-- **At the root lift the start variables are the start readers of their labels** Lemma 14.37, the labels
of the starts being distinct: the start reader of a label is the reader of its start at its lift from the root lift
`1` (`routeStart`), whatever the default letters `a₀` of the labels without a start. -/
theorem readsAt_routeStart (c : CExpr R₀.signature) (mk : StartMarks) (a₀ : ℕ × ℕ → Fin R₀.letters)
    (hnd : (mk.1.map Prod.fst).Nodup) : ReadsAt T X ws (routeStart T X ws c mk a₀) mk c 1 := by
  intro m hm a l hv
  have hv' : (CExpr.liftOffsets T X ws c)[m.2]? = some (some a, l) := by
    simp only [varLifts, List.getElem?_map, mul_one] at hv
    rcases h : (CExpr.liftOffsets T X ws c)[m.2]? with _ | x
    · rw [h] at hv
      cases hv
    · rw [h] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      rw [← hv]
  unfold routeStart
  rw [find?_label_of_nodup mk.1 hnd m hm]
  simp only [hv']

end Root

end SymPlGH.Record.Direct
