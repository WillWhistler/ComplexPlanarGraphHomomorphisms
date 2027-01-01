module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsBase
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKinds
public import SymPlGH.Even.Direct.TD.TDKappaP

/-!
# The start readers of the labels and the twists of the decorations (Section 14.10, Lemma 14.47; Lemma 14.37)

The kinds and the lifts of the variables of an expression (`CExpr.varKinds`, `varLifts`) are read off its leaves with
their right lifts (`varKinds_emitT`, `varLifts_emitT`), hence so is the start datum of every label (`varStart`,
`varStartL_eq`). Whether a twist types a node depends on the start data only at the labels of the letter nodes of the
decorated program (`typesNode_congr`): so the typing table read off the lists of these labels with their start data
types every node a twist types (`kappa_types_varStart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section TypesCongr

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tw : ℕ → H)

/-- The labels of the letter nodes of a decorated program. -/
def decoLabelsOf (P : DecoProgram) : List (ℕ × ℕ) :=
  P.filterMap fun nd => match nd with
    | .letter p => some p.2
    | _ => none

theorem mem_labelsOf {P : DecoProgram} {i : ℕ} {p : Letter × (ℕ × ℕ)} (h : P.node i = .letter p) :
    p.2 ∈ decoLabelsOf P := by
  unfold DecoProgram.node at h
  unfold decoLabelsOf
  rw [List.mem_filterMap]
  by_cases hi : i < P.length
  · rw [List.getD_eq_getElem _ _ hi] at h
    exact ⟨P[i], List.getElem_mem hi, by rw [h]⟩
  · rw [List.getD_eq_default _ _ (by omega)] at h
    cases h

/-- **Typing depends on the start data only at the labels of the letter nodes.** -/
theorem typesNode_congr (P : DecoProgram) (st st' : ℕ × ℕ → H × Fin R₀.letters)
    (h : ∀ lab ∈ decoLabelsOf P, st lab = st' lab) :
    ∀ (i : ℕ) (u : H), TypesNode T lo st tw P i u ↔ TypesNode T lo st' tw P i u := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro u
  rw [TypesNode, TypesNode]
  cases hn : P.node i with
  | empty => exact Iff.rfl
  | letter p => simp only [hn, h p.2 (mem_labelsOf hn)]
  | cat j k =>
      simp only [hn]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · split_ifs with hj
          · exact (ih j hj u).mp (by simpa [hj] using h1)
        · split_ifs with hk
          · exact (ih k hk _).mp (by simpa [hk] using h2)
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · split_ifs with hj
          · exact (ih j hj u).mpr (by simpa [hj] using h1)
        · split_ifs with hk
          · exact (ih k hk _).mpr (by simpa [hk] using h2)
  | dual j =>
      simp only [hn]
      split_ifs with hj
      · exact ih j hj _
      · exact Iff.rfl
  | deco hh j =>
      simp only [hn]
      split_ifs with hj
      · exact ih j hj _
      · exact Iff.rfl

end TypesCongr

section Kappa

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)

/-- The start data of a list of labels read off the lists, at a label of the list. -/
theorem envStart_mem (ws : List (H × H)) (tw : List H) (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters)
    (lab : ℕ × ℕ) (hl : lab ∈ decoLabelsOf P) :
    envStart X (ws, (tw, (decoLabelsOf P, ((decoLabelsOf P).map st, P)))) lab = st lab := by
  unfold envStart
  simp only []
  rw [List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hl), Option.map_some,
    Option.getD_some, List.getElem_idxOf]

/-- **The twists read off the typing table of the lists of the labels type every node that a twist types**, for the
start data `st` of the labels. -/
theorem kappa_types_varStart (st : ℕ × ℕ → H × Fin R₀.letters) (tw : List H) (P : DecoProgram) (i : ℕ) (u : H)
    (h : TypesNode T X.letterOf st (fun h => tw.getD h 1) P i u) :
    TypesNode T X.letterOf st (fun h => tw.getD h 1) P i
      ((kappaList (typesTab T X (envStart X (wordPermTable T X (eraseDecorated P), (tw, (decoLabelsOf P,
        ((decoLabelsOf P).map st, P))))) (envTw (wordPermTable T X (eraseDecorated P), (tw, (decoLabelsOf P,
        ((decoLabelsOf P).map st, P))))) P)).getD i 1) := by
  have hc := typesNode_congr T X.letterOf (fun h => tw.getD h 1) P st
    (envStart X (wordPermTable T X (eraseDecorated P), (tw, (decoLabelsOf P, ((decoLabelsOf P).map st, P)))))
    (fun lab hl => (envStart_mem X _ tw P st lab hl).symm)
  have htw : envTw (wordPermTable T X (eraseDecorated P), (tw, (decoLabelsOf P, ((decoLabelsOf P).map st, P)))) =
      fun h => tw.getD h 1 := rfl
  rw [htw] at ⊢
  rw [hc] at h ⊢
  exact kappaList_types T X _ _ P i u h

end Kappa

end SymPlGH.Paper.Section14Record
