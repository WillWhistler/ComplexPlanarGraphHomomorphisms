module

public import SymPlGH.Even.Direct.TurnStartFacts

/-!
# The letters of the reference data of the turn slots (Lemma 14.34, Lemma 14.23)

Every reference datum of a typed term is the typed copy of a letter of a port of the program at some lift, with its
label (`exists_of_inl_mem_selDataL`), and so is every reference datum of the turn slots of an expression
(`exists_of_inl_mem_turnDataL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Letters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)

variable (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- **Every reference datum of a typed term is the typed copy of a letter of a port of the program at some lift**, with
its label. -/
theorem exists_of_inl_mem_selDataL (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (P : DecoProgram) : ∀ (σ : DecoSel R₀ ℕ) (ls : List H) (dl : ℕ × DecoLetter),
      (Sum.inl dl : SlotDatum RT) ∈ selDataL T lo tl hreaders₀ P σ ls →
      ∃ (j : ℕ) (b : Bool), ∃ u ∈ decoWordAt P j b, dl.2.2.1 = u.2.1 ∧ ∃ m : H, dl.2.1 = tl u.1 m
  | .lit s, ls, dl, h => by
      simp only [selDataL, List.mem_map] at h
      obtain ⟨_, -, h⟩ := h
      cases h
  | .ref j g b, ls, dl, h => by
      simp only [selDataL, List.mem_map] at h
      obtain ⟨t, ht, h⟩ := h
      cases h
      exact ⟨j, b, exists_of_mem_typedDecoPortWord T lo tl hdual P j b _ t ht⟩
  | .cat x y, ls, dl, h => by
      simp only [selDataL, List.mem_append] at h
      rcases h with h | h
      · exact exists_of_inl_mem_selDataL hdual P x ls dl h
      · exact exists_of_inl_mem_selDataL hdual P y _ dl h
  | .dupRef _ _ _ _, _, _, h => by simp [selDataL] at h

/-- **Every reference datum of the turn slots of an expression is the typed copy of a letter of a port of the program
at some lift**, with its label. -/
theorem exists_of_inl_mem_turnDataL (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (P : DecoProgram) :
    ∀ (c : CExpr R₀.signature) (off : ℕ) (dl : ℕ × DecoLetter),
      (Sum.inl dl : SlotDatum RT) ∈ turnDataL T lo tl hreaders₀ turns lifts P c off →
      ∃ (j : ℕ) (b : Bool), ∃ u ∈ decoWordAt P j b, dl.2.2.1 = u.2.1 ∧ ∃ m : H, dl.2.1 = tl u.1 m
  | .comp f g, off, dl, h => by
      simp only [turnDataL, List.mem_append] at h
      rcases h with h | h
      · exact exists_of_inl_mem_turnDataL hdual turns lifts P f off dl h
      · exact exists_of_inl_mem_turnDataL hdual turns lifts P g _ dl h
  | .tensor f g, off, dl, h => by
      simp only [turnDataL, List.mem_append] at h
      rcases h with h | h
      · exact exists_of_inl_mem_turnDataL hdual turns lifts P f off dl h
      · exact exists_of_inl_mem_turnDataL hdual turns lifts P g _ dl h
  | .table _ _ _, off, dl, h =>
      exists_of_inl_mem_selDataL T lo tl hreaders₀ hdual P _ _ dl h
  | .identity _, off, dl, h =>
      exists_of_inl_mem_selDataL T lo tl hreaders₀ hdual P _ _ dl h
  | .cup _, off, dl, h =>
      exists_of_inl_mem_selDataL T lo tl hreaders₀ hdual P _ _ dl h
  | .cap _, off, dl, h =>
      exists_of_inl_mem_selDataL T lo tl hreaders₀ hdual P _ _ dl h
  | .occ _, _, _, h => by simp [turnDataL] at h
  | .read _, _, _, h => by simp [turnDataL] at h
  | .select _, _, _, h => by simp [turnDataL] at h

end Letters

end SymPlGH.Record.Direct
