module

public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.Cut.CutWordNodes
public import SymPlGH.Even.Direct.Leaf.LeafUnivProgram
public import SymPlGH.Even.Direct.Replay.ReplayOracleStrip
public import SymPlGH.Even.Direct.MidSegKeys
public import SymPlGH.Even.Direct.Cut.CutRunData

/-!
# The kinds of the word nodes and the split of values without references

Lemma 14.37 (the split at the letter midpoint of the read cups and caps). Moving the
addresses of an expression keeps the kinds of its word nodes (`wordKinds_mapAddr`); a word node of kind `1` or `2` is a
read cup or a read cap (`cupCap_of_wordKinds`); a value without references is kept by its split at every kind other
than a read cup or a read cap (`normAt_of_refs_nil`). A value without repeated references whose slots are those of a
term along one path is along one path (`pathTerm_of_sameSlots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)

section Kinds

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (stripL : ℕ → Bool) (trLabel : ℕ)

/-- **Moving the addresses keeps the kinds of the word nodes.** -/
theorem wordKinds_mapAddr (f : ℕ × Bool → ℕ × Bool) :
    ∀ c : CExpr R₀.signature, wordKinds stripL trLabel (c.mapAddr f) = wordKinds stripL trLabel c
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .comp a b => by
      simp only [CExpr.mapAddr, wordKinds, wordKinds_mapAddr f a, wordKinds_mapAddr f b]
  | .tensor a b => by
      simp only [CExpr.mapAddr, wordKinds, wordKinds_mapAddr f a, wordKinds_mapAddr f b]

/-- **A word node of kind `1` or `2` is a read cup or a read cap.** -/
theorem cupCap_of_wordKinds : ∀ (c : CExpr R₀.signature) (off : ℕ),
    ((wordKinds stripL trLabel c).getD off 0 = 1 ∨ (wordKinds stripL trLabel c).getD off 0 = 2) →
      ∃ q, CutGraph.WordNodeAt c off (.cup q) ∨ CutGraph.WordNodeAt c off (.cap q)
  | .table l _ _, off, h => by
      exfalso
      cases off with
      | zero => by_cases hl : (stripL l && l != trLabel) = true <;> simp [wordKinds, hl] at h
      | succ n => simp [wordKinds] at h
  | .identity _, off, h => by
      exfalso
      cases off <;> simp [wordKinds] at h
  | .cup q, off, h => by
      cases off with
      | zero => exact ⟨q, Or.inl ⟨rfl, rfl⟩⟩
      | succ n => simp [wordKinds] at h
  | .cap q, off, h => by
      cases off with
      | zero => exact ⟨q, Or.inr ⟨rfl, rfl⟩⟩
      | succ n => simp [wordKinds] at h
  | .occ _, off, h => by simp [wordKinds] at h
  | .read _, off, h => by simp [wordKinds] at h
  | .select _, off, h => by simp [wordKinds] at h
  | .comp a b, off, h => by
      by_cases ho : off < nWord a
      · have e : (wordKinds stripL trLabel (CExpr.comp a b)).getD off 0 = (wordKinds stripL trLabel a).getD off 0 :=
          List.getD_append _ _ _ _ (by rw [length_wordKinds]; exact ho)
        rw [e] at h
        obtain ⟨q, hq⟩ := cupCap_of_wordKinds a off h
        exact ⟨q, hq.elim (fun h' => Or.inl (Or.inl h')) fun h' => Or.inr (Or.inl h')⟩
      · have e : (wordKinds stripL trLabel (CExpr.comp a b)).getD off 0 =
            (wordKinds stripL trLabel b).getD (off - nWord a) 0 := by
          show (wordKinds stripL trLabel a ++ wordKinds stripL trLabel b).getD off 0 = _
          rw [List.getD_append_right _ _ _ _ (by rw [length_wordKinds]; omega), length_wordKinds]
        rw [e] at h
        obtain ⟨q, hq⟩ := cupCap_of_wordKinds b (off - nWord a) h
        have hle : wordCount a ≤ off := by rw [← nWord_eq_wordCount]; omega
        rw [nWord_eq_wordCount] at hq
        exact ⟨q, hq.elim (fun h' => Or.inl (Or.inr ⟨hle, h'⟩)) fun h' => Or.inr (Or.inr ⟨hle, h'⟩)⟩
  | .tensor a b, off, h => by
      by_cases ho : off < nWord a
      · have e : (wordKinds stripL trLabel (CExpr.tensor a b)).getD off 0 =
            (wordKinds stripL trLabel a).getD off 0 :=
          List.getD_append _ _ _ _ (by rw [length_wordKinds]; exact ho)
        rw [e] at h
        obtain ⟨q, hq⟩ := cupCap_of_wordKinds a off h
        exact ⟨q, hq.elim (fun h' => Or.inl (Or.inl h')) fun h' => Or.inr (Or.inl h')⟩
      · have e : (wordKinds stripL trLabel (CExpr.tensor a b)).getD off 0 =
            (wordKinds stripL trLabel b).getD (off - nWord a) 0 := by
          show (wordKinds stripL trLabel a ++ wordKinds stripL trLabel b).getD off 0 = _
          rw [List.getD_append_right _ _ _ _ (by rw [length_wordKinds]; omega), length_wordKinds]
        rw [e] at h
        obtain ⟨q, hq⟩ := cupCap_of_wordKinds b (off - nWord a) h
        have hle : wordCount a ≤ off := by rw [← nWord_eq_wordCount]; omega
        rw [nWord_eq_wordCount] at hq
        exact ⟨q, hq.elim (fun h' => Or.inl (Or.inr ⟨hle, h'⟩)) fun h' => Or.inr (Or.inr ⟨hle, h'⟩)⟩

end Kinds

section Norm

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type}

/-- **A value without references is kept by its split at a kind other than a read cup or a read cap.** -/
theorem normAt_of_refs_nil (len : ℕ → ℕ) {k : ℕ} (h1 : k ≠ 1) (h2 : k ≠ 2) {σ : DecoSel R₀ G} (h : σ.refs = []) :
    normAt len k σ = σ := by
  unfold normAt
  simp only [h1, h2, ↓reduceIte]
  split_ifs
  · simp only [stripNorm, h, ↓reduceIte]
  · rfl

end Norm

section Paths

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

/-- **A term along one path has no explicit slot.** -/
theorem not_inr_slotDataM_of_pathTerm (P : DecoProgram) :
    ∀ σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H), PathTerm σ →
      ∀ x, Sum.inr x ∉ CutGraph.slotDataM hτ pv P σ
  | .lit s, h, x, hx => by
      have h' : s = [] := h
      subst h'
      simp [CutGraph.slotDataM] at hx
  | .ref _ _ _, _, x, hx => by simp [CutGraph.slotDataM] at hx
  | .cat a b, h, x, hx => by
      simp only [CutGraph.slotDataM, List.mem_append] at hx
      rcases hx with hx | hx
      · exact not_inr_slotDataM_of_pathTerm P a h.1 x hx
      · exact not_inr_slotDataM_of_pathTerm P b h.2 x hx
  | .dupRef _ _ _ _, h, _, _ => h.elim

/-- **A value without repeated references and without explicit slots is along one path.** -/
theorem pathTerm_of_slotDataM (P : DecoProgram) :
    ∀ σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H), NoDupRef σ →
      (∀ x, Sum.inr x ∉ CutGraph.slotDataM hτ pv P σ) → PathTerm σ
  | .lit s, _, h => by
      show s = []
      cases s with
      | nil => rfl
      | cons a s => exact absurd (by simp [CutGraph.slotDataM]) (h a)
  | .ref _ _ _, _, _ => trivial
  | .cat a b, hn, h => ⟨pathTerm_of_slotDataM P a hn.1 fun x hx => h x (by
        simp only [CutGraph.slotDataM, List.mem_append]; exact Or.inl hx),
      pathTerm_of_slotDataM P b hn.2 fun x hx => h x (by
        simp only [CutGraph.slotDataM, List.mem_append]; exact Or.inr hx)⟩
  | .dupRef _ _ _ _, hn, _ => hn.elim

/-- **A value without repeated references with the slots of a term along one path is along one path.** -/
theorem pathTerm_of_sameSlots {P P' : DecoProgram} {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)}
    (hnd : NoDupRef σ') (hp : PathTerm σ) (h : CutGraph.slotDataM hτ pv P' σ' = CutGraph.slotDataM hτ pv P σ) :
    PathTerm σ' :=
  pathTerm_of_slotDataM hτ pv P' σ' hnd fun x hx => not_inr_slotDataM_of_pathTerm hτ pv P σ hp x (h ▸ hx)

end Paths

end SymPlGH.Record.Direct
