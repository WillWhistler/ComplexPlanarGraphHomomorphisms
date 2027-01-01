module

public import SymPlGH.Even.Direct.Cut.CutRunData
public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.MidSegKeys
public import SymPlGH.Even.Direct.DrawingStep

/-!
# The keys with a rail read explicit words only

Lemmas 14.22, 14.23, 14.36 and 14.37 (the rails are never selected at a block). When every piece of a key
with a rail is an explicit word, its merged value has no reference, its split by the kind of its word node has none
either (`refs_normAt_of_nil`), so no slot of it is a letter of a node (`not_inl_slotDataM_of_refs_nil`): no slot of
the split merged value lies on the rails (`noRailSlot_of_explicit`), and no stretch is read at such a key
(`wholeStretches_of_explicit`). Off the keys of a table of values and origins with the same keys there is no value
and no piece (`offKeys_of_fst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Refs

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type}

/-- **A value without references keeps none when split by the kind of its word node.** -/
theorem refs_normAt_of_nil (len : ℕ → ℕ) (k : ℕ) {σ : DecoSel R₀ G} (h : σ.refs = []) :
    (normAt len k σ).refs = [] := by
  unfold normAt
  split_ifs
  · rw [cupNorm, cupMidKeys, h, List.take_nil, List.map_nil]
    rfl
  · rw [capNorm, capMidKeys, h, List.drop_nil, List.map_nil]
    rfl
  · rw [stripNorm, ite_eq_left_iff.mpr (fun hn => absurd h hn), h]
  · exact h

variable [Group G]

/-- **The terms of explicit pieces are explicit words.** -/
theorem refs_catTerms_inl (P : DecoProgram) (dv : ℕ → G) (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) :
    ∀ pieces : List (KeyPiece R₀), (∀ q ∈ pieces, ∃ s, q = .inl s) →
      (catTerms (pieces.map (pieceTerm P dv rail τ))).refs = []
  | [], _ => rfl
  | q :: qs, h => by
      obtain ⟨s, rfl⟩ := h q List.mem_cons_self
      simp only [List.map_cons, catTerms, pieceTerm, DecoSel.refs, List.nil_append]
      exact refs_catTerms_inl P dv rail τ qs fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- **The merged value of a key with a rail whose pieces are explicit words has no reference.** -/
theorem refs_mergedOracle_explicit (P : DecoProgram) (dv : ℕ → G) (rail : Letter → Bool)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (origins : ℕ → List (KeyPiece R₀)) (off : ℕ)
    (hr : (origins off).any (pieceHasRail P rail) = true) (hx : ∀ q ∈ origins off, ∃ s, q = .inl s) :
    (mergedOracle P dv rail turns origins off).refs = [] := by
  unfold mergedOracle mergeKey
  simp only [hr, ↓reduceIte]
  exact refs_catTerms_inl P dv rail _ _ hx

end Refs

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

/-- **A value without references has no slot at a letter of a node.** -/
theorem not_inl_slotDataM_of_refs_nil (P : DecoProgram) :
    ∀ σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H), σ.refs = [] →
      ∀ x, Sum.inl x ∉ CutGraph.slotDataM hτ pv P σ
  | .lit _, _, x, hx => by simp [CutGraph.slotDataM] at hx
  | .ref _ _ _, h, _, _ => by simp [DecoSel.refs] at h
  | .cat a b, h, x, hx => by
      simp only [DecoSel.refs, List.append_eq_nil_iff] at h
      simp only [CutGraph.slotDataM, List.mem_append] at hx
      rcases hx with hx | hx
      · exact not_inl_slotDataM_of_refs_nil P a h.1 x hx
      · exact not_inl_slotDataM_of_refs_nil P b h.2 x hx
  | .dupRef _ _ _ _, _, x, hx => by simp [CutGraph.slotDataM] at hx

/-- **No slot of the split merged value of a key with a rail lies on the rails** when the pieces of the key are
explicit words (Lemmas 14.22 and 14.36): the split merged value has no reference. -/
theorem noRailSlot_of_explicit (P : DecoProgram) (len : ℕ → ℕ) (k : ℕ) (rail : Letter → Bool)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (origins : ℕ → List (KeyPiece R₀)) (off : ℕ)
    (hr : (origins off).any (pieceHasRail P rail) = true) (hx : ∀ q ∈ origins off, ∃ s, q = .inl s) :
    ∀ x, Sum.inl x ∈ CutGraph.slotDataM hτ pv P (normAt len k (mergedOracle P pv rail turns origins off)) →
      rail x.1.1 = false :=
  fun x hm => absurd hm (not_inl_slotDataM_of_refs_nil hτ pv P _
    (refs_normAt_of_nil len k (refs_mergedOracle_explicit P pv rail turns origins off hr hx)) x)

end Slots

section Keys

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **No stretch is read at a key with a rail whose pieces are explicit words.** -/
theorem wholeStretches_of_explicit (P Q : DecoProgram) (rail : Letter → Bool) (origins : ℕ → List (KeyPiece R₀))
    (hexp : ∀ off, (origins off).any (pieceHasRail P rail) = true → ∀ q ∈ origins off, ∃ s, q = .inl s)
    (off : ℕ) (hr : (origins off).any (pieceHasRail P rail) = true) :
    ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origins off → s = 0 ∧ e = Q.len w ∧
      offIn Q rail w b 0 (Q.len w) = false := by
  intro w b s e p hm
  obtain ⟨_, h⟩ := hexp off hr _ hm
  cases h

/-- **Off the keys of a table of values and of a table of origins with the same keys there is neither a value nor a
piece.** -/
theorem offKeys_of_fst {β : Type} (keys : List ℕ) (cv : List (ℕ × β)) (origs : List (ℕ × List (KeyPiece R₀)))
    (origins : ℕ → List (KeyPiece R₀)) (horig : ∀ o, origins o = (origs.lookup o).getD [])
    (hcv : cv.map Prod.fst = keys) (ho : origs.map Prod.fst = keys) :
    ∀ off, ¬ off ∈ keys → cv.lookup off = none ∧ origins off = [] := by
  intro off hoff
  refine ⟨lookup_eq_none_of_not_mem cv off (hcv ▸ hoff), ?_⟩
  rw [horig, lookup_eq_none_of_not_mem origs off (ho ▸ hoff)]
  rfl

end Keys

end SymPlGH.Record.Direct
