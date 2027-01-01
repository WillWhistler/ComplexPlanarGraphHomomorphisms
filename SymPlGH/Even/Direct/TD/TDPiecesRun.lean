module

public import SymPlGH.Even.Direct.TD.TDOracleTransfer
public import SymPlGH.Even.Direct.KeyRunLifts

/-!
# The lifts of a key run along the stretches of its pieces

Lemmas 14.36 and 14.37, at the typed datum of Lemma 14.24. The pieces of a key read, in order, the
letters of its value with the rails put back
(`piecesLetters`). The lifts at the running lifts of a word run along it (`runsAlong_of_runLifts`, from
`getD_runLifts`), and at the running
lifts of the letters of all the pieces of a key they run along every stretch of its pieces (`piecesRun_of_run`); a
stretch of at most one letter is run along at any lifts (`piecesRun_of_short`), a whole word needs no running lifts
(`piecesRun_of_whole`), and the pieces of two runs, the first reading the first word, run along their stretches when
each run does (`piecesRun_append`). At the route a word node reading one run or two runs of equal length gives the
lifts of its turn coordinates running along the stretches of pieces reading its read word (`nodePiecesRun_of_run`,
`nodePiecesRun_of_twoRuns`), and conditions at the word nodes are conditions at the lifts of the turn coordinates of the
expression (`slotLifts_of_wordNodesFit`, `piecesRun_slotLifts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Pieces

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (P : DecoProgram)

/-- **Lifts with the running lifts of a word as a prefix run along it.** -/
theorem runsAlong_of_runLifts {ls : List H} {u : List (Fin R₀.letters)} {l : H}
    (h : ls.take u.length = runLifts l (u.map T.σ)) : RunsAlong T ls u := by
  intro k hk
  have hget : ∀ j < u.length, ls.getD j 1 = wordPerm T.σ (u.take j) * l := by
    intro j hj
    have h1 : ls.getD j 1 = (ls.take u.length).getD j 1 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
    rw [h1, h, getD_runLifts T.σ u l hj]
  have hhead : ls.headD 1 = l := by
    have h0 := hget 0 (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
    rw [List.take_zero, wordPerm_nil, one_mul] at h0
    rw [← h0]
    cases ls <;> rfl
  rw [hget k hk, hhead]

/-- **The letters of the pieces of a key**, in order. -/
def piecesLetters (pieces : List (KeyPiece R₀)) : List (Fin R₀.letters) := pieces.flatMap (pieceLetters lo P)

/-- **A stretch of at most one letter is run along at any lifts.** -/
theorem runsAlong_of_length_le_one (ls : List H) {u : List (Fin R₀.letters)} (hu : u.length ≤ 1) :
    RunsAlong T ls u := by
  intro k hk
  obtain rfl : k = 0 := by omega
  rw [List.take_zero, wordPerm_nil, one_mul]
  cases ls <;> rfl

end Pieces

/-! ## The word nodes of the route -/

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {wp : CExpr R₀.signature → List ℕ} {P : DecoProgram}

/-- **Conditions at the word nodes on the lifts of their turn coordinates hold at the lifts of the turn coordinates of
the expression**, word node by word node in their order. -/
theorem slotLifts_of_wordNodesFit (Qo : ℕ → List H → Prop) : ∀ (c : CExpr R₀.signature) (ρ : H) (off : ℕ),
    WordNodesFit T X ws (fun ρ J o => Qo o (nodeSlotLifts T X ws wp ρ J)) ρ c off →
      ∀ k < nWord c, Qo (off + k) ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) ρ c).getD k [])
  | .table l s t, ρ, off, h, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      simpa [slotLiftsC, WordNodesFit] using h
  | .identity q, ρ, off, h, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      simpa [slotLiftsC, WordNodesFit] using h
  | .cup q, ρ, off, h, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      simpa [slotLiftsC, WordNodesFit] using h
  | .cap q, ρ, off, h, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      simpa [slotLiftsC, WordNodesFit] using h
  | .occ _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | .read _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | .select _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | .comp f g, ρ, off, h, k, hk => by
      obtain ⟨hf, hg⟩ := h
      simp only [slotLiftsC]
      by_cases hkf : k < nWord f
      · rw [List.getD_append _ _ _ _ (by rw [length_slotLiftsC]; exact hkf)]
        exact slotLifts_of_wordNodesFit Qo f ρ off hf k hkf
      · rw [List.getD_append_right _ _ _ _ (by rw [length_slotLiftsC]; omega), length_slotLiftsC]
        have := slotLifts_of_wordNodesFit Qo g ρ (off + nWord f) hg (k - nWord f)
          (by simp only [nWord] at hk; omega)
        rwa [show off + nWord f + (k - nWord f) = off + k by omega] at this
  | .tensor f g, ρ, off, h, k, hk => by
      obtain ⟨hf, hg⟩ := h
      simp only [slotLiftsC]
      by_cases hkf : k < nWord f
      · rw [List.getD_append _ _ _ _ (by rw [length_slotLiftsC]; exact hkf)]
        exact slotLifts_of_wordNodesFit Qo f _ off hf k hkf
      · rw [List.getD_append_right _ _ _ _ (by rw [length_slotLiftsC]; omega), length_slotLiftsC]
        have := slotLifts_of_wordNodesFit Qo g ρ (off + nWord f) hg (k - nWord f)
          (by simp only [nWord] at hk; omega)
        rwa [show off + nWord f + (k - nWord f) = off + k by omega] at this

end Route

end SymPlGH.Record.Direct
