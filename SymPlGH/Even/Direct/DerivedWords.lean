module

public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.TerminalSegs

/-!
# The words of the derived program at the addresses the compilation reads

See Lemma 14.23 (every stored word keeps a fixed address, and the pieces made at a cut get fresh
addresses): the word program of the compilation over the decorated replay reads, besides the recipe
words (`words_derivedRa`), the words of the ribbons at their wrappers and the pieces of the cuts of the cap words.
These are words of the state: at a wrapper the word of its ribbon, when the replay of the starts reproduces the ribbons
(`words_wrapperAddr`); at the three pieces of a cut of the recipe word at `w` at the index `k` the prefix of length `k`
of the word at `w`, its letter `k` and the suffix after it (`words_derivedCutsAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable (dd : MacroState → RecipeDatum)

/-- **The word of the compilation at the wrapper of a ribbon is the word of the ribbon** when the replay of the starts
reproduces the ribbons. -/
theorem words_wrapperAddr {p : MacroState} (h : p.StartsHistory) {e : ℕ} (he : e ∈ p.1.ribbonNames) :
    (compressWords (derivedProg dd) wrapperAddr p).word (wrapperAddr p e) = macroWord p.1 e := by
  have hlt := wrapperAddr_lt_derivedProg dd p e
  unfold compressWords
  rw [← word_eraseDecorated, word_compressDeco_derived dd p hlt]
  obtain ⟨extra, hext⟩ := derivedProg_eq dd p
  have h1 := word_wrapperAddr p extra he
  have h2 := word_wrapperAddr p [] he
  rw [List.append_nil] at h2
  rw [hext, h1, ← h2]
  exact ribbonLetters_of_history h he

/-- The word of the compilation at the copy of a recipe word is the word of the copy in the recipe chains. -/
theorem words_derivedRa_chains (p : MacroState) (w : ℕ) :
    (compressWords (derivedProg dd) wrapperAddr p).word (derivedRa dd p w) =
      ((derivedChains p (dd p)).1.word (derivedRa dd p w)).map Prod.fst := by
  have hlt : derivedRa dd p w < (derivedChains p (dd p)).1.length := (chainsInv_derived p (dd p)).lt w
  unfold compressWords
  rw [← word_eraseDecorated, word_compressDeco_derived dd p (derivedRa_lt_derivedProg dd p w),
    word_derivedProg dd p hlt]

/-- **The words of the compilation at the three pieces of a cut of a recipe word**: the prefix of the word before the
cut, the letter at the cut and the suffix after it. -/
theorem words_derivedCutsAt (p : MacroState) {w k : ℕ} {t : ℕ × ℕ × ℕ} (hw : w ∈ recipeAddrs p)
    (hc : (k, t) ∈ derivedCutsAt dd p w) :
    (compressWords (derivedProg dd) wrapperAddr p).word t.1 = (p.1.1.word w).take k ∧
      (compressWords (derivedProg dd) wrapperAddr p).word t.2.1 = ((p.1.1.word w).take (k + 1)).drop k ∧
      (compressWords (derivedProg dd) wrapperAddr p).word t.2.2 = (p.1.1.word w).drop (k + 1) := by
  unfold derivedCutsAt at hc
  obtain ⟨c, hcm, hce⟩ := List.mem_filterMap.mp hc
  split_ifs at hce with hcw
  simp only [Option.some.injEq, Prod.mk.injEq] at hce
  obtain ⟨hk, ht⟩ := hce
  have hpieces := forall₂_zip_mem (derivedProg_spec dd p).2 c hcm
  obtain ⟨l1, l2, l3, w1, w2, w3⟩ := hpieces
  have hword : ((derivedChains p (dd p)).1.word (derivedRa dd p w)).map Prod.fst = p.1.1.word w := by
    rw [← words_derivedRa_chains dd p w, words_derivedRa dd p hw]
  have hc1 : c.1.1 = w := hcw
  rw [hc1, hk] at w1 w2 w3
  rw [ht] at l1 l2 l3 w1 w2 w3
  have he : ∀ a, a < (derivedProg dd p).length →
      (compressWords (derivedProg dd) wrapperAddr p).word a = ((derivedProg dd p).word a).map Prod.fst := by
    intro a ha
    unfold compressWords
    rw [← word_eraseDecorated, word_compressDeco_derived dd p ha]
  refine ⟨?_, ?_, ?_⟩
  · rw [he _ l1, w1, List.map_take, hword]
  · rw [he _ l2, w2, List.map_drop, List.map_take, hword]
  · rw [he _ l3, w3, List.map_drop, hword]

end SymPlGH.Record.Direct
