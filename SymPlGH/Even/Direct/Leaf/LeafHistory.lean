module

public import SymPlGH.Even.Direct.Leaf.LeafWords
public import SymPlGH.Even.Direct.Replay.ReplayAgree

/-!
# The history of the leaves

Lemma 14.23 (no event copies a strand or joins two strands that are not consecutive pieces of one path; a wire born by
an ungluing starts a new strand; only word nodes are shared) and Lemma 14.34 (the forward calculation: a letter at the
entrance carries its start variable, and a turn takes the genuine dual).

The history of the leaves of a state (`MacroState.LeafHistory`): labelled words whose positions are the strand starts,
each letter a letter node of the word program read forward (`LeavesForward`), whose replay along the record reproduces
the leaf-labelled word of every ribbon of old letters. So every occurrence of an old letter is an occurrence of the
leaf of its start, read forward exactly when the letter has the orientation of the letter of its start. It is the
history invariant with the labels kept (`MacroState.LeafReplaysOld.replaysOld`).

* `MacroState.LeafReplaysOld.step`: a step keeps it when the ribbons it keeps keep their leaf-labelled words, its
  events write only its created ribbons, and their replay writes on every created ribbon of old letters its
  leaf-labelled word;
* `MacroState.LeafReplaysOld.of_sub`: a step without events whose ribbons of old letters are ribbons of the old drawing
  with the same leaf-labelled words keeps it;
* `Macro.leafWord_of_address`: a ribbon of an extended drawing at the address of an old ribbon has its leaf-labelled
  word;
* `LeavesForward.append`, `LeavesForward.of_prefix`: the program only grows, so the letters stay read forward;
* `MacroState.StartsOf.eq_nil_of_none`: a name carrying no start carries the empty word;
* `MacroState.LeafHistory.fresh`: the names above the base of a state carry the empty word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The labelled words `L` reproduce every leaf-labelled ribbon of old letters.** -/
def MacroState.LeafReplaysOld (oldLetters : List ℕ) (m : MacroState) (L : ℕ → LabelledWord) : Prop :=
  ∀ e ∈ m.1.2.1.map Prod.fst, (∀ a ∈ macroWord m.1 e, a.1 ∈ oldLetters) → L e = m.1.leafWord e

/-- **Every letter of the labelled words `L` is a letter node of the word program `ws` read forward**: its label is the
address of a letter node carrying exactly that letter (Lemma 14.34; a wire born by an ungluing reads the letter of its
current, Theorem 14.10). -/
def LeavesForward (ws : WordProgram) (L : ℕ → LabelledWord) : Prop :=
  ∀ e, ∀ t ∈ L e, ws.getD t.2.1 .empty = .letter t.1.1 t.1.2

/-- **The history of the leaves** (for Lemma 14.13): labelled words whose positions are the strand
starts, every letter of which is a letter node of the word program read forward, and whose replay along the record
reproduces every leaf-labelled ribbon of old letters. -/
def MacroState.LeafHistory (oldLetters : List ℕ) (m : MacroState) : Prop :=
  ∃ L₀ : ℕ → LabelledWord, m.StartsOf (fun e => (L₀ e).map Prod.fst) ∧ LeavesForward m.1.1 L₀ ∧
    m.LeafReplaysOld oldLetters (replayRecord L₀ m.wiring)

variable {oldLetters : List ℕ}

/-- **Extending the program keeps the letters read forward**: a letter node lies in the program. -/
theorem LeavesForward.append {ws : WordProgram} {L : ℕ → LabelledWord} (h : LeavesForward ws L)
    (more : WordProgram) : LeavesForward (ws ++ more) L := by
  intro e t ht
  have h0 := h e t ht
  have hlt : t.2.1 < ws.length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at h0
    cases h0
  rw [List.getD_append _ _ _ _ hlt]
  exact h0

/-- A program extending the program of the letters read forward reads them forward. -/
theorem LeavesForward.of_prefix {ws ws' : WordProgram} {L : ℕ → LabelledWord} (h : LeavesForward ws L)
    (ext : ∃ more, ws' = ws ++ more) : LeavesForward ws' L := by
  obtain ⟨more, rfl⟩ := ext
  exact h.append more

/-- **A name carrying no start carries the empty word** in labelled words whose positions are the starts. -/
theorem MacroState.StartsOf.eq_nil_of_none {m : MacroState} {L₀ : ℕ → LabelledWord}
    (h : m.StartsOf fun e => (L₀ e).map Prod.fst) {e : ℕ} (he : ∀ st ∈ m.strands, st.1 ≠ e) : L₀ e = [] := by
  have hs : startsLabelled m.strands e = [] := by
    unfold startsLabelled
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro st hst hse
    exact he st hst (of_decide_eq_true hse)
  have hlen := congrArg List.length (h e)
  rw [hs] at hlen
  simp only [List.map_nil, List.length_nil, List.length_map, entranceLabel, List.length_finRange] at hlen
  exact List.eq_nil_of_length_eq_zero hlen.symm

/-- **The history of the leaves gives the history of the letters.** -/
theorem MacroState.LeafReplaysOld.replaysOld {m : MacroState} {L : ℕ → LabelledWord}
    (h : m.LeafReplaysOld oldLetters L) : m.ReplaysOld oldLetters L :=
  fun e he ho => by rw [h e he ho]; exact Macro.map_fst_leafWord m.1 e

/-- A ribbon of an extended drawing at the address of a ribbon of the old drawing has its leaf-labelled word. -/
theorem Macro.leafWord_of_address {m m' : Macro} (more : WordProgram) (ext : m'.1 = m.1 ++ more) {e e' : ℕ}
    (addr : (m'.2.1.lookup e').getD 0 = (m.2.1.lookup e).getD 0) (lt : (m.2.1.lookup e).getD 0 < m.1.length) :
    m'.leafWord e' = m.leafWord e := by
  unfold Macro.leafWord
  rw [addr, ext, WordProgram.leafWord_append _ _ lt]

/-- **A step keeps the history of the leaves** when the ribbons it keeps keep their leaf-labelled words, its events
write only the created ribbons `fresh`, and their replay writes on every created ribbon of old letters its
leaf-labelled word. -/
theorem MacroState.LeafReplaysOld.step {m m' : MacroState} {L : ℕ → LabelledWord}
    (h : m.LeafReplaysOld oldLetters L) (events : List WiringEvent) (fresh : List ℕ)
    (kept : ∀ e ∈ m'.1.2.1.map Prod.fst, e ∉ fresh →
      e ∈ m.1.2.1.map Prod.fst ∧ m'.1.leafWord e = m.1.leafWord e)
    (writesOnly : ∀ e, e ∉ fresh → replayRecord L events e = L e)
    (writesFresh : ∀ e ∈ fresh, e ∈ m'.1.2.1.map Prod.fst → (∀ a ∈ macroWord m'.1 e, a.1 ∈ oldLetters) →
      replayRecord L events e = m'.1.leafWord e) :
    m'.LeafReplaysOld oldLetters (replayRecord L events) := by
  intro e he ho
  by_cases hf : e ∈ fresh
  · exact writesFresh e hf he ho
  · obtain ⟨he₀, hw⟩ := kept e he hf
    have hword : macroWord m'.1 e = macroWord m.1 e := by
      rw [← Macro.map_fst_leafWord, hw, Macro.map_fst_leafWord]
    rw [writesOnly e hf, hw]
    exact h e he₀ (by rw [← hword]; exact ho)

/-- **A step without events keeps the history of the leaves** when its ribbons of old letters are ribbons of the old
drawing with the same leaf-labelled words. -/
theorem MacroState.LeafReplaysOld.of_sub {m m' : MacroState} {L : ℕ → LabelledWord}
    (h : m.LeafReplaysOld oldLetters L)
    (sub : ∀ e ∈ m'.1.2.1.map Prod.fst, (∀ a ∈ macroWord m'.1 e, a.1 ∈ oldLetters) →
      e ∈ m.1.2.1.map Prod.fst ∧ m'.1.leafWord e = m.1.leafWord e) :
    m'.LeafReplaysOld oldLetters L := by
  intro e he ho
  obtain ⟨he₀, hw⟩ := sub e he ho
  have hword : macroWord m'.1 e = macroWord m.1 e := by
    rw [← Macro.map_fst_leafWord, hw, Macro.map_fst_leafWord]
  rw [hw]
  exact h e he₀ (by rw [← hword]; exact ho)

/-- **The names above the base of a state carry the empty word** in the history of the leaves, when its starts lie
below the base: no event names them and no start lies on them. -/
theorem MacroState.LeafHistory.fresh {s : MacroState} (below : ∀ st ∈ s.strands, st.1 < s.freshBase)
    (h : s.LeafHistory oldLetters) :
    ∃ L₀ : ℕ → LabelledWord, s.StartsOf (fun e => (L₀ e).map Prod.fst) ∧ LeavesForward s.1.1 L₀ ∧
      s.LeafReplaysOld oldLetters (replayRecord L₀ s.wiring) ∧
      ∀ e, s.freshBase ≤ e → replayRecord L₀ s.wiring e = [] := by
  obtain ⟨L₀, starts, fw, hist⟩ := h
  refine ⟨L₀, starts, fw, hist, fun e he => ?_⟩
  have off : e ∉ recordNames s.wiring := fun hm => by
    obtain ⟨ev, hev, he'⟩ := List.mem_flatMap.mp hm
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp he'
    have := s.recordName_lt_freshBase hev hiv
    omega
  rw [replayRecord_off e _ _ off]
  exact starts.eq_nil_of_none fun st hst h' => by have := below st hst; omega

end SymPlGH.Record.Direct
