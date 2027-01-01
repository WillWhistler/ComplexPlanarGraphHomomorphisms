module

public import SymPlGH.Even.Direct.Leaf.LeafRuns
public import SymPlGH.Even.Direct.GatherShape

/-!
# The history of the leaves after a move with born wires

Theorem 14.10 and Lemma 14.23 (a strand ends at a vacuum or a current cup; the wire born by an ungluing starts a new
strand) and Lemma 14.34 (a letter at the entrance carries its start variable). A move whose run
starts from the drawing of a state, with labelled words
`Bl` prescribed on the names above its base, keeps the history of the leaves when the born wires carry the words of
their starts and every letter of `Bl` is a letter node of the new program read forward: the labelled words of the
history are those of the state below its base and `Bl` above it (`MacroState.LeafHistory.afterBorn`). The wire born by
an ungluing reads its current by its own letter node (`unglueLetter`), so its leaf-labelled word is its own letter
read forward (`leavesForward_leafWord_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The words of a list of leaf-labelled words, looked up, are the leaf-labelled words looked up, read as words. -/
theorem lookup_getD_map_fst {α β : Type} (l : List (ℕ × List (α × β))) (x : ℕ) :
    ((l.map fun p => (p.1, p.2.map Prod.fst)).lookup x).getD [] = ((l.lookup x).getD []).map Prod.fst := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons, List.lookup]
    cases x == q.1 <;> simp [ih]

/-- A letter of a word looked up in a list is a letter of the word of a pair of the list. -/
theorem mem_of_mem_lookup_getD {β : Type} {l : List (ℕ × List β)} {x : ℕ} {t : β} (h : t ∈ (l.lookup x).getD []) :
    ∃ p ∈ l, t ∈ p.2 := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons q l ih =>
    simp only [List.lookup] at h
    cases hq : x == q.1 with
    | true =>
      rw [hq] at h
      exact ⟨q, List.mem_cons_self, h⟩
    | false =>
      rw [hq] at h
      obtain ⟨p, hp, ht⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, ht⟩

/-- **A move with born wires keeps the history of the leaves** (for Lemma 14.13): its run starts from
the drawing of the state with `Bl` prescribed above the base, the born wires `B` lie above the base and carry the
letters of `Bl`, every letter of `Bl` is a letter node of the new program read forward, and that program extends the
program of the state. -/
theorem MacroState.LeafHistory.afterBorn {oldLetters : List ℕ} {s : MacroState} (h : s.LeafHistory oldLetters)
    (below : ∀ st ∈ s.strands, st.1 < s.freshBase) {d' : Macro} {E : List WiringEvent} {A' : ℕ → Prop}
    (B : List (ℕ × Word)) (Bl : ℕ → LabelledWord) (bornAbove : ∀ p ∈ B, s.freshBase ≤ p.1)
    (bornNodup : (B.map Prod.fst).Nodup) (bornWords : ∀ x, s.freshBase ≤ x → (Bl x).map Prod.fst = bornWb B x)
    (bornForward : ∀ x, s.freshBase ≤ x → ∀ t ∈ Bl x, d'.1.getD t.2.1 .empty = .letter t.1.1 t.1.2)
    (run : LeafRun oldLetters (fun x => s.freshBase ≤ x) A' Bl s.1 d' E)
    (ext : ∃ more, d'.1 = s.1.1 ++ more) :
    (s.afterBorn d' E B).LeafHistory oldLetters := by
  obtain ⟨L₀, starts, fw, hist, -⟩ := h.fresh below
  classical
  let L₂ : ℕ → LabelledWord := fun x => if s.freshBase ≤ x then Bl x else L₀ x
  have inputsBelow : ∀ e ∈ recordNames s.wiring, ¬ s.freshBase ≤ e := fun e he => by
    obtain ⟨ev, hev, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp he'
    exact Nat.not_le.mpr (s.recordName_lt_freshBase hev hiv)
  have agreeBelow : ∀ e, ¬ s.freshBase ≤ e → replayRecord L₂ s.wiring e = replayRecord L₀ s.wiring e :=
    replayRecord_agree (fun e => s.freshBase ≤ e) s.wiring
      (fun x hx => by simp only [L₂, hx, ↓reduceIte]) inputsBelow
  have rep₀ : LeafReplaysOn oldLetters s.1 (replayRecord L₂ s.wiring) := fun e he hold => by
    rw [agreeBelow e (Nat.not_le.mpr (s.drawingName_lt_freshBase he))]
    exact hist e he hold
  have fresh₀ : ∀ x, s.freshBase ≤ x → replayRecord L₂ s.wiring x = Bl x := by
    intro x hx
    rw [replayRecord_off _ _ _ fun h' => inputsBelow _ h' hx]
    simp only [L₂, hx, ↓reduceIte]
  have rep := (run _ rep₀ fresh₀).1
  refine ⟨L₂, ?_, ?_, ?_⟩
  · -- the starts after the move are the positions of the labelled words
    have bornOff : ∀ x, x < s.freshBase → x ∉ B.map Prod.fst := fun x hx hxB => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hxB
      have := bornAbove p hp
      omega
    intro x
    show (startsLabelled (s.strands ++ bornStarts B) x).map Prod.snd =
      (entranceLabel (fun e => (L₂ e).map Prod.fst) x).map Prod.snd
    rw [startsLabelled_append, List.map_append]
    by_cases hx : s.freshBase ≤ x
    · have off : startsLabelled s.strands x = [] := by
        unfold startsLabelled
        rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro st hst hst'
        have := below st hst
        have := of_decide_eq_true hst'
        omega
      rw [off, List.map_nil, List.nil_append, startsLabelled_bornStarts B bornNodup x]
      exact congrArg (List.map Prod.snd) (entranceLabel_eq_of (by simp only [L₂, hx, ↓reduceIte]; exact
        (bornWords x hx).symm))
    · rw [startsLabelled_bornStarts_off (bornOff x (Nat.not_le.mp hx)), List.map_nil, List.append_nil, starts x]
      exact congrArg (List.map Prod.snd) (entranceLabel_eq_of (by simp only [L₂, hx, ↓reduceIte]))
  · -- every letter of the labelled words is a letter node of the new program read forward
    intro e t ht
    by_cases he : s.freshBase ≤ e
    · simp only [L₂, he, ↓reduceIte] at ht
      exact bornForward e he t ht
    · simp only [L₂, he, ↓reduceIte] at ht
      exact (fw.of_prefix ext) e t ht
  · -- the replay of the record after the move reproduces the leaf-labelled ribbons of old letters
    show LeafReplaysOn oldLetters d' (replayRecord L₂ (s.wiring ++ E ++ bornEvents B))
    rw [replayRecord_afterBorn, replayRecord_append]
    exact rep

end SymPlGH.Record.Direct
