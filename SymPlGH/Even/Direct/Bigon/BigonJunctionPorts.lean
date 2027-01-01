module

public import SymPlGH.Even.Direct.Bigon.BigonNonPhys

/-!
# The ports of the grouping junctions written by a move

Lemma 14.23: a grouping junction is the genuine cup of the concatenated word of
its crossings, written at a new address `w` of the word program; its node reads that word and its dual. Along a move
that keeps the route typing, a junction whose recipe reads the new empty word `e₀` of the move is not carried from the
drawing before the move, so it is written at the listed types: its port words are the word at `w` and its dual
(`junction_portWords`). When the concatenated word consists of old letters, every port of the junction reads old letters
(`junction_oldPorts`). The concatenated word of crossings of ribbons of old letters consists of old letters
(`crossWord_old`).

* `allOneRoute`: the typing of the route in which every label is of list `1`; its physical labels are of list `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The typing of the route in which every label is of list `1`; no current starts a transport. -/
def allOneRoute : RouteTyping where
  listOne := fun _ => true
  types := fun _ => []
  extraLabels := []
  tr := fun _ _ => 0
  rail := fun _ => false
  stripShape := fun _ _ _ => True
  coreShape := fun _ _ => True
  cur := fun _ => False

/-- A junction recipe based at `e₀ ≥ n` is not within `n`. -/
theorem junctionRecipe_not_within (e₀ w n : ℕ) (he₀ : n ≤ e₀) : ¬ (junctionRecipe e₀ w).Within n := by
  intro h
  simp only [junctionRecipe,Expr.Within] at h
  omega

/-- A letter of a word yields a letter of the port word with the same first component. -/
theorem mem_portWord_of_mem (word : ℕ → Word) (p : ℕ × Bool) {a : Letter} (ha : a ∈ word p.1) :
    ∃ b ∈ portWord word p, b.1 = a.1 := by
  unfold portWord
  split_ifs
  · exact ⟨(a.1,!a.2),List.mem_map.mpr ⟨a,List.mem_reverse.mpr ha,rfl⟩,rfl⟩
  · exact ⟨a,ha,rfl⟩

/-- **The concatenated word of crossings of ribbons of old letters consists of old letters.** -/
theorem crossWord_old (letters : List ℕ) (word : ℕ → Word) (ξ : List (ℕ × Bool))
    (h : ∀ e ∈ ξ.map Prod.fst, ∀ a ∈ word e, a.1 ∈ letters) : ∀ a ∈ crossWord word ξ, a.1 ∈ letters := by
  intro a ha
  obtain ⟨p,hp,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨b,hb,hba⟩ := mem_portWord_fst word p ha
  rw [← hba]
  exact h p.1 (List.mem_map_of_mem hp) b hb

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The route that is one everywhere is physically one. -/
theorem allOneRoute_physicalOne : T.PhysicalOne allOneRoute := ⟨rfl,fun _ => rfl,fun _ => rfl⟩

/-- **The port words of a junction written by a move** (Lemma 14.23): along a typed step from a
well-formed drawing, a node
whose recipe is the junction on the new empty word `e₀` of the move reads, at its ports, the word at `w` followed by its
dual. -/
theorem junction_portWords (R : RouteTyping) {m d : Macro} (wf : m.WellFormed) (step : TypedStep T R m d)
    {v : MacroVertex} (hv : v ∈ d.2.2) {e₀ w : ℕ} (hrec : v.1 = .inr (junctionRecipe e₀ w)) (he₀ : m.1.length ≤ e₀) :
    v.2.flatMap (portWord (macroWord d)) = d.1.word w ++ WordNode.dualWord (d.1.word w) := by
  rcases step.2 v hv with ⟨u,hu,hk,-⟩ | hn
  · exact absurd (wf.recipes u hu (junctionRecipe e₀ w) (hk.symm.trans hrec)) (junctionRecipe_not_within e₀ w _ he₀)
  · have typed := (hn.1.2 (junctionRecipe e₀ w) hrec).1
    have tgt := typed.2.2
    simp only [junctionRecipe,Expr.tgt] at tgt
    exact tgt.symm

/-- **The ports of a junction written by a move read old letters** when its concatenated word consists of old letters
(Section 14). -/
theorem junction_oldPorts (R : RouteTyping) {m d : Macro} (wf : m.WellFormed) (step : TypedStep T R m d)
    {v : MacroVertex} (hv : v ∈ d.2.2) {e₀ w : ℕ} (hrec : v.1 = .inr (junctionRecipe e₀ w)) (he₀ : m.1.length ≤ e₀)
    (hw : ∀ a ∈ d.1.word w, a.1 ∈ T.oldLetters) : ∀ p ∈ v.2, ∀ a ∈ macroWord d p.1, a.1 ∈ T.oldLetters := by
  have pw := T.junction_portWords R wf step hv hrec he₀
  intro p hp a ha
  obtain ⟨b,hb,hba⟩ := mem_portWord_of_mem (macroWord d) p ha
  have hb' : b ∈ d.1.word w ++ WordNode.dualWord (d.1.word w) := by
    rw [← pw]; exact List.mem_flatMap.mpr ⟨p,hp,hb⟩
  rw [← hba]
  rcases List.mem_append.mp hb' with hb' | hb'
  · exact hw b hb'
  · simp only [WordNode.dualWord,List.mem_map,List.mem_reverse] at hb'
    obtain ⟨c,hc,rfl⟩ := hb'
    exact hw c hc

end ReplayTable

end SymPlGH.Record.Direct
