module

public import SymPlGH.Paper.Section14RecordMoveM2FacesMoved

/-!
# Locating an item by its first leg (Lemma 14.23)

The items of the trees of a record are distinct and read distinct legs, and no string of the program is empty. So an
item of the trees is located by its first leg (`eq_of_head_legs`), and a reading of items of the trees that starts
with the first leg of an item of the trees starts with that item (`head_of_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- The legs of distinct members of a list without repetition whose legs are read without repetition are disjoint. -/
theorem legs_disjoint_of_nodup (ws : WordProgram) (nm : Naming) :
    ∀ {T : List RItem}, T.Nodup → (readingLegs ws nm T).Nodup → ∀ {f g : RItem}, f ∈ T → g ∈ T → f ≠ g →
      ∀ n ∈ f.legs ws nm, n ∉ g.legs ws nm
  | [], _, _, _, _, hf, _, _ => absurd hf List.not_mem_nil
  | x :: T, hT, hL, f, g, hf, hg, hne => by
    have hL' : (x.legs ws nm ++ readingLegs ws nm T).Nodup := by simpa [readingLegs] using hL
    have hdis := (List.nodup_append.mp hL').2.2
    have hT' := (List.nodup_cons.mp hT)
    rcases List.mem_cons.mp hf with hfx | hfT
    · subst hfx
      rcases List.mem_cons.mp hg with hgx | hgT
      · exact absurd hgx.symm hne
      · intro n hn hn'
        exact hdis n hn n (List.mem_flatMap.mpr ⟨g, hgT, hn'⟩) rfl
    · rcases List.mem_cons.mp hg with hgx | hgT
      · subst hgx
        intro n hn hn'
        exact hdis n hn' n (List.mem_flatMap.mpr ⟨f, hfT, hn⟩) rfl
      · exact legs_disjoint_of_nodup ws nm hT'.2 (List.nodup_append.mp hL').2.1 hfT hgT hne

/-- **An item of the trees is located by its first leg.** -/
theorem eq_of_head_legs (ws : WordProgram) (nm : Naming) {T : List RItem} (hT : T.Nodup)
    (hL : (readingLegs ws nm T).Nodup) {f g : RItem} (hf : f ∈ T) (hg : g ∈ T) {n : ℕ}
    (hfn : (f.legs ws nm).head? = some n) (hgn : (g.legs ws nm).head? = some n) : f = g := by
  by_contra hne
  exact legs_disjoint_of_nodup ws nm hT hL hf hg hne n (List.mem_of_head? hfn) (List.mem_of_head? hgn)

/-- An item whose node has a nonempty string reads a first leg. -/
theorem head_legs_ne (ws : WordProgram) (nm : Naming) (it : RItem) (h : ws.word it.node ≠ []) :
    (it.legs ws nm).head? = some (nm it.key it.sideCode 0) := by
  obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil h
  simp [RItem.legs, names, e, List.range_succ_eq_map]

/-- **A reading of items of the trees that starts with the first leg of an item of the trees starts with that
item.** -/
theorem head_of_legs (ws : WordProgram) (nm : Naming) {T : List RItem} (hT : T.Nodup)
    (hL : (readingLegs ws nm T).Nodup) (hw : ∀ it ∈ T, ws.word it.node ≠ []) {l : List RItem}
    (hl : ∀ it ∈ l, it ∈ T) {g : RItem} (hg : g ∈ T) {rest : List ℕ}
    (h : readingLegs ws nm l = nm g.key g.sideCode 0 :: rest) : ∃ l', l = g :: l' := by
  cases l with
  | nil => simp [readingLegs] at h
  | cons f l' =>
    refine ⟨l', ?_⟩
    have hf := hl f List.mem_cons_self
    have hfh := head_legs_ne ws nm f (hw f hf)
    have hgh := head_legs_ne ws nm g (hw g hg)
    have e : (f.legs ws nm).head? = some (nm g.key g.sideCode 0) := by
      have h' : (f.legs ws nm ++ readingLegs ws nm l').head? = some (nm g.key g.sideCode 0) := by
        have : readingLegs ws nm (f :: l') = f.legs ws nm ++ readingLegs ws nm l' := by simp [readingLegs]
        rw [← this, h]; rfl
      rw [List.head?_append, hfh] at h'
      rw [hfh]
      simpa using h'
    rw [eq_of_head_legs ws nm hT hL hf hg e hgh]

/-- **A reading of items of the trees that ends with a leg of an item of the trees ends with that item.** -/
theorem last_of_legs (ws : WordProgram) (nm : Naming) {T : List RItem} (hT : T.Nodup)
    (hL : (readingLegs ws nm T).Nodup) (hw : ∀ it ∈ T, ws.word it.node ≠ []) {l : List RItem}
    (hl : ∀ it ∈ l, it ∈ T) {g : RItem} (hg : g ∈ T) {n : ℕ} (hn : n ∈ g.legs ws nm)
    (h : (readingLegs ws nm l).getLast? = some n) : ∃ l', l = l' ++ [g] := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', f, rfl⟩
  · simp [readingLegs] at h
  · rw [List.concat_eq_append] at hl h ⊢
    refine ⟨l', ?_⟩
    have hf := hl f (by simp)
    have hne : f.legs ws nm ≠ [] := by
      have := head_legs_ne ws nm f (hw f hf)
      intro e; rw [e] at this; simp at this
    have e : (readingLegs ws nm (l' ++ [f])).getLast? = (f.legs ws nm).getLast? := by
      have : readingLegs ws nm (l' ++ [f]) = readingLegs ws nm l' ++ f.legs ws nm := by simp [readingLegs]
      rw [this, List.getLast?_append_of_ne_nil _ hne]
    rw [e] at h
    have hnf : n ∈ f.legs ws nm := List.mem_of_getLast? h
    by_contra hfg
    exact legs_disjoint_of_nodup ws nm hT hL hf hg (fun e' => hfg (by rw [e'])) n hnf hn

/-- **A reading of items of the trees whose legs contain a leg of an item of the trees contains the item.** -/
theorem mem_of_leg (ws : WordProgram) (nm : Naming) {T : List RItem} (hT : T.Nodup)
    (hL : (readingLegs ws nm T).Nodup) {f g : RItem} (hf : f ∈ T) (hg : g ∈ T) {n : ℕ} (hnf : n ∈ f.legs ws nm)
    (hng : n ∈ g.legs ws nm) : f = g := by
  by_contra hfg
  exact legs_disjoint_of_nodup ws nm hT hL hf hg hfg n hnf hng

end SymPlGH.Paper.Section14Record
