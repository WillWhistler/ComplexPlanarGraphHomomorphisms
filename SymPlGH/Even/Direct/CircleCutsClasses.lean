module

public import SymPlGH.Even.Direct.CircleCutsNF

/-!
# Counting closed classes

Lemma 14.34 (the components of the strands) and Lemma 14.34.

The closed classes of a relation on a list `D` of points, for a list `cur` of current points, are counted by their
first members in `D` related to no current point (`closedReps`). Before any point leaves the current list every class
has a current point (`closedReps_eq_nil`). When the relation grows by links between current points and some points
leave the current list, every closed class stays closed, and points of distinct new classes left without current point
give new closed classes (`length_closedReps_add_le`). Closed classes whose first members carry distinct marks of a
list are at most as many as the list (`length_closedReps_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

section Classes

variable {α : Type} [DecidableEq α]

open Classical in
/-- **The closed classes**: the members of `D` first in their class among the members of `D`, related to no current
point. -/
def closedReps (D cur : List α) (R : α → α → Prop) : List α :=
  D.filter fun c => decide ((∀ b ∈ cur, ¬ R c b) ∧ ∀ c' ∈ D, R c c' → D.idxOf c ≤ D.idxOf c')

open Classical in
/-- The closed representatives are the members of `D` unrelated to `cur` that come first among their
related members. -/
theorem mem_closedReps {D cur : List α} {R : α → α → Prop} {c : α} :
    c ∈ closedReps D cur R ↔ c ∈ D ∧ (∀ b ∈ cur, ¬ R c b) ∧ ∀ c' ∈ D, R c c' → D.idxOf c ≤ D.idxOf c' := by
  unfold closedReps
  rw [List.mem_filter, decide_eq_true_iff]

/-- The closed representatives of a list with no repeats have no repeats. -/
theorem nodup_closedReps {D cur : List α} {R : α → α → Prop} (hD : D.Nodup) : (closedReps D cur R).Nodup := by
  unfold closedReps
  exact hD.filter _

/-- **A point of the list has a first member of the list in its class.** -/
theorem exists_firstRel {D : List α} {R : α → α → Prop} {c : α} (hD : D.Nodup) (hc : c ∈ D) (hR : R c c) :
    ∃ r ∈ D, R c r ∧ ∀ d ∈ D, R c d → D.idxOf r ≤ D.idxOf d := by
  classical
  cases h : D.find? (fun d => decide (R c d)) with
  | none =>
    exact absurd (decide_eq_true hR) (by simpa using List.find?_eq_none.mp h c hc)
  | some r =>
    obtain ⟨hr, i, hi, hDi, hmin⟩ := List.find?_eq_some_iff_getElem.mp h
    have hri : D.idxOf r = i := by rw [← hDi]; exact hD.idxOf_getElem i hi
    refine ⟨r, hDi ▸ List.getElem_mem hi, of_decide_eq_true hr, fun d hd hcd => ?_⟩
    rw [hri]
    by_contra hlt
    have hj := List.idxOf_lt_length_of_mem hd
    have := hmin (D.idxOf d) (by omega)
    rw [List.getElem_idxOf hj] at this
    simp [hcd] at this

/-- **Before any point leaves, every class has a current point.** -/
theorem closedReps_eq_nil {D : List α} {R : α → α → Prop} (hR : ∀ a, R a a) : closedReps D D R = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun c hc => ?_
  obtain ⟨hcD, hcl, -⟩ := mem_closedReps.mp hc
  exact hcl c hcD (hR c)

/-- **Closed classes stay closed and new ones close** (Section 14): when the relation grows (`R ≤ R'`) with no new
link at a point whose class has no current point (`hkeep`), and the current points shrink, the closed classes stay
closed, and the classes of points of `cs`, current before, pairwise unrelated and without current point after, are new
closed classes. -/
theorem length_closedReps_add_le {D cur cur' cs : List α} {R R' : α → α → Prop} (hD : D.Nodup)
    (hR'r : ∀ a, R' a a) (hR's : ∀ a b, R' a b → R' b a) (hR't : ∀ a b c, R' a b → R' b c → R' a c)
    (hcur : ∀ b ∈ cur', b ∈ cur) (hkeep : ∀ c, (∀ b ∈ cur, ¬ R c b) → ∀ c', R' c c' → R c c')
    (hcsD : ∀ c ∈ cs, c ∈ D) (hcsCur : ∀ c ∈ cs, c ∈ cur) (hcsClosed : ∀ c ∈ cs, ∀ b ∈ cur', ¬ R' c b)
    (hcsInj : ∀ c ∈ cs, ∀ c' ∈ cs, R' c c' → c = c') (hcsNd : cs.Nodup) :
    (closedReps D cur R).length + cs.length ≤ (closedReps D cur' R').length := by
  classical
  have hex : ∀ c ∈ cs, ∃ r, r ∈ D ∧ R' c r ∧ ∀ d ∈ D, R' c d → D.idxOf r ≤ D.idxOf d := fun c hc => by
    obtain ⟨r, hr, h₁, h₂⟩ := exists_firstRel hD (hcsD c hc) (hR'r c)
    exact ⟨r, hr, h₁, h₂⟩
  let rep : α → α := fun c => if h : ∃ r, r ∈ D ∧ R' c r ∧ ∀ d ∈ D, R' c d → D.idxOf r ≤ D.idxOf d then
    Classical.choose h else c
  have hrep : ∀ c ∈ cs, rep c ∈ D ∧ R' c (rep c) ∧ ∀ d ∈ D, R' c d → D.idxOf (rep c) ≤ D.idxOf d := by
    intro c hc
    have h := hex c hc
    simp only [rep, h, ↓reduceDIte]
    exact Classical.choose_spec h
  set A := closedReps D cur R with hA
  set B := cs.map rep with hB
  have hAsub : ∀ c ∈ A, c ∈ closedReps D cur' R' := by
    intro c hc
    obtain ⟨hcD, hcl, hmin⟩ := mem_closedReps.mp hc
    refine mem_closedReps.mpr ⟨hcD, fun b hb hcb => hcl b (hcur b hb) (hkeep c hcl b hcb), fun c' hc' hcc' =>
      hmin c' hc' (hkeep c hcl c' hcc')⟩
  have hBsub : ∀ c ∈ B, c ∈ closedReps D cur' R' := by
    intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hrD, hcr, hmin⟩ := hrep c hc
    exact mem_closedReps.mpr ⟨hrD, fun b hb hrb => hcsClosed c hc b hb (hR't _ _ _ hcr hrb),
      fun c' hc' hrc' => hmin c' hc' (hR't _ _ _ hcr hrc')⟩
  have hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
    rintro a ha b hb rfl
    obtain ⟨c, hc, hca⟩ := List.mem_map.mp hb
    obtain ⟨-, hcr, -⟩ := hrep c hc
    obtain ⟨-, hcl, -⟩ := mem_closedReps.mp ha
    rw [hca] at hcr
    exact hcl c (hcsCur c hc) (hkeep a hcl c (hR's _ _ hcr))
  have hBnd : B.Nodup := by
    refine List.Nodup.map_on (fun c hc c' hc' e => ?_) hcsNd
    obtain ⟨-, h₁, -⟩ := hrep c hc
    obtain ⟨-, h₂, -⟩ := hrep c' hc'
    rw [e] at h₁
    exact hcsInj c hc c' hc' (hR't _ _ _ h₁ (hR's _ _ h₂))
  have hnd : (A ++ B).Nodup := List.nodup_append.mpr ⟨nodup_closedReps hD, hBnd, hdisj⟩
  have hsub : A ++ B ⊆ closedReps D cur' R' := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hAsub x h
    · exact hBsub x h
  have := (hnd.subperm hsub).length_le
  rw [List.length_append, hB, List.length_map] at this
  exact this

/-- **Closed classes marked injectively are at most the marks**: when two first members with one mark are related, the
closed classes are at most as many as the members of the list of marks. -/
theorem length_closedReps_le {β : Type} [DecidableEq β] {D cur : List α} {R : α → α → Prop} (hD : D.Nodup)
    (hRs : ∀ a b, R a b → R b a) (L : List β) (f : α → β) (hf : ∀ c ∈ closedReps D cur R, f c ∈ L)
    (hrel : ∀ c ∈ closedReps D cur R, ∀ c' ∈ closedReps D cur R, f c = f c' → R c c') :
    (closedReps D cur R).length ≤ L.length := by
  have hinj : ∀ c ∈ closedReps D cur R, ∀ c' ∈ closedReps D cur R, f c = f c' → c = c' := by
    intro c hc c' hc' e
    have h := hrel c hc c' hc' e
    obtain ⟨hcD, -, hmin⟩ := mem_closedReps.mp hc
    obtain ⟨hcD', -, hmin'⟩ := mem_closedReps.mp hc'
    have e₁ := hmin c' hcD' h
    have e₂ := hmin' c hcD (hRs _ _ h)
    have hi : D.idxOf c = D.idxOf c' := le_antisymm e₁ e₂
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hcD), ← List.getElem_idxOf
      (List.idxOf_lt_length_of_mem hcD')]
    simp only [hi]
  have hnd : ((closedReps D cur R).map f).Nodup := List.Nodup.map_on hinj (nodup_closedReps hD)
  have h₁ := (hnd.subperm (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact List.mem_dedup.mpr (hf c hc))).length_le
  rw [List.length_map] at h₁
  exact h₁.trans (List.dedup_sublist L).length_le

end Classes

end SymPlGH.Record.Direct
