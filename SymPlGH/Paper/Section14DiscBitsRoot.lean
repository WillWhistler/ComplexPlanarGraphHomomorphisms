module

public import SymPlGH.Paper.Section14DiscBits
public import SymPlGH.Paper.Section14RecordPlusRunsOffset
public import SymPlGH.Paper.Section14RecordPlusRunsCompRight
public import SymPlGH.Paper.Section14RecordPlusRuns
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands

/-!
# A marking of the wires of the expansion with markers is carried by its letters (Section 14.10, Lemma 14.55)

A marking of the wires through a compressed expression (`BitRel`) is the trace on its two sides of a predicate on its
letters (`bitRel_realize`): the predicate is constant along the joins of the expression (`RunJoins`), it is the bit of
the marking at every letter of the source and of the target, it is false at the letter `0` of every marker, and it
holds at some letter of a leaf when the marking is active. At a closed record whose runs end at the markers
(`Record.RunsArcs`), a marking of the expansion with markers of the empty source and target is therefore inactive
(`bitRel_root_inactive`): an active marking would mark a letter on a run with an end at a marker.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

section Realize

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

theorem runSrc_ge : ∀ (c : CExpr S) (o : ℕ), ∀ vb ∈ runSrc W c o, o ≤ vb.1.1 := by
  intro c o vb h
  rw [runSrc_offset] at h
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
  simp [shiftLB, shiftL]

theorem runTgt_ge : ∀ (c : CExpr S) (o : ℕ), ∀ vb ∈ runTgt W c o, o ≤ vb.1.1 := by
  intro c o vb h
  rw [runTgt_offset] at h
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
  simp [shiftLB, shiftL]

theorem getElem?_range_mapI {α : Type} {m k : ℕ} {F : ℕ → α} {v : α} (h : ((List.range m).map F)[k]? = some v) :
    k < m ∧ F k = v := by
  rw [List.getElem?_map] at h
  by_cases hk : k < m
  · rw [List.getElem?_range hk, Option.map_some, Option.some.injEq] at h
    exact ⟨hk, h⟩
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk), Option.map_none] at h
    cases h

theorem getElem?_lettersAt {o m k : ℕ} {b : Bool} {x : ℕ × ℕ} {f : Bool}
    (h : (lettersAt o m b)[k]? = some (x, f)) : k < m ∧ x = (o, k) ∧ f = b := by
  obtain ⟨hk, he⟩ := getElem?_range_mapI h
  simp only [Prod.mk.injEq] at he
  exact ⟨hk, he.1.symm, he.2.symm⟩

theorem getElem?_lettersAt_rev {o m k : ℕ} {b : Bool} {x : ℕ × ℕ} {f : Bool}
    (h : (lettersAt o m b).reverse[k]? = some (x, f)) : k < m ∧ x = (o, m - 1 - k) ∧ f = b := by
  have hk : k < m := by
    have := (List.getElem?_eq_some_iff.mp h).1
    simpa [lettersAt] using this
  rw [List.getElem?_reverse (by simpa [lettersAt] using hk)] at h
  obtain ⟨-, hx, hf⟩ := getElem?_lettersAt h
  refine ⟨hk, ?_, hf⟩
  rw [hx]
  simp [lettersAt]

/-- The table continuation runs out of the source only when the source is empty or the continuation is the identity. -/
theorem tableCont_ge {s : ℕ × Bool} {m j : ℕ} (h : m ≤ tableCont W s m j) : m = 0 ∨ ∀ k, tableCont W s m k = k := by
  unfold tableCont at h ⊢
  by_cases hs : s.2 = true
  · exact Or.inr fun k => by simp [hs]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    · rename_i a y hc
      rcases Nat.eq_zero_or_pos m with hm | hm
      · exact Or.inl hm
      · exfalso
        split_ifs at h
        · exact absurd h (not_le.mpr (Nat.mod_lt _ hm))
        · exact absurd h (not_le.mpr (Nat.mod_lt _ hm))
    · exact Or.inr fun k => rfl

/-- The predicate of the letters of a table: the bit of a letter of its source or of its target. -/
def tabMark (ns : ℕ) (bs bt : List Bool) (x : ℕ) : Prop :=
  (x < ns ∧ bs[x]? = some true) ∨ ∃ j, x = ns + j ∧ bt[j]? = some true

/-- **A table carries its marking along its joins.** -/
theorem tabMark_join {l : ℕ} {s t : ℕ × Bool} {bs bt : List Bool} (h : TableBits W l s t bs bt) {j : ℕ}
    (hj : j < (portWordAt W t).length) :
    tabMark (portWordAt W s).length bs bt ((portWordAt W s).length + j) ↔
      tabMark (portWordAt W s).length bs bt (tableCont W s (portWordAt W s).length j) := by
  obtain ⟨hbs, hbt, -, hrow⟩ := h
  set ns := (portWordAt W s).length with hns
  have hx : tabMark ns bs bt (ns + j) ↔ bt[j]? = some true := by
    unfold tabMark
    constructor
    · rintro (⟨h1, -⟩ | ⟨j', h1, h2⟩)
      · omega
      · rwa [show j = j' by omega]
    · exact fun h => Or.inr ⟨j, rfl, h⟩
  rw [hx]
  have hbtj : ∃ bj, bt[j]? = some bj := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  by_cases hc : tableCont W s ns j < ns
  · have hy : tabMark ns bs bt (tableCont W s ns j) ↔ bs[tableCont W s ns j]? = some true := by
      unfold tabMark
      constructor
      · rintro (⟨-, h2⟩ | ⟨j', h1, -⟩)
        · exact h2
        · omega
      · exact fun h => Or.inl ⟨hc, h⟩
    rw [hy]
    by_cases hp : plusPasses W l s t j
    · rw [(hrow j hj).1 hp]
    · obtain ⟨h1, h2⟩ := (hrow j hj).2 hp
      rw [h1, h2 hc]
  · have hge : ns ≤ tableCont W s ns j := Nat.le_of_not_lt hc
    -- a passed letter would continue a letter of the source
    have hnp : ∀ k < (portWordAt W t).length, ns ≤ tableCont W s ns k → ¬ plusPasses W l s t k := by
      intro k hk hk' hp
      have e := (hrow k hk).1 hp
      rw [List.getElem?_eq_none (l := bs) (by omega)] at e
      rw [List.getElem?_eq_none_iff] at e
      omega
    have hj0 : bt[j]? = some false := ((hrow j hj).2 (hnp j hj hge)).1
    rw [hj0]
    simp only [Option.some.injEq, Bool.false_eq_true, false_iff]
    rintro (⟨h1, -⟩ | ⟨j', h1, h2⟩)
    · exact hc h1
    · -- the continued letter is a letter of the target, never passed
      have hj' : j' < (portWordAt W t).length := by
        have := (List.getElem?_eq_some_iff.mp h2).1
        omega
      have hnp' : ¬ plusPasses W l s t j' := by
        rcases tableCont_ge hge with h0 | hid
        · intro hp
          have e := (hrow j' hj').1 hp
          rw [List.getElem?_eq_none (l := bs) (by omega)] at e
          rw [List.getElem?_eq_none_iff] at e
          omega
        · rintro ⟨hpos, hp⟩
          rw [hid] at hp
          omega
      rw [((hrow j' hj').2 hnp').1] at h2
      cases h2

/-- The predicate of the letters of a selection: the bit of a letter of its source, or of the letter of its source
that a letter of its target reads. -/
def selM (m : ℕ) (bs : List Bool) (x : ℕ) : Prop :=
  (x < m ∧ bs[x]? = some true) ∨ (m ≤ x ∧ bs[x - m]? = some true)

theorem selM_add (m j : ℕ) (bs : List Bool) : selM m bs (m + j) ↔ bs[j]? = some true := by
  unfold selM
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · omega
    · simpa using h
  · exact fun h => Or.inr ⟨by omega, by simpa using h⟩

theorem selM_lt {m j : ℕ} {bs : List Bool} (hj : j < m) : selM m bs j ↔ bs[j]? = some true := by
  unfold selM
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · omega
  · exact fun h => Or.inl ⟨hj, h⟩

/-- **A marking of the wires through an expression is the trace of a predicate on its letters** read from the leaf
`o`: constant along the joins, the bits at the two sides, false at the letter `0` of every marker, and true at a letter
of a leaf when active; it holds only at letters of the leaves from `o`. -/
theorem bitRel_realize : ∀ (c : CExpr S) (o : ℕ) {bs bt : List Bool} {a : Bool}, BitRel W c bs bt a →
    ∃ M : ℕ × ℕ → Prop,
      (∀ x y φ, RunJoins W c o x y φ → (M x ↔ M y)) ∧
      (∀ (k : ℕ) (x : ℕ × ℕ) (f : Bool), (runSrc W c o)[k]? = some (x, f) → (M x ↔ bs[k]? = some true)) ∧
      (∀ (k : ℕ) (x : ℕ × ℕ) (f : Bool), (runTgt W c o)[k]? = some (x, f) → (M x ↔ bt[k]? = some true)) ∧
      (∀ x, M x → o ≤ x.1 ∧ x.1 < o + leafCount c) ∧
      (∀ o' l s t, (o', CExpr.table l s t) ∈ leavesFrom c o → IsMarker s t = true → ¬ M (o', 0)) ∧
      (a = true → ∃ x, M x ∧ ∃ e ∈ leavesFrom c o, e.1 = x.1 ∧
        (x ∈ (runSrc W e.2 e.1).map Prod.fst ∨ x ∈ (runTgt W e.2 e.1).map Prod.fst))
  | .occ k, o, bs, bt, a, h => by
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨fun _ => False, fun x y φ hj => hj.elim, fun k x f hk => ?_, fun k x f hk => ?_, fun x hx => hx.elim,
        fun o' l s t hl => by simp [leavesFrom] at hl, fun ha => by cases ha⟩
      · simp only [false_iff]
        rw [List.getElem?_replicate]
        split_ifs <;> simp
      · simp only [false_iff]
        rw [List.getElem?_replicate]
        split_ifs <;> simp
  | .read a₀, o, bs, bt, a, h => by
      obtain ⟨hbt, h1, rfl⟩ := h
      subst bt
      refine ⟨fun x => x.1 = o ∧ bs[0]? = some true, fun x y φ hj => ?_, fun k x f hk => ?_, fun k x f hk => ?_,
        fun x hx => ?_, fun o' l s t hl => by simp [leavesFrom] at hl, fun ha => ?_⟩
      · obtain ⟨rfl, rfl, -⟩ := hj
        exact Iff.rfl
      · obtain ⟨hk, rfl, -⟩ := getElem?_lettersAt hk
        rw [show k = 0 by omega]
        simp
      · simp only [runTgt, List.getElem?_cons, List.getElem?_nil] at hk
        split_ifs at hk with hk0
        cases hk
        subst hk0
        exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
      · simp only [leafCount]; omega
      · rcases bs with _ | ⟨b, bs⟩
        · simp at ha
        · have hb : b = true := by
            have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using h1)
            subst hbs
            simpa using ha
          subst hb
          refine ⟨(o, 0), ⟨rfl, rfl⟩, (o, .read a₀), by simp [leavesFrom], rfl, Or.inl ?_⟩
          simp [runSrc, lettersAt]
  | .select ls, o, bs, bt, a, h => by
      obtain ⟨hbt, h1, rfl⟩ := h
      subst bt
      refine ⟨fun x => x.1 = o ∧ selM ls.length bs x.2,
        fun x y φ hj => ?_, fun k x f hk => ?_, fun k x f hk => ?_, fun x hx => ?_,
        fun o' l s t hl => by simp [leavesFrom] at hl, fun ha => ?_⟩
      · obtain ⟨j, hj, rfl, rfl, -⟩ := hj
        simp only [true_and]
        rw [selM_add, selM_lt hj]
      · obtain ⟨hk2, rfl, -⟩ := getElem?_lettersAt hk
        simp only [true_and]
        exact selM_lt hk2
      · simp only [runTgt] at hk
        obtain ⟨hi, he⟩ := getElem?_range_mapI hk
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        simp only [true_and]
        exact selM_add _ _ _
      · simp only [leafCount]; omega
      · have hmem : true ∈ bs := by simpa using ha
        obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hmem
        refine ⟨(o, j), ⟨rfl, (selM_lt (by omega)).mpr (by rw [List.getElem?_eq_getElem hj, hjb])⟩, (o, .select ls),
          by simp [leavesFrom], rfl, Or.inl ?_⟩
        simp only [runSrc, lettersAt, List.map_map, List.mem_map, List.mem_range]
        exact ⟨j, by omega, rfl⟩
  | .identity p, o, bs, bt, a, h => by
      obtain ⟨hbt, h1, rfl⟩ := h
      subst bt
      refine ⟨fun x => x.1 = o ∧ bs[x.2]? = some true, fun x y φ hj => hj.elim, fun k x f hk => ?_, fun k x f hk => ?_,
        fun x hx => ?_, fun o' l s t hl => by simp [leavesFrom] at hl, fun ha => ?_⟩
      · obtain ⟨-, rfl, -⟩ := getElem?_lettersAt hk
        simp
      · obtain ⟨-, rfl, -⟩ := getElem?_lettersAt hk
        simp
      · simp only [leafCount]; omega
      · have hmem : true ∈ bs := by simpa using ha
        obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hmem
        refine ⟨(o, j), ⟨rfl, by rw [List.getElem?_eq_getElem hj, hjb]⟩, (o, .identity p), by simp [leavesFrom], rfl,
          Or.inl ?_⟩
        simp only [runSrc, lettersAt, List.map_map, List.mem_map, List.mem_range]
        exact ⟨j, by omega, rfl⟩
  | .cup p, o, bs, bt, a, h => by
      obtain ⟨rfl, ⟨u, hu, rfl⟩, rfl⟩ := h
      refine ⟨fun x => x.1 = o ∧ u[x.2]? = some true, fun x y φ hj => hj.elim, fun k x f hk => by simp [runSrc] at hk,
        fun k x f hk => ?_, fun x hx => ?_, fun o' l s t hl => by simp [leavesFrom] at hl, fun ha => ?_⟩
      · simp only [runTgt] at hk
        by_cases hkn : k < (portWordAt W p).length
        · rw [List.getElem?_append_left (by simpa [lettersAt] using hkn)] at hk
          obtain ⟨-, rfl, -⟩ := getElem?_lettersAt hk
          rw [List.getElem?_append_left (by omega)]
          simp
        · rw [List.getElem?_append_right (by simp [lettersAt]; omega)] at hk
          obtain ⟨hk', rfl, -⟩ := getElem?_lettersAt_rev hk
          simp only [lettersAt, List.length_map, List.length_range] at hk' ⊢
          rw [List.getElem?_append_right (by omega), List.getElem?_reverse (by omega)]
          simp only [true_and]
          rw [hu]
      · simp only [leafCount]; omega
      · have ha' : (u ++ u.reverse).any id = true := by simpa using ha
        simp only [List.any_append, List.any_reverse, Bool.or_self] at ha'
        obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp ha'
        simp only [id] at hbt
        subst hbt
        obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hb
        refine ⟨(o, j), ⟨rfl, by rw [List.getElem?_eq_getElem hj, hjb]⟩, (o, .cup p), by simp [leavesFrom], rfl,
          Or.inr ?_⟩
        simp only [runTgt, lettersAt, List.map_append, List.mem_append, List.map_map, List.mem_map, List.mem_range]
        exact Or.inl ⟨j, by omega, rfl⟩
  | .cap p, o, bs, bt, a, h => by
      obtain ⟨rfl, ⟨u, hu, rfl⟩, rfl⟩ := h
      refine ⟨fun x => x.1 = o ∧ u[x.2]? = some true, fun x y φ hj => hj.elim, fun k x f hk => ?_,
        fun k x f hk => by simp [runTgt] at hk, fun x hx => ?_, fun o' l s t hl => by simp [leavesFrom] at hl, fun ha => ?_⟩
      · simp only [runSrc] at hk
        by_cases hkn : k < (portWordAt W p).length
        · rw [List.getElem?_append_left (by simpa [lettersAt] using hkn)] at hk
          obtain ⟨hk', rfl, -⟩ := getElem?_lettersAt_rev hk
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega)]
          simp only [true_and]
          rw [show u.length - 1 - k = (portWordAt W p).length - 1 - k by omega]
        · rw [List.getElem?_append_right (by simp [lettersAt]; omega)] at hk
          obtain ⟨hk', rfl, -⟩ := getElem?_lettersAt hk
          simp only [lettersAt] at hk' ⊢
          rw [List.getElem?_append_right (by simp; omega)]
          simp only [true_and, List.length_reverse, List.length_map, List.length_range, hu]
      · simp only [leafCount]; omega
      · have ha' : (u.reverse ++ u).any id = true := by simpa using ha
        simp only [List.any_append, List.any_reverse, Bool.or_self] at ha'
        obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp ha'
        simp only [id] at hbt
        subst hbt
        obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hb
        refine ⟨(o, j), ⟨rfl, by rw [List.getElem?_eq_getElem hj, hjb]⟩, (o, .cap p), by simp [leavesFrom], rfl,
          Or.inl ?_⟩
        simp only [runSrc, lettersAt, List.map_append, List.mem_append, List.map_map, List.mem_map, List.mem_range,
          List.map_reverse, List.mem_reverse]
        exact Or.inr ⟨j, by omega, rfl⟩
  | .table l s t, o, bs, bt, a, h => by
      obtain ⟨hT, rfl⟩ := h
      have hT' := hT
      obtain ⟨hbs, hbt, hmk, -⟩ := hT'
      refine ⟨fun x => x.1 = o ∧ tabMark (portWordAt W s).length bs bt x.2, fun x y φ hj => ?_, fun k x f hk => ?_,
        fun k x f hk => ?_, fun x hx => ?_, fun o' l' s' t' hl hm => ?_, fun ha => ?_⟩
      · obtain ⟨j, hj, rfl, rfl, -⟩ := hj
        simp only [true_and]
        exact tabMark_join hT hj
      · obtain ⟨hk2, rfl, -⟩ := getElem?_lettersAt hk
        simp only [true_and, tabMark]
        constructor
        · rintro (⟨-, h2⟩ | ⟨j, h1, -⟩)
          · exact h2
          · omega
        · exact fun h2 => Or.inl ⟨hk2, h2⟩
      · simp only [runTgt] at hk
        obtain ⟨hi, he⟩ := getElem?_range_mapI hk
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        simp only [true_and, tabMark]
        constructor
        · rintro (⟨h1, -⟩ | ⟨j, h1, h2⟩)
          · omega
          · rwa [show k = j by omega]
        · exact fun h2 => Or.inr ⟨k, rfl, h2⟩
      · simp only [leafCount]; omega
      · simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at hl
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
        obtain ⟨hzs, hzt⟩ := hmk hm
        rintro ⟨-, hx⟩
        rcases hx with ⟨-, h2⟩ | ⟨j, h1, h2⟩
        · exact absurd (hzs _ (List.mem_of_getElem? h2)) (by simp)
        · exact absurd (hzt _ (List.mem_of_getElem? h2)) (by simp)
      · rcases Bool.or_eq_true_iff.mp ha with ha | ha
        · obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp ha
          simp only [id] at hbt
          subst hbt
          obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hb
          refine ⟨(o, j), ⟨rfl, Or.inl ⟨by omega, by rw [List.getElem?_eq_getElem hj, hjb]⟩⟩, (o, .table l s t),
            by simp [leavesFrom], rfl, Or.inl ?_⟩
          simp only [runSrc, lettersAt, List.map_map, List.mem_map, List.mem_range]
          exact ⟨j, by omega, rfl⟩
        · obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp ha
          simp only [id] at hbt
          subst hbt
          obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hb
          refine ⟨(o, (portWordAt W s).length + j),
            ⟨rfl, Or.inr ⟨j, rfl, by rw [List.getElem?_eq_getElem hj, hjb]⟩⟩, (o, .table l s t), by simp [leavesFrom],
            rfl, Or.inr ?_⟩
          simp only [runTgt, List.map_map, List.mem_map, List.mem_range]
          exact ⟨j, by omega, rfl⟩
  | .comp f g, o, bs, bt, a, h => by
      obtain ⟨m, a₁, a₂, h₁, h₂, rfl⟩ := h
      obtain ⟨M₁, j₁, s₁, t₁, r₁, k₁, w₁⟩ := bitRel_realize f o h₁
      obtain ⟨M₂, j₂, s₂, t₂, r₂, k₂, w₂⟩ := bitRel_realize g (o + leafCount f) h₂
      refine ⟨fun x => (x.1 < o + leafCount f ∧ M₁ x) ∨ (o + leafCount f ≤ x.1 ∧ M₂ x), fun x y φ hj => ?_,
        fun k x fl hk => ?_, fun k x fl hk => ?_, fun x hx => ?_, fun o' l s t hl hm => ?_, fun ha => ?_⟩
      · rcases hj with hj | hj | ⟨k, af, bf, hx, hy, -⟩
        · have hl := runJoins_lt W f o x y φ hj
          have hge := runJoins_ge W f o x y φ hj
          constructor
          · rintro (⟨-, h⟩ | ⟨h1, -⟩)
            · exact Or.inl ⟨hl.2, (j₁ x y φ hj).mp h⟩
            · omega
          · rintro (⟨-, h⟩ | ⟨h1, -⟩)
            · exact Or.inl ⟨hl.1, (j₁ x y φ hj).mpr h⟩
            · omega
        · have hge := runJoins_ge W g _ x y φ hj
          constructor
          · rintro (⟨h1, -⟩ | ⟨-, h⟩)
            · omega
            · exact Or.inr ⟨hge.2, (j₂ x y φ hj).mp h⟩
          · rintro (⟨h1, -⟩ | ⟨-, h⟩)
            · omega
            · exact Or.inr ⟨hge.1, (j₂ x y φ hj).mpr h⟩
        · have hxl := runTgt_bound W f o _ (List.mem_of_getElem? hx)
          have hyg := runSrc_ge g (o + leafCount f) _ (List.mem_of_getElem? hy)
          simp only at hxl hyg
          have e1 := t₁ k x af hx
          have e2 := s₂ k y bf hy
          constructor
          · rintro (⟨-, h⟩ | ⟨h1, -⟩)
            · exact Or.inr ⟨hyg, e2.mpr (e1.mp h)⟩
            · omega
          · rintro (⟨h1, -⟩ | ⟨-, h⟩)
            · omega
            · exact Or.inl ⟨hxl, e1.mpr (e2.mp h)⟩
      · have hxl := runSrc_bound W f o _ (List.mem_of_getElem? hk)
        simp only at hxl
        have e1 := s₁ k x fl hk
        constructor
        · rintro (⟨-, h⟩ | ⟨h1, -⟩)
          · exact e1.mp h
          · omega
        · exact fun h => Or.inl ⟨hxl, e1.mpr h⟩
      · have hyg := runTgt_ge g (o + leafCount f) _ (List.mem_of_getElem? hk)
        simp only at hyg
        have e2 := t₂ k x fl hk
        constructor
        · rintro (⟨h1, -⟩ | ⟨-, h⟩)
          · omega
          · exact e2.mp h
        · exact fun h => Or.inr ⟨hyg, e2.mpr h⟩
      · rcases hx with ⟨-, h⟩ | ⟨-, h⟩
        · have := r₁ x h; simp only [leafCount]; omega
        · have := r₂ x h; simp only [leafCount]; omega
      · simp only [leavesFrom, List.mem_append] at hl
        rintro (⟨h1, h⟩ | ⟨h1, h⟩)
        · rcases hl with hl | hl
          · exact k₁ o' l s t hl hm h
          · obtain ⟨hg, -⟩ := leavesFrom_range g _ _ hl
            simp only at h1
            omega
        · rcases hl with hl | hl
          · obtain ⟨-, hf⟩ := leavesFrom_range f _ _ hl
            simp only at h1
            omega
          · exact k₂ o' l s t hl hm h
      · rcases Bool.or_eq_true_iff.mp ha with ha | ha
        · obtain ⟨x, hx, e, he, h1, h2⟩ := w₁ ha
          exact ⟨x, Or.inl ⟨(r₁ x hx).2, hx⟩, e, by simp only [leavesFrom, List.mem_append]; exact Or.inl he, h1, h2⟩
        · obtain ⟨x, hx, e, he, h1, h2⟩ := w₂ ha
          exact ⟨x, Or.inr ⟨(r₂ x hx).1, hx⟩, e, by simp only [leavesFrom, List.mem_append]; exact Or.inr he, h1, h2⟩
  | .tensor f g, o, bs, bt, a, h => by
      obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h₁, h₂, rfl⟩ := h
      obtain ⟨M₁, j₁, s₁, t₁, r₁, k₁, w₁⟩ := bitRel_realize f o h₁
      obtain ⟨M₂, j₂, s₂, t₂, r₂, k₂, w₂⟩ := bitRel_realize g (o + leafCount f) h₂
      have l₁ := bitRel_length f h₁ o
      refine ⟨fun x => (x.1 < o + leafCount f ∧ M₁ x) ∨ (o + leafCount f ≤ x.1 ∧ M₂ x), fun x y φ hj => ?_,
        fun k x fl hk => ?_, fun k x fl hk => ?_, fun x hx => ?_, fun o' l s t hl hm => ?_, fun ha => ?_⟩
      · rcases hj with hj | hj
        · have hl := runJoins_lt W f o x y φ hj
          constructor
          · rintro (⟨-, h⟩ | ⟨h1, -⟩)
            · exact Or.inl ⟨hl.2, (j₁ x y φ hj).mp h⟩
            · omega
          · rintro (⟨-, h⟩ | ⟨h1, -⟩)
            · exact Or.inl ⟨hl.1, (j₁ x y φ hj).mpr h⟩
            · omega
        · have hge := runJoins_ge W g _ x y φ hj
          constructor
          · rintro (⟨h1, -⟩ | ⟨-, h⟩)
            · omega
            · exact Or.inr ⟨hge.2, (j₂ x y φ hj).mp h⟩
          · rintro (⟨h1, -⟩ | ⟨-, h⟩)
            · omega
            · exact Or.inr ⟨hge.1, (j₂ x y φ hj).mpr h⟩
      · simp only [runSrc] at hk
        by_cases hkl : k < (runSrc W f o).length
        · rw [List.getElem?_append_left hkl] at hk
          have hxl := runSrc_bound W f o _ (List.mem_of_getElem? hk)
          simp only at hxl
          rw [List.getElem?_append_left (by omega)]
          constructor
          · rintro (⟨-, h⟩ | ⟨h1, -⟩)
            · exact (s₁ k x fl hk).mp h
            · omega
          · exact fun h => Or.inl ⟨hxl, (s₁ k x fl hk).mpr h⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hyg := runSrc_ge g (o + leafCount f) _ (List.mem_of_getElem? hk)
          simp only at hyg
          rw [List.getElem?_append_right (by omega), l₁.1]
          constructor
          · rintro (⟨h1, -⟩ | ⟨-, h⟩)
            · omega
            · exact (s₂ _ x fl hk).mp h
          · exact fun h => Or.inr ⟨hyg, (s₂ _ x fl hk).mpr h⟩
      · simp only [runTgt] at hk
        by_cases hkl : k < (runTgt W f o).length
        · rw [List.getElem?_append_left hkl] at hk
          have hxl := runTgt_bound W f o _ (List.mem_of_getElem? hk)
          simp only at hxl
          rw [List.getElem?_append_left (by omega)]
          constructor
          · rintro (⟨-, h⟩ | ⟨h1, -⟩)
            · exact (t₁ k x fl hk).mp h
            · omega
          · exact fun h => Or.inl ⟨hxl, (t₁ k x fl hk).mpr h⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hyg := runTgt_ge g (o + leafCount f) _ (List.mem_of_getElem? hk)
          simp only at hyg
          rw [List.getElem?_append_right (by omega), l₁.2]
          constructor
          · rintro (⟨h1, -⟩ | ⟨-, h⟩)
            · omega
            · exact (t₂ _ x fl hk).mp h
          · exact fun h => Or.inr ⟨hyg, (t₂ _ x fl hk).mpr h⟩
      · rcases hx with ⟨-, h⟩ | ⟨-, h⟩
        · have := r₁ x h; simp only [leafCount]; omega
        · have := r₂ x h; simp only [leafCount]; omega
      · simp only [leavesFrom, List.mem_append] at hl
        rintro (⟨h1, h⟩ | ⟨h1, h⟩)
        · rcases hl with hl | hl
          · exact k₁ o' l s t hl hm h
          · obtain ⟨hg, -⟩ := leavesFrom_range g _ _ hl
            simp only at h1
            omega
        · rcases hl with hl | hl
          · obtain ⟨-, hf⟩ := leavesFrom_range f _ _ hl
            simp only at h1
            omega
          · exact k₂ o' l s t hl hm h
      · rcases Bool.or_eq_true_iff.mp ha with ha | ha
        · obtain ⟨x, hx, e, he, h1, h2⟩ := w₁ ha
          exact ⟨x, Or.inl ⟨(r₁ x hx).2, hx⟩, e, by simp only [leavesFrom, List.mem_append]; exact Or.inl he, h1, h2⟩
        · obtain ⟨x, hx, e, he, h1, h2⟩ := w₂ ha
          exact ⟨x, Or.inr ⟨(r₂ x hx).1, hx⟩, e, by simp only [leavesFrom, List.mem_append]; exact Or.inr he, h1, h2⟩

end Realize

/-! ## At the root of a closed record -/

section Root

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **A marking of the expansion with markers of a closed record, of the empty source and target, is inactive**
(§ Lemma 14.55): an active marking marks a letter of a leaf; its run has an end at a marker (`Record.RunsArcs`), and the
marking is constant along the run and false at the markers. -/
theorem bitRel_root_inactive (hW : Record.RunsArcs Cat K r) {a : Bool}
    (h : BitRel (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 [] [] a) : a = false := by
  by_contra ha
  have ha' : a = true := by simpa using ha
  obtain ⟨M, hj, -, -, -, hmk, hw⟩ := bitRel_realize _ 0 h
  obtain ⟨x, hx, e, he, h1, h2⟩ := hw ha'
  have hxl : RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x := ⟨e, he, h1, h2⟩
  obtain ⟨b, -, -, hb, -, hlink, -, -⟩ := hW.2.1 x hxl
  -- the marking is constant along the run
  have hconst : ∀ y z, RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 y z → (M y ↔ M z) := by
    intro y z hyz
    induction hyz with
    | rel y z hr => obtain ⟨φ, hφ⟩ := hr; exact hj y z φ hφ
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hMb := (hconst x b hlink).mp hx
  obtain ⟨m, hm, rfl⟩ := hb
  unfold markers at hm
  obtain ⟨⟨o', d⟩, hd, hdm⟩ := List.mem_filterMap.mp hm
  cases d with
  | table l s t =>
      simp only at hdm
      split_ifs at hdm with hst
      cases hdm
      exact hmk o' l s t hd (by simpa [IsMarker] using hst) hMb
  | _ => simp at hdm

end Root

end SymPlGH.Paper.Section14Composite
