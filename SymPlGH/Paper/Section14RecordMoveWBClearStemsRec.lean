module

public import SymPlGH.Paper.Section14RecordMoveWBClearStems
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvLists
public import SymPlGH.Paper.Section14RecordMoveWLPClearShapeSplit
public import SymPlGH.Paper.Section14RecordMoveWBClearHubNormal
public import SymPlGH.Paper.Section14RecordMoveClearVertexCounts
public import SymPlGH.Paper.Section14RecordMoveWBClearRec
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvTrees

/-!
# The stems of the vertex trees through the clearing of a white bigon (proof of Theorem 14.10, `Clearing`)

The tree of a vertex cleared at `x` has on its stem the first corner leaf of its chains, bare or below one crossing by
the passage (`clearVertex_stem`). The passes keep the stem of every vertex tree, a new crossing going only to a bare
corner leaf (`wbPassFirst_stem`, `wbPassLast_stem`), and so does reading the crossing on a stem by the passage
(`flipStem_stem`), which leaves the stem of the vertex at its root by the passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

theorem wbTreeAt_lookup (r : Record) (j : ℕ) : r.wbTreeAt j = (r.vertexTrees.lookup j).getD (.corner 0) := by
  unfold Record.wbTreeAt
  congr 1
  induction r.vertexTrees with
  | nil => rfl
  | cons a l ih =>
    by_cases h : j = a.1
    · subst h; simp [List.find?, List.lookup]
    · have hb : (j == a.1) = false := by simpa using h
      have hb' : decide (a.1 = j) = false := by simpa using Ne.symm h
      simp only [List.find?, hb', List.lookup, hb]
      exact ih

theorem lookup_map_snd {β : Type} (f : β → β) (j : ℕ) :
    ∀ l : List (ℕ × β), (l.map fun v => (v.1, f v.2)).lookup j = (l.lookup j).map f
  | [] => rfl
  | (a, b) :: l => by
    by_cases h : j = a
    · subst h; simp [List.lookup]
    · have hb : (j == a) = false := by simpa using h
      simp only [List.map_cons, List.lookup, hb]
      exact lookup_map_snd f j l

theorem lookup_mem_snd {β : Type} {j : ℕ} {W : β} : ∀ {l : List (ℕ × β)}, l.lookup j = some W → (j, W) ∈ l
  | [], h => by simp [List.lookup] at h
  | (a, b) :: l, h => by
    by_cases e : j = a
    · subst e; simp [List.lookup] at h; subst h; exact List.mem_cons_self
    · have hb : (j == a) = false := by simpa using e
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (lookup_mem_snd h)

/-- **A step that keeps the stems**: every vertex tree with a corner leaf on its stem keeps it, with its passage when
the step puts nothing at the corner `cn`. -/
def StemStep (r r' : Record) (cn : ℕ) : Prop :=
  ∀ j W c b, r.vertexTrees.lookup j = some W → StemAt W c b →
    ∃ W', r'.vertexTrees.lookup j = some W' ∧ StemAt W' c (if cn = c then none else b)

theorem StemAt.weakenIf {W : RTree} {c : ℕ} {b : Option Bool} (h : StemAt W c b) (P : Prop) [Decidable P] :
    StemAt W c (if P then none else b) := by
  split
  · exact h.weaken
  · exact h

theorem stemStep_refl (r : Record) (cn : ℕ) : StemStep r r cn :=
  fun _ W _ _ hW hs => ⟨W, hW, hs.weakenIf _⟩

theorem stemStep_of_trees {r r' : Record} (h : r'.vertexTrees = r.vertexTrees) (cn : ℕ) : StemStep r r' cn :=
  fun _ W _ _ hW hs => ⟨W, by rw [h]; exact hW, hs.weakenIf _⟩

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem passFound_of_fresh {r : Record} {k : ℕ} (h : r.passFresh k = true) : r.passFound k = none := by
  unfold Record.passFresh Record.passPc at h
  cases hf : r.passFound k with
  | none => rfl
  | some x =>
    obtain ⟨κ, p, b⟩ := x
    rw [hf] at h
    cases b <;> simp [passCrossing] at h

/-- **The plain pass keeps the stems.** -/
theorem passRec_stemStep (r : Record) (k : ℕ) : StemStep r (r.passRec k) (r.graph.cornerNames.getD k 0) := by
  by_cases hz : r.passFz k = []
  · rw [passRec_of_eq r k hz]; exact stemStep_refl r _
  intro j W c b hW hs
  have hW' := lookup_mem_snd hW
  refine ⟨r.passTree k W, ?_, ?_⟩
  · rw [passRec_vertexTrees hz, lookup_map_snd (r.passTree k), hW]; rfl
  · cases hf : r.passFresh k with
    | true =>
      rw [passTree_true hf]
      have hfree := passFound_none (passFound_of_fresh hf) _ hW'
      exact hs.substCorner (r.passCn k) _ _ hfree
    | false =>
      rw [passTree_false hf]
      exact (hs.setNode _ _).weakenIf _

/-- **The wrapped pass keeps the stems.** -/
theorem wrapPassRec_stemStep (r : Record) (k fi : ℕ) :
    StemStep r (r.wrapPassRec k fi ops) (r.graph.cornerNames.getD k 0) := by
  intro j W c b hW hs
  have h := passRec_stemStep (r.relistPlain fi (r.wrapJ fi)) k j W c b hW hs
  exact h

theorem relistAuto_stemStep (r : Record) (fi j' : ℕ) (cn : ℕ) : StemStep r (r.relistAuto ops fi j') cn := by
  refine stemStep_of_trees ?_ cn
  unfold Record.relistAuto
  split <;> rfl

theorem passAuto_stemStep (r : Record) (k i : ℕ) :
    StemStep r (r.passAuto ops k i) (r.graph.cornerNames.getD k 0) := by
  unfold Record.passAuto
  split
  · exact passRec_stemStep r k
  · exact wrapPassRec_stemStep ops r k _

theorem wbPassFirst_stemStep (r : Record) (k i : ℕ) :
    StemStep r (r.wbPassFirst ops k i) (r.graph.cornerNames.getD k 0) := by
  unfold Record.wbPassFirst
  split
  · exact stemStep_refl r _
  · exact passAuto_stemStep ops r k i

theorem wbPassLast_stemStep (r : Record) (k i : ℕ) :
    StemStep r (r.wbPassLast ops k i) (r.graph.cornerNames.getD k 0) := by
  unfold Record.wbPassLast
  split
  · split
    · exact stemStep_refl r _
    · exact relistAuto_stemStep ops r _ _ _
  · exact passAuto_stemStep ops r k i

/-- **Reading the crossing on the stem at `j` by the passage keeps the stems, without their passages.** -/
theorem flipStem_stem (r : Record) (j : ℕ) {j' : ℕ} {W : RTree} {c : ℕ} {b : Option Bool}
    (hW : r.vertexTrees.lookup j' = some W) (hs : StemAt W c b) :
    ∃ W', (r.flipStem j).vertexTrees.lookup j' = some W' ∧ StemAt W' c none := by
  cases hx : r.stemInv j with
  | none =>
    have hf : r.flipStem j = r := by simp [Record.flipStem, hx]
    rw [hf]; exact ⟨W, hW, hs.weaken⟩
  | some x =>
    have hf : r.flipStem j = r.flipCrossing x.1 x.2 := by simp [Record.flipStem, hx]
    rw [hf]
    refine ⟨W.flipKey x.1 r.program.length, ?_, hs.flipKey _ _⟩
    show (r.vertexTrees.map fun v => (v.1, v.2.flipKey x.1 r.program.length)).lookup j' = _
    rw [lookup_map_snd, hW]; rfl

/-- **The stem at the root `j` is by the passage after `flipStem j`.** -/
theorem flipStem_stem_self (r : Record) {j : ℕ} {W : RTree} {c : ℕ} {b : Option Bool}
    (hW : r.vertexTrees.lookup j = some W) (hs : StemAt W c b) :
    ∃ W', (r.flipStem j).vertexTrees.lookup j = some W' ∧ StemAt W' c (some false) := by
  obtain ⟨T, hWT, hT⟩ := hs
  have hstem : r.stemAt j = T := by
    unfold Record.stemAt
    rw [wbTreeAt_lookup, hW]
    simp only [Option.getD_some]
    rcases hWT with rfl | ⟨rest, rfl⟩
    · rcases hT with rfl | ⟨κ, p, inv, rfl, -⟩ <;> rfl
    · rfl
  cases hx : r.stemInv j with
  | none =>
    have hf : r.flipStem j = r := by simp [Record.flipStem, hx]
    rw [hf]
    refine ⟨W, hW, T, hWT, ?_⟩
    rcases hT with h | ⟨κ, p, inv, h, -⟩
    · exact .inl h
    · refine .inr ⟨κ, p, inv, h, fun b₀ hb₀ => ?_⟩
      cases hb₀
      cases inv
      · rfl
      · unfold Record.stemInv at hx; rw [hstem, h] at hx; cases hx
  | some x =>
    obtain ⟨κ, p⟩ := x
    have hf : r.flipStem j = r.flipCrossing κ p := by simp [Record.flipStem, hx]
    rw [hf]
    have hTk : T = .crossing κ p true (.corner c) := by
      unfold Record.stemInv at hx
      rw [hstem] at hx
      rcases hT with rfl | ⟨κ', p', inv, rfl, -⟩
      · cases hx
      · cases inv
        · cases hx
        · simp only [Option.some.injEq, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; rfl
    refine ⟨W.flipKey κ r.program.length, ?_, T.flipKey κ r.program.length, ?_, ?_⟩
    · show (r.vertexTrees.map fun v => (v.1, v.2.flipKey κ r.program.length)).lookup j = _
      rw [lookup_map_snd, hW]; rfl
    · rcases hWT with rfl | ⟨rest, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨rest.flipKey κ r.program.length, rfl⟩
    · rw [hTk]
      exact .inr ⟨κ, r.program.length, false, by simp [RTree.flipKey], fun b₀ h => by cases h; rfl⟩

theorem sameVertex_refl_wb (c : DartCode) (y : ℕ) : c.sameVertex y y = true := by
  unfold DartCode.sameVertex
  exact List.any_eq_true.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩

/-- **The tree of a vertex at the place of a clearing has a corner leaf.** -/
theorem ClearSpot.cornerNames_ne {r : Record} {x : ℕ} (h : ClearSpot r x) (hL2 : r.graph.Linv (r.graph.Linv x) ≠ x) :
    (r.hubTree x).cornerNames ≠ [] := by
  intro hc0
  have hc := h.corners
  rw [hc0] at hc
  have hn : (r.hubSecs x).length - 1 = 0 := by
    have := congrArg List.length hc
    simpa using this.symm
  obtain ⟨m, hm, hx⟩ := h.x_at
  have hm0 : m = 0 := by omega
  have hlen : (r.hubSecs x).length = 1 := by omega
  subst hm0
  have ho := h.orbit 0
  rw [hlen] at ho
  have ho' : r.graph.Linv (r.graph.Linv (r.hubRoot x)) = r.hubRoot x := ho
  have hx' : x = r.hubRoot x := hx
  apply hL2
  rw [hx']
  exact ho'

/-- **The tree of the vertex cleared at `x` has on its stem a corner leaf, bare or below a crossing by the passage.** -/
theorem clearVertex_stem {r : Record} {x : ℕ} (hs : ClearSpot r x) (hL2 : r.graph.Linv (r.graph.Linv x) ≠ x) :
    ∃ c W, (r.clearVertex x).vertexTrees.lookup x = some W ∧ StemAt W c (some false) := by
  have hi := hs.hub_lt
  have hd := Record.clearData_eq hi
  obtain ⟨hv, -⟩ := Record.clearVertex_some hd
  set ch := ((r.cvTree x).bare none r.cvState).1 with hch
  have hlook : (r.clearVertex x).vertexTrees.lookup x =
      some (RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty)) := by
    rw [hv]
    refine lookup_set_self _ _ hi fun j hj e => ?_
    have := List.not_of_lt_findIdx hj
    rw [e, sameVertex_refl_wb] at this
    cases this
  -- a chain has a corner leaf
  have hvt : r.hubTree x = (r.vertexTrees[r.hubIndex x]'hi).2 := by
    unfold Record.hubTree; rw [Record.hubRec_eq hi]
  have hcorn : (ch.map RTree.corners).sum = (r.hubTree x).corners := by
    rw [hch]
    unfold Record.cvTree
    rw [(RTree.bare_counts _ none _).2.2.1, (rerootAt_counts _ _ _ _ _).2.2.1]
  have hpos : 0 < (r.hubTree x).corners := by
    rw [RTree.corners_eq_names]
    exact List.length_pos_of_ne_nil (ClearSpot.cornerNames_ne hs hL2)
  have hex : ∃ c ∈ ch, (fun t : RTree => t.cornerNames.isEmpty) c = false := by
    by_contra hne
    push Not at hne
    have : (ch.map RTree.corners).sum = 0 := by
      refine List.sum_eq_zero fun n hn => ?_
      obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hn
      have := hne c hc'
      rw [RTree.corners_eq_names]
      simpa using this
    omega
  obtain ⟨X, R', hLs, hX⟩ := dropWhile_cons_of_exists _ ch hex
  have hXmem : X ∈ ch := (List.dropWhile_sublist _).subset (by rw [hLs]; exact List.mem_cons_self)
  have hshape := RTree.bare_chain_shape (r.cvTree x) none r.cvState X hXmem
  rw [hLs] at hlook
  have hstem : ∀ cz, (X = .corner cz ∨ ∃ κ p, X = .crossing κ p false (.corner cz)) →
      ∃ c W, (r.clearVertex x).vertexTrees.lookup x = some W ∧ StemAt W c (some false) := by
    intro cz hXs
    refine ⟨cz, _, hlook, X, ?_, ?_⟩
    · cases R' with
      | nil => exact .inl rfl
      | cons Y rs => exact .inr ⟨RForest.ofTrees (Y :: rs), rfl⟩
    · rcases hXs with h | ⟨κ, p, h⟩
      · exact .inl h
      · exact .inr ⟨κ, p, false, h, fun b₀ hb => by cases hb; rfl⟩
  rcases hshape with h | ⟨cz, h⟩ | ⟨k, p, cz, h⟩
  · simp [h] at hX
  · exact hstem cz (.inl h)
  · exact hstem cz (.inr ⟨k, p, h⟩)

/-- **The clearing at `x` keeps the tree of another root.** -/
theorem clearVertex_lookup_other {r : Record} {x j : ℕ} (hs : ClearSpot r x) (hjx : j ≠ x)
    (hroot : (r.vertexTrees[r.hubIndex x]'hs.hub_lt).1 ≠ j) :
    (r.clearVertex x).vertexTrees.lookup j = r.vertexTrees.lookup j := by
  obtain ⟨hv, -⟩ := Record.clearVertex_some (Record.clearData_eq hs.hub_lt)
  rw [hv]
  exact lookup_set_ne _ _ (Ne.symm hjx) fun _ => hroot

end Record

end SymPlGH.Paper.Section14Record
