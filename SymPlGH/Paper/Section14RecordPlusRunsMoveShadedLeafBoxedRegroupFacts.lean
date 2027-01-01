module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncupItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsReroot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeFinal
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedGood
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedAbsent

/-!
# The runs of the shaded doubled leaf: the facts of the ports of the box face (Lemma
14.39(d))

The facts on which the ports of the box face of `Record.slUncupped` rest. The trees of the stretches lie on the program
before the move, and the program of the move extends the programs of the strings. A crossing of a tree beside the
fresh crossings has its own passage in the record with the cups absorbed (`Record.slUncupped_lookup`): the keys of the
record before the box are distinct and the fresh keys lie above them. So the items of the trees of the stretch kept
in the stretches, relabelled through the re-rooting (which leaves them alone, being off the two paths), read their
contour, and the sides of the new crossings by the strings of the trees of the left side and of `I` are read as the
strings themselves (near side) or their duals (far side) (`Record.slUncupped_itemPorts`). The items of the closed tree
of the leaf are nodes of the program before the move, or the string of `I` (leaf at `x`), or a string of a tree of the
left side (leaf at `y`) (`Record.slTu₀_nodes`). An occurrence in the content of the box stands at an item of the
closed tree of the leaf (`Record.slBox_occ_item`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- A lookup finds an entry whose key has one value in the list. -/
theorem lookup_of_unique_rg {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {b : β}, (k, b) ∈ l →
    (∀ y ∈ l, y.1 = k → y.2 = b) → l.lookup k = some b
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | (j, c) :: l, k, b, h, hu => by
    by_cases hj : k = j
    · subst hj
      have := hu (k, c) List.mem_cons_self rfl
      simp only at this; subst this
      simp [List.lookup]
    · have h' : (k, b) ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · simp only [Prod.mk.injEq] at h; exact absurd h.1 hj
        · exact h
      have hne : (k == j) = false := by simpa using hj
      simp only [List.lookup, hne]
      exact lookup_of_unique_rg h' fun y hy => hu y (List.mem_cons_of_mem _ hy)

theorem lookup_mem_rg {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {b : β}, l.lookup k = some b → (k, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (j, c) :: l, k, b, h => by
    by_cases hj : k = j
    · subst hj; simp [List.lookup] at h; subst h; exact List.mem_cons_self
    · have hne : (k == j) = false := by simpa using hj
      simp only [List.lookup, hne] at h
      exact List.mem_cons_of_mem _ (lookup_mem_rg h)

theorem crossingsKI_key_rg (t : RTree) {x : ℕ × Bool} (hx : x ∈ t.crossingsKI) :
    ∃ p, (x.1, p) ∈ t.crossingsKN := by
  have : x.1 ∈ t.crossingsKN.map Prod.fst := by
    rw [RTree.keys_crossings]; exact List.mem_map_of_mem hx
  obtain ⟨y, hy, he⟩ := List.mem_map.mp this
  exact ⟨y.2, by rw [← he]; exact hy⟩

/-- The passages of the crossings of trees with distinct keys. -/
theorem trees_lookup_rg {ts : List RTree} (hnd : (ts.flatMap RTree.keys).Nodup) {t : RTree} (ht : t ∈ ts)
    {x : ℕ × Bool} (hx : x ∈ t.crossingsKI) : (ts.flatMap RTree.crossingsKI).lookup x.1 = some x.2 := by
  refine lookup_some_rn ?_ (List.mem_flatMap.mpr ⟨t, ht, hx⟩)
  have hp := (flatMap_perm_of RTree.keys_perm_cross_read ts).trans (flatMap_append_perm_of _ _ _)
  have hnd' := (List.nodup_append.mp (hp.nodup_iff.mp hnd)).1
  rw [List.map_flatMap]
  have e : ∀ t : RTree, t.crossingsKI.map Prod.fst = t.crossingKeys := fun t => by
    rw [← RTree.keys_crossings, RTree.crossingKeys_map]
  simp only [e]
  exact hnd'

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-! ## The passages after the cups are absorbed -/

theorem slUncupped_trees :
    (r.slUncupped ops scale R d N).trees = (r.slVT d).map Prod.snd ++
      (freshAt (r.slTreeRec ops R d) (r.slTu₀ d) (r.slBoxKf ops R d) (List.range (r.slNV₀ d))).map Prod.snd ++
      (r.slTreeRec ops R d).stretches.flatMap fun s => s.2.map Prod.snd := by
  rw [slUncupped_eq_stage]; exact boxStage_trees _ _ _ _ _ _ _ _ _ _ _ _

/-- **A crossing of a tree beside the fresh crossings has its own passage after the cups are absorbed.** -/
theorem slUncupped_lookup (hkeys : ((r.slPreBox ops R d).trees.flatMap RTree.keys).Nodup) {t : RTree}
    (ht : t ∈ (r.slTreeRec ops R d).boxBase (r.slVT d)) {x : ℕ × Bool} (hx : x ∈ t.crossingsKI) :
    (Record.crossingInvs (r.slUncupped ops scale R d N)).lookup x.1 = some x.2 := by
  have hpre : t ∈ (r.slPreBox ops R d).trees := by
    rcases slBase_trees ops r R d ht with rfl | h
    · simp [RTree.crossingsKI, RForest.crossingsKI] at hx
    · exact h
  have hlt : x.1 < (r.slPreBox ops R d).sbKeyBound := by
    obtain ⟨p, hp⟩ := crossingsKI_key_rg t hx
    exact slBase_cross_lt ops r R d (List.mem_flatMap.mpr ⟨t, ht, hp⟩)
  have hU : t ∈ (r.slUncupped ops scale R d N).trees := by
    rw [slUncupped_trees]
    simp only [Record.boxBase, List.mem_append] at ht ⊢
    rcases ht with ht | ht
    · exact .inl (.inl ht)
    · exact .inr ht
  have hold := trees_lookup_rg hkeys hpre hx
  refine lookup_of_unique_rg (List.mem_flatMap.mpr ⟨t, hU, hx⟩) fun y hy hyk => ?_
  obtain ⟨t', ht', hy'⟩ := List.mem_flatMap.mp hy
  rw [slUncupped_trees] at ht'
  simp only [List.mem_append] at ht'
  rcases ht' with (ht' | ht') | ht'
  · have hb : t' ∈ (r.slTreeRec ops R d).boxBase (r.slVT d) := List.mem_append_left _ ht'
    rcases slBase_trees ops r R d hb with rfl | h
    · simp [RTree.crossingsKI, RForest.crossingsKI] at hy'
    · have := trees_lookup_rg hkeys h hy'
      rw [hyk, hold] at this
      exact (Option.some.inj this).symm
  · exfalso
    simp only [freshAt, List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at ht'
    obtain ⟨j, -, rfl⟩ := ht'
    simp only [RTree.crossingsKI, RForest.crossingsKI, List.mem_cons, List.not_mem_nil, or_false,
      List.append_nil] at hy'
    rw [hy'] at hyk
    have := slFreshKey_ge ops r R d j
    simp only at hyk
    omega
  · have hb : t' ∈ (r.slTreeRec ops R d).boxBase (r.slVT d) := List.mem_append_right _ ht'
    rcases slBase_trees ops r R d hb with rfl | h
    · simp [RTree.crossingsKI, RForest.crossingsKI] at hy'
    · have := trees_lookup_rg hkeys h hy'
      rw [hyk, hold] at this
      exact (Option.some.inj this).symm

/-! ## The programs and the stretches -/

/-- The program of the normal forms extends the program of the strings of the trees of the left side. -/
theorem slProgram_ext_sL {r : Record} (hI : RunInv K r) (d : ℕ) :
    ∃ more, r.slProgram d = (r.sbParts d).sL.2 ++ more := by
  have hx := Record.sl_norm_x hI d shadedKit₀ false
  have hy := Record.sl_norm_y hI d shadedKit₀ false
  obtain ⟨a, ea⟩ := hx.grow
  obtain ⟨b, eb⟩ := hy.grow
  obtain ⟨-, -, -, ⟨c, ec⟩⟩ := Record.sb_sLL_spec hI d
  refine ⟨c ++ (a ++ b), ?_⟩
  unfold Record.slProgram
  rw [eb, ea, ec]; simp

/-- **The program of the move extends the program of the strings of the trees of the left side.** -/
theorem slR_ext_sL {r : Record} (hI : RunInv K r) {d N : ℕ} {R : Record} (hcs : r.slOutList d ≠ [])
    (hRprog : ∃ more, R.program = (r.slBoxR ops scale d N).1.program ++ more) :
    ∃ more, R.program = (r.sbParts d).sL.2 ++ more := by
  obtain ⟨m₀, hm₀⟩ := hRprog
  obtain ⟨m₁, hm₁⟩ := slRegroupNodes_prog (r.slCoarse ops scale d N).1.program (r.slOutList d)
  obtain ⟨-, ⟨m₂, hm₂⟩⟩ := slCoarse_good ops scale hI d N
  obtain ⟨m₃, hm₃⟩ := slRf₂_prog_ex ops r d
  obtain ⟨m₄, hm₄⟩ := slProgram_ext_sL hI d
  refine ⟨m₄ ++ m₃ ++ m₂ ++ m₁ ++ m₀, ?_⟩
  rw [hm₀, slBoxR_program ops scale r d N hcs, hm₁, hm₂, hm₃, hm₄]; simp

/-- **The trees of the stretch lie on the program before the move.** -/
theorem slStretch_contour_lt {r : Record} (hI : RunInv K r) (d : ℕ) :
    ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ x ∈ f.2.contour, x.1 < r.program.length :=
  sl_JI_contour_below hI d

/-! ## The ports of the items -/

theorem slRl_off {r : Record} {d : ℕ} {it : RItem} (hk : it.key ∉ sbPath r d) : r.slRl d it = it := by
  show relabel r.sbKeyBound (r.sbRrKeys d) it = it
  unfold relabel
  rw [if_neg (fun hm => hk ((Record.sbRrKeys_iff r d it.key).mp hm))]

theorem sbStretchCross_key_rg : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ns : List (Option ℕ)),
    (fs.filter fun f => !f.1).length ≤ keys.length → ∀ k p,
    (0, RTree.crossing k p true (.equality .nil)) ∈ sbStretchCross fs keys ns → k ∈ keys
  | [], _, _, _, _, _, h => by simp [sbStretchCross] at h
  | f :: fs, keys, ns, hl, k, p, h => by
    by_cases hf : f.1 = true
    · rw [sbStretchCross_right_rg hf] at h
      exact sbStretchCross_key_rg fs keys ns (by simpa [hf] using hl) k p h
    · have hf' : f.1 = false := by simpa using hf
      have hl' : (fs.filter fun f => !f.1).length + 1 ≤ keys.length := by simpa [hf'] using hl
      unfold sbStretchCross at h
      simp only [hf', Bool.false_eq_true, ↓reduceIte] at h
      have hkt : ∀ k', k' ∈ keys.tail → k' ∈ keys := fun k' hk => List.mem_of_mem_tail hk
      have hlt : (fs.filter fun f => !f.1).length ≤ keys.tail.length := by simp; omega
      cases hn : ns.headD none with
      | none =>
        rw [hn] at h
        exact hkt _ (sbStretchCross_key_rg fs keys.tail ns.tail hlt k p h)
      | some q =>
        rw [hn] at h
        rcases List.mem_cons.mp h with h | h
        · simp only [Prod.mk.injEq, RTree.crossing.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          cases keys with
          | nil => simp at hl'
          | cons k₀ t => simp
        · exact hkt _ (sbStretchCross_key_rg fs keys.tail ns.tail hlt k p h)

theorem mem_slBoxStretches {r : Record} {d e : ℕ} (he : e = r.graph.sbE₁ d ∨ e = r.graph.sbE₂ d)
    {f : Bool × RTree} (hf : f ∈ (r.stretches.lookup e).getD []) (hs : (f.1 != r.graph.slSide d) = true) :
    f.2 ∈ (r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd := by
  cases hl : r.stretches.lookup e with
  | none => rw [hl] at hf; simp at hf
  | some l =>
    rw [hl] at hf
    have hm := lookup_mem_rg hl
    unfold slBoxStretches
    refine List.mem_flatMap.mpr ⟨(e, l.filter fun f => f.1 != r.graph.slSide d), List.mem_map.mpr ⟨(e, l), hm, ?_⟩,
      List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, hs⟩, rfl⟩⟩
    simp [he]

section Items

variable {r R d N}
variable (hI : RunInv K r) (h : SLShape r d) (hkeys : ((r.slPreBox ops R d).trees.flatMap RTree.keys).Nodup)
include hI h hkeys

/-- **A tree of the stretch kept beside the box reads its contour**, its items relabelled. -/
theorem slUncupped_stretchPorts {e : ℕ} (he : e = r.graph.sbE₁ d ∨ e = r.graph.sbE₂ d) {f : Bool × RTree}
    (hf : f ∈ (r.stretches.lookup e).getD []) (hs : (f.1 != r.graph.slSide d) = true) :
    f.2.ritems.map (fun it => Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d it)) =
      f.2.contour.map fun x => (Cat.flatAddr R.program x.1, x.2) := by
  have hst : f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := mem_stretches_lookup_sb r e f hf
  have hb : f.2 ∈ (r.slTreeRec ops R d).boxBase (r.slVT d) :=
    List.mem_append_right _ (mem_slBoxStretches he hf hs)
  rw [RTree.contour_eq_sideDual (r.slUncupped ops scale R d N) f.2
    (fun x hx => slUncupped_lookup ops scale r R d N hkeys hb hx), List.map_map]
  refine List.map_congr_left fun it hit => ?_
  rw [slRl_off (sl_stretch_off hI h hst _ (RTree.ritems_keys _ it hit))]
  rfl

/-- **A new crossing beside the box with the inverse passage** reads its node on its near side and the dual on its
far side. -/
theorem slUncupped_newPorts {k p : ℕ} (hk : r.sbKeyBound ≤ k)
    (hm : (0, RTree.crossing k p true (.equality .nil)) ∈ r.slMidTrees d) :
    Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d ⟨k, some false, p⟩) =
        (Cat.flatAddr R.program p, false) ∧
      Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d ⟨k, some true, p⟩) =
        (Cat.flatAddr R.program p, true) := by
  have hb : RTree.crossing k p true (.equality .nil) ∈ (r.slTreeRec ops R d).boxBase (r.slVT d) :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_append_right _ hm, rfl⟩)
  have hl := slUncupped_lookup ops scale r R d N hkeys hb (x := (k, true)) (by simp [RTree.crossingsKI])
  obtain ⟨s0, s1⟩ := sideDual_of_lookup hl
  have hoff : k ∉ sbPath r d := fun hp => by have := sl_path_lt hI h k hp; omega
  rw [slRl_off (it := ⟨k, some false, p⟩) hoff, slRl_off (it := ⟨k, some true, p⟩) hoff]
  exact ⟨by simp [Record.itemPortIn, RItem.sideCode, nearSide, s0],
    by simp [Record.itemPortIn, RItem.sideCode, farSide, s1]⟩

/-- **The ports of the items of the box face, leaf at `x`** (see the head of the file). -/
theorem slUncupped_portsX (hs : r.graph.slSide d = false) :
    (∀ f ∈ (r.sbParts d).I, f.1 = true →
      f.2.ritems.map (fun it => Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d it)) =
        f.2.contour.map fun x => (Cat.flatAddr R.program x.1, x.2)) ∧
    ∀ k p, (0, RTree.crossing k p true (.equality .nil)) ∈
        sbStretchCross ((r.sbParts d).J ++ (r.sbParts d).I) (r.sbLeftKeys d) (r.sbParts d).sL.1 →
      Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d ⟨k, some false, p⟩) =
          (Cat.flatAddr R.program p, false) ∧
        Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d ⟨k, some true, p⟩) =
          (Cat.flatAddr R.program p, true) := by
  refine ⟨fun f hf h1 => slUncupped_stretchPorts ops scale hI h hkeys (.inl rfl) hf (by simp [h1, hs]),
    fun k p hm => slUncupped_newPorts ops scale hI h hkeys ?_ ?_⟩
  · have hl : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤ (r.sbLeftKeys d).length := by
      simp only [sbLeftKeys, List.length_map, List.length_range]
      rw [show (r.sbParts d).sL = leftNodes (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I) from rfl,
        (leftNodes_length _ _).2]
    have hk := sbStretchCross_key_rg _ _ _ hl k p hm
    unfold sbLeftKeys at hk
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hk
    omega
  · unfold slMidTrees; rw [hs]; exact hm

/-- **The ports of the items of the box face, leaf at `y`** (see the head of the file). -/
theorem slUncupped_portsY (hs : r.graph.slSide d = true) :
    (∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = false →
      f.2.ritems.map (fun it => Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program (r.slRl d it)) =
        f.2.contour.map fun x => (Cat.flatAddr R.program x.1, x.2)) ∧
    ∀ p, (r.sbParts d).sI.1 = some p → Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program
      (r.slRl d ⟨2 * r.sbKeyBound, some true, p⟩) = (Cat.flatAddr R.program p, true) := by
  refine ⟨fun f hf h1 => ?_, fun p hp => (slUncupped_newPorts ops scale hI h hkeys (by omega) ?_).2⟩
  · rcases List.mem_append.mp hf with hf | hf
    · exact slUncupped_stretchPorts ops scale hI h hkeys (.inr rfl) hf (by simp [h1, hs])
    · exact slUncupped_stretchPorts ops scale hI h hkeys (.inl rfl) hf (by simp [h1, hs])
  · unfold slMidTrees crossTreeOf; rw [hs, hp]; simp

end Items

/-! ## The items of the closed tree of the leaf -/

theorem ritem_node_lt_rg {b : ℕ} {t : RTree} (hb : t.NodesBelow b) {it : RItem} (hit : it ∈ t.ritems) :
    it.node < b := by
  rcases RTree.ritem_node_mem t it hit with h | ⟨e, h⟩
  · exact RTree.crossKN_below t hb _ h
  · exact RTree.readKND_below t hb _ h

theorem sbStretchNear_mem_rg : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ns : List (Option ℕ)) (it : RItem),
    it ∈ sbStretchNear fs keys ns → (∃ g ∈ fs, it ∈ g.2.ritems) ∨ some it.node ∈ ns
  | [], _, _, _, h => by simp [sbStretchNear] at h
  | f :: fs, keys, ns, it, h => by
    unfold sbStretchNear at h
    by_cases hf : f.1 = true
    · simp only [hf, ↓reduceIte, List.mem_append] at h
      rcases h with h | h
      · exact .inl ⟨f, List.mem_cons_self, h⟩
      · rcases sbStretchNear_mem_rg fs keys ns it h with ⟨g, hg, h⟩ | h
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h⟩
        · exact .inr h
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      have tl : some it.node ∈ ns.tail → some it.node ∈ ns := List.mem_of_mem_tail
      cases hn : ns.headD none with
      | none =>
        rw [hn] at h
        rcases sbStretchNear_mem_rg fs keys.tail ns.tail it h with ⟨g, hg, h⟩ | h
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h⟩
        · exact .inr (tl h)
      | some q =>
        rw [hn] at h
        rcases List.mem_cons.mp h with rfl | h
        · right
          cases ns with
          | nil => simp at hn
          | cons n ns => simp at hn; simp [hn]
        · rcases sbStretchNear_mem_rg fs keys.tail ns.tail it h with ⟨g, hg, h⟩ | h
          · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h⟩
          · exact .inr (tl h)

theorem sbStretchFar_mem_rg : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ns : List (Option ℕ)) (it : RItem),
    it ∈ sbStretchFar fs keys ns → some it.node ∈ ns
  | [], _, _, _, h => by simp [sbStretchFar] at h
  | f :: fs, keys, ns, it, h => by
    unfold sbStretchFar at h
    by_cases hf : f.1 = true
    · simp only [hf, ↓reduceIte] at h; exact sbStretchFar_mem_rg fs keys ns it h
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      have tl : some it.node ∈ ns.tail → some it.node ∈ ns := List.mem_of_mem_tail
      cases hn : ns.headD none with
      | none => rw [hn] at h; exact tl (sbStretchFar_mem_rg fs keys.tail ns.tail it h)
      | some q =>
        rw [hn] at h
        rcases List.mem_append.mp h with h | h
        · exact tl (sbStretchFar_mem_rg fs keys.tail ns.tail it h)
        · simp only [List.mem_singleton] at h
          subst h
          cases ns with
          | nil => simp at hn
          | cons n ns => simp at hn; simp [hn]

/-- **The nodes of the items of the closed tree of the leaf** (see the head of the file). -/
theorem slTu₀_nodes {r : Record} (hI : RunInv K r) (d : ℕ) :
    ∀ it ∈ (r.slTu₀ d).ritems, it.node < r.program.length ∨
      (r.graph.slSide d = false ∧ (r.sbParts d).sI.1 = some it.node) ∨
      (r.graph.slSide d = true ∧ some it.node ∈ (r.sbParts d).sL.1) := by
  intro it hit
  have hJI : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2.NodesBelow r.program.length :=
    fun f hf => (Record.sb_JI_fine hI d f hf).1
  unfold Record.slTu₀ closedWith at hit
  simp only [RTree.ritems, RForest.ritems, List.append_nil, List.mem_append] at hit
  cases hs : r.graph.slSide d with
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hit
    rcases hit with hit | hit
    · left
      exact ritem_node_lt_rg (rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)).1 hit
    · have hxg : (r.slParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) :=
        rfl
      have hleft : ∀ it ∈ (RForest.ofListS ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map
          Prod.snd)).ritems, it.node < r.program.length := by
        intro it hit
        rw [RForest.ritems_ofListS] at hit
        obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
        exact ritem_node_lt_rg (hJI f (List.mem_filter.mp hf).1) hit
      rw [hxg] at hit
      unfold xgR at hit
      cases hP : (r.sbParts d).sI.1 with
      | none =>
        rw [hP] at hit
        simp only [RTree.ritems] at hit
        exact .inl (hleft it hit)
      | some p =>
        rw [hP] at hit
        simp only [RTree.ritems, RForest.ritems, List.mem_cons, List.mem_append, List.mem_singleton,
          List.not_mem_nil, or_false] at hit
        rcases hit with rfl | hit | rfl
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inl (hleft it hit)
        · exact .inr (.inl ⟨rfl, rfl⟩)
  | true =>
    simp only [hs, ↓reduceIte] at hit
    rcases hit with hit | hit
    · left
      exact ritem_node_lt_rg (rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)).1 hit
    · have hyg : (r.slParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I)
          ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1 := rfl
      rw [hyg, ygR_ritems, List.mem_append] at hit
      rcases hit with hit | hit
      · rcases sbStretchNear_mem_rg _ _ _ it hit with ⟨g, hg, hit⟩ | h
        · exact .inl (ritem_node_lt_rg (hJI g hg) hit)
        · exact .inr (.inr ⟨rfl, h⟩)
      · exact .inr (.inr ⟨rfl, sbStretchFar_mem_rg _ _ _ it hit⟩)

/-- **An occurrence in the content of the box stands at an item of the closed tree of the leaf**: it is chained to the
target of the box, whose ports are those of the items (the existence part of the chains through the box). -/
theorem slBox_occ_item {r R : Record} {d : ℕ} {X : CExpr P.R.signature} {S : Record} (hSp : S.program = R.program)
    {wp : ℕ → ℕ × Bool} {n₀ : ℕ} (hP : Record.BoxPorts Cat S (r.slTu₀ d) wp n₀) {W : List (ℕ × Bool)}
    (hW : boxPortList (r.slTu₀ d) wp = W)
    (hFr : ∀ q, q < n₀ → FreshRepX Cat R.program X W (Cat.flatAddr R.program q)) :
    ∀ q, q < n₀ → (∃ B, OccAt (Cat.plusProgram R.program) X (Cat.flatAddr R.program q) B) →
      ∃ it ∈ (r.slTu₀ d).ritems, ∃ b, portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q)
        (Cat.flatAddr R.program it.node, b) ≠ [] := by
  intro q hq ⟨B, hB⟩
  obtain ⟨L, w, Rr, kd, TB, ⟨hWs, hk, -, -⟩, -⟩ := hFr q hq B hB
  have hw : w ∈ boxPortList (r.slTu₀ d) wp := by rw [hW, hWs]; simp
  unfold boxPortList at hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  have hi' : i < (r.slTu₀ d).ritems.length := List.mem_range.mp (List.mem_reverse.mp hi)
  have ho := hP.occ q hq i hi'
  rw [hSp] at ho
  rw [ho] at hk
  exact ⟨tItem (r.slTu₀ d) i, tItem_mem hi', _, List.ne_nil_of_mem hk⟩

end Record

end SymPlGH.Paper.Section14Record
