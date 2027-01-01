module

public import SymPlGH.Even.Direct.Core.CoreSound
public import SymPlGH.Even.Direct.Leaf.LeafMatrix

/-!
# The moves of tag 0 in the cases B and C read the data of a written state

See Section 14. On a written state (`WrittenData`) whose corner-labelled
nodes on the legs of the live darts are the corners of the black darts (`CornerNodes`), at a row whose map is the
live map, the readers return the data of the state:

* the live map read off the row and the corners has the rotation, the pairing and the names of the live map, and its
  colours and shores on the live darts (`readMap_black`, `readMap_shore`);
* at a black dart the incoming host ribbon is that of the state (`hostInOf_eq`), and the walk returns the root and
  the links of its stem (`rootOf_eq`, `stemOf_eq`): the corner, the COPY node of the root and the strips of the stem
  are nodes of the drawing, and every ribbon is a port of two nodes, so the legs of the stem are distinct
  (`chain_legs_nodup`);
* so the moves of tag 0 in the cases B and C at the state and the row are the writers on the data of the state
  (`tag0BCore_eq`, `tag0CCore_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.Record SymPlGH.Record.Direct

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The corner-labelled nodes on the legs of the live darts are the corners of the black darts.** -/
def CornerNodes (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) : Prop :=
  ∀ i < M.count, ∀ v ∈ m.2.2, (∃ b, v.1 = .inl (T.L.corner b)) →
    v.2.head?.map Prod.fst = some (legName (M.name i)) → M.black i = true ∧ v = M.cornerOf T.L hostIn i

variable {T}

/-! ## The corner test -/

/-- A node is a corner of the dart named `o` exactly when it carries a corner label and its first
port is the leg of `o`. -/
theorem isCornerOf_iff (o : ℕ) (v : MacroVertex) :
    isCornerOf (ofTable T) o v = true ↔
      (∃ b, v.1 = .inl (T.L.corner b)) ∧ v.2.head?.map Prod.fst = some (legName o) := by
  unfold isCornerOf hasLabel portAt
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hpos⟩, hp⟩ := h
    refine ⟨?_, ?_⟩
    · rcases hl with hl | hl
      · exact ⟨false, by simpa [ofTable, PhysicalLabels.corner] using hl⟩
      · exact ⟨true, by simpa [ofTable, PhysicalLabels.corner] using hl⟩
    · cases hv : v.2 with
      | nil => rw [hv] at hpos; simp at hpos
      | cons q qs =>
          rw [hv] at hp
          simpa using hp
  · rintro ⟨⟨b, hb⟩, hp⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    cases hv : v.2 with
    | nil => rw [hv] at hp; simp at hp
    | cons q qs =>
        rw [hv] at hp
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hp
        refine ⟨⟨?_, by simp⟩, by simpa using hp⟩
        cases b
        · left; simpa [ofTable, PhysicalLabels.corner] using hb
        · right; simpa [ofTable, PhysicalLabels.corner] using hb

/-- The corner node of a dart is recognised as the corner of its name. -/
theorem cornerOf_isCorner (M : LiveMap) (hostIn : ℕ → ℕ) (i : ℕ) :
    isCornerOf (ofTable T) (M.name i) (M.cornerOf T.L hostIn i) = true := by
  rw [isCornerOf_iff]
  refine ⟨⟨M.shore i, ?_⟩, rfl⟩
  simp [LiveMap.cornerOf, cornerNode, LiveMap.cornerLabel, PhysicalLabels.corner]

/-- **The corner of a black dart is the corner found.** -/
theorem cornerAt_black {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} (hcn : CornerNodes T M m hostIn) {i : ℕ}
    (hi : i < M.count) (hin : M.cornerOf T.L hostIn i ∈ m.2.2) :
    ∃ idx, cornerAt? (ofTable T) m.2.2 (M.name i) = some (idx, M.cornerOf T.L hostIn i) ∧
      m.2.2[idx]? = some (M.cornerOf T.L hostIn i) := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hin
  have hmem : (j, M.cornerOf T.L hostIn i) ∈ (indexed m.2.2).filter fun p => isCornerOf (ofTable T) (M.name i) p.2 :=
    List.mem_filter.mpr ⟨mem_indexed_iff.mpr hj, cornerOf_isCorner M hostIn i⟩
  unfold cornerAt?
  cases hh : ((indexed m.2.2).filter fun p => isCornerOf (ofTable T) (M.name i) p.2).head? with
  | none =>
      rw [List.head?_eq_none_iff] at hh
      rw [hh] at hmem
      exact absurd hmem List.not_mem_nil
  | some p =>
      obtain ⟨hpI, hpt⟩ := List.mem_filter.mp (List.mem_of_mem_head? hh)
      obtain ⟨idx, v⟩ := p
      have hv := mem_indexed_iff.mp hpI
      obtain ⟨hl, hp⟩ := (isCornerOf_iff (M.name i) v).mp hpt
      obtain ⟨-, rfl⟩ := hcn i hi v (List.mem_of_getElem? hv) hl hp
      exact ⟨idx, rfl, hv⟩

/-- **A white dart has no corner.** -/
theorem cornerAt_white {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} (hcn : CornerNodes T M m hostIn) {i : ℕ}
    (hi : i < M.count) (hw : M.black i = false) : cornerAt? (ofTable T) m.2.2 (M.name i) = none := by
  unfold cornerAt?
  cases hh : ((indexed m.2.2).filter fun p => isCornerOf (ofTable T) (M.name i) p.2).head? with
  | none => rfl
  | some p =>
      obtain ⟨hpI, hpt⟩ := List.mem_filter.mp (List.mem_of_mem_head? hh)
      obtain ⟨idx, v⟩ := p
      have hv := mem_indexed_iff.mp hpI
      obtain ⟨hl, hp⟩ := (isCornerOf_iff (M.name i) v).mp hpt
      have := (hcn i hi v (List.mem_of_getElem? hv) hl hp).1
      rw [hw] at this
      exact absurd this (by decide)

/-! ## The live map read at the row -/

section Map

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {step : FieldedCheckerboardStep} {fb sb : ℕ → Bool}

/-- The map read off the state has the dart count of the live map of the schedule. -/
theorem readMap_count (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (vs : List MacroVertex) :
    (readMap (ofTable T) vs step).count = M.count := by
  subst hM; rfl

/-- The map read off the state has the rotation of the live map of the schedule. -/
theorem readMap_rot (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (vs : List MacroVertex) :
    (readMap (ofTable T) vs step).rot = M.rot := by
  subst hM; rfl

/-- The map read off the state has the pairing of the live map of the schedule. -/
theorem readMap_pair (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (vs : List MacroVertex) :
    (readMap (ofTable T) vs step).pair = M.pair := by
  subst hM; rfl

/-- The map read off the state has the names of the live map of the schedule. -/
theorem readMap_name (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (vs : List MacroVertex) :
    (readMap (ofTable T) vs step).name = M.name := by
  subst hM; rfl

/-- On a written state, the map read off the state has the black darts of the live map. -/
theorem readMap_black (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (hcn : CornerNodes T M m hostIn)
    (hcorners : ∀ i ∈ M.blackDarts, M.cornerOf T.L hostIn i ∈ m.2.2) {i : ℕ} (hi : i < M.count) :
    (readMap (ofTable T) m.2.2 step).black i = M.black i := by
  have hn : (readMap (ofTable T) m.2.2 step).name i = M.name i := by rw [readMap_name hM]
  show readBlack (ofTable T) m.2.2 ((readMap (ofTable T) m.2.2 step).name i) = M.black i
  rw [hn, readBlack]
  cases hb : M.black i
  · rw [cornerAt_white hcn hi hb]; rfl
  · obtain ⟨idx, h, -⟩ := cornerAt_black hcn hi (hcorners i ((M.mem_blackDarts i).mpr ⟨hi, hb⟩))
    rw [h]; rfl

/-- On a written state, the shore read at a black dart is its shore. -/
theorem readShore_black (hcn : CornerNodes T M m hostIn) (hcorners : ∀ i ∈ M.blackDarts, M.cornerOf T.L hostIn i ∈ m.2.2)
    {i : ℕ} (hi : i ∈ M.blackDarts) : readShore (ofTable T) m.2.2 (M.name i) = M.shore i := by
  obtain ⟨hlt, -⟩ := (M.mem_blackDarts i).mp hi
  obtain ⟨idx, h, -⟩ := cornerAt_black hcn hlt (hcorners i hi)
  rw [readShore, h]
  have hPQ := T.distinct.PQ
  cases hs : M.shore i
  · simp [hasLabel, ofTable, LiveMap.cornerOf, cornerNode, LiveMap.cornerLabel, hs, hPQ]
  · simp [hasLabel, ofTable, LiveMap.cornerOf, cornerNode, LiveMap.cornerLabel, hs]

/-- On a written state, the host input read at a black dart is its host input. -/
theorem readHostIn_black (hcn : CornerNodes T M m hostIn)
    (hcorners : ∀ i ∈ M.blackDarts, M.cornerOf T.L hostIn i ∈ m.2.2) {i : ℕ} (hi : i ∈ M.blackDarts) :
    readHostIn (ofTable T) m.2.2 (M.name i) = hostIn i := by
  obtain ⟨hlt, -⟩ := (M.mem_blackDarts i).mp hi
  obtain ⟨idx, h, -⟩ := cornerAt_black hcn hlt (hcorners i hi)
  rw [readHostIn, h]
  rfl

/-- On a written state, the corner of a black dart is found among the nodes. -/
theorem cornerIdx_black (hcn : CornerNodes T M m hostIn)
    (hcorners : ∀ i ∈ M.blackDarts, M.cornerOf T.L hostIn i ∈ m.2.2) {i : ℕ} (hi : i ∈ M.blackDarts) :
    ∃ idx, cornerIdx (ofTable T) m.2.2 (M.name i) = idx ∧ m.2.2[idx]? = some (M.cornerOf T.L hostIn i) := by
  obtain ⟨hlt, -⟩ := (M.mem_blackDarts i).mp hi
  obtain ⟨idx, h, hidx⟩ := cornerAt_black hcn hlt (hcorners i hi)
  exact ⟨idx, by rw [cornerIdx, h], hidx⟩

end Map

/-! ## The legs of a stem are distinct -/

/-- Every ribbon name occurs at most twice among the ports of the nodes. -/
theorem count_le_two {m : Macro} (wf : m.WellFormed) (e : ℕ) : (m.2.2.flatMap fun v => v.2.map Prod.fst).count e ≤ 2 := by
  by_cases h : e ∈ m.ribbonNames
  · rw [wf.twice e h]
  · rw [List.count_eq_zero.mpr]
    · omega
    · intro he
      obtain ⟨v, hv, hev⟩ := List.mem_flatMap.mp he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hev
      exact h (wf.ports v hv p hp)

/-- A sublist up to permutation gives a sublist of the flat maps up to permutation. -/
theorem subperm_flatMap {S vs : List MacroVertex} (h : S.Subperm vs) (f : MacroVertex → List ℕ) :
    (S.flatMap f).Subperm (vs.flatMap f) := by
  obtain ⟨l, hp, hs⟩ := h
  exact ⟨l.flatMap f, hp.flatMap_right f, hs.flatMap f⟩

/-- For every name, its occurrences among the legs of a link chain without the last leg, plus its
    occurrences among the legs without the first leg, are at most its occurrences among the ports
    of the link nodes. -/
theorem count_ports_linkNodes (label x : ℕ) : ∀ (r : ℕ) (links : List StripLink),
    (linkLegs r links).dropLast.count x + (linkLegs r links).tail.count x ≤
      ((linkNodes label r links).flatMap fun v => v.2.map Prod.fst).count x
  | _, [] => by simp [linkLegs]
  | r, (y₁,y₂,nx,fr) :: rest => by
      have ih := count_ports_linkNodes label x nx rest
      have hc := linkLegs_eq_cons_tail nx rest
      have hd : (linkLegs r ((y₁,y₂,nx,fr) :: rest)).dropLast = r :: (linkLegs nx rest).dropLast := by
        simp only [linkLegs]
        rw [hc, List.dropLast_cons_cons]
      have ht : (linkLegs r ((y₁,y₂,nx,fr) :: rest)).tail = linkLegs nx rest := by simp [linkLegs]
      rw [hd, ht, linkNodes, List.flatMap_cons, List.count_append, List.count_cons]
      conv_lhs => rw [hc, List.count_cons]
      have hnode : (if r == x then 1 else 0) + (if nx == x then 1 else 0) ≤
          ((if fr then stripNode label r y₁ y₂ nx else stripNode label nx y₁ y₂ r).2.map Prod.fst).count x := by
        cases fr <;> simp [stripNode, List.count_cons] <;> split_ifs <;> omega
      have e1 : (linkLegs nx rest).tail.count x + (if nx == x then 1 else 0) +
          (linkLegs nx rest).dropLast.count x = (linkLegs nx rest).dropLast.count x +
            (linkLegs nx rest).tail.count x + (if nx == x then 1 else 0) := by omega
      rw [← hc]
      omega

/-- **The legs of a stem are distinct and the stem is shorter than the drawing**, when its corner, the COPY node of
its root and its strips are nodes of a well-formed drawing. -/
theorem chain_legs_nodup {m : Macro} (wf : m.WellFormed) (label r₀ : ℕ) (links : List StripLink)
    (cornerN copyN : MacroVertex) (hS : (cornerN :: copyN :: linkNodes label r₀ links).Subperm m.2.2)
    (hcr : linkEnd r₀ links ∈ cornerN.2.map Prod.fst) (hcp : r₀ ∈ copyN.2.map Prod.fst) :
    (linkLegs r₀ links).Nodup ∧ links.length + 1 ≤ m.2.2.length := by
  refine ⟨List.nodup_iff_count_le_one.mpr fun x => ?_, ?_⟩
  · have h1 := (subperm_flatMap hS fun v => v.2.map Prod.fst).count_le x
    have h2 := count_le_two wf x
    have h3 := count_ports_linkNodes label x r₀ links
    simp only [List.flatMap_cons, List.count_append] at h1
    have hcr' : (if linkEnd r₀ links == x then 1 else 0) ≤ (cornerN.2.map Prod.fst).count x := by
      split_ifs with h
      · simp only [beq_iff_eq] at h
        subst h
        exact List.count_pos_iff.mpr hcr
      · exact Nat.zero_le _
    have hcp' : (if r₀ == x then 1 else 0) ≤ (copyN.2.map Prod.fst).count x := by
      split_ifs with h
      · simp only [beq_iff_eq] at h
        subst h
        exact List.count_pos_iff.mpr hcp
      · exact Nat.zero_le _
    -- the count of the legs from the head and from the last leg
    have hl1 : (linkLegs r₀ links).count x = (if r₀ == x then 1 else 0) + (linkLegs r₀ links).tail.count x := by
      conv_lhs => rw [linkLegs_eq_cons_tail r₀ links, List.count_cons]
      omega
    have hne : linkLegs r₀ links ≠ [] := by rw [linkLegs_eq_cons_tail]; exact List.cons_ne_nil _ _
    have hlast : (linkLegs r₀ links).getLast hne = linkEnd r₀ links := by
      rw [List.getLast_eq_getElem, linkEnd_eq, List.getD_eq_getElem?_getD]
      have hl : (linkLegs r₀ links).length = links.length + 1 := by rw [linkLegs_eq]; simp
      simp only [hl, Nat.add_sub_cancel]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hl2 : (linkLegs r₀ links).count x = (linkLegs r₀ links).dropLast.count x +
        (if linkEnd r₀ links == x then 1 else 0) := by
      conv_lhs => rw [← List.dropLast_append_getLast hne, List.count_append, hlast]
      simp [List.count_cons]
    omega
  · have := hS.length_le
    simp only [List.length_cons] at this
    have hl : (linkNodes label r₀ links).length = links.length := by
      rw [linkNodes_eq]; simp
    omega

/-! ## The stems of the black darts -/

section Written

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}

/-- The corner of every black dart is a node of the state. -/
theorem corners_mem (W : WrittenData T M m hostIn legs physical old root stem fringe) :
    ∀ i ∈ M.blackDarts, M.cornerOf T.L hostIn i ∈ m.2.2 := by
  intro i hi
  refine W.nodes.symm.subset ?_
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
  exact List.mem_map_of_mem hi

/-- The copy node at the vertex of a black dart is a node of the state. -/
theorem copy_mem (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts) :
    copyNode T.L (legs (M.vertex i)) ∈ m.2.2 := by
  refine W.nodes.symm.subset ?_
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
  exact List.mem_map_of_mem (W.coloured.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1)

/-- The root of a black dart is a leg of its copy node. -/
theorem root_mem_legs (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts) :
    root i ∈ (copyNode T.L (legs (M.vertex i))).2.map Prod.fst := by
  have p := W.copyLegs (M.vertex i) (W.coloured.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1)
  have mem : root i ∈ legs (M.vertex i) :=
    p.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨hi, by simp⟩))
  simpa [copyNode] using mem

/-- The stem link nodes of a black dart are physical nodes of the state. -/
theorem stem_sublist (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts) :
    (linkNodes (T.strip (M.shore i)) (root i) (stem i)).Subperm physical := by
  refine List.Subperm.trans ?_ W.phys.symm.subperm
  refine (List.Sublist.subperm ?_)
  refine (List.sublist_append_left (linkNodes (T.strip (M.shore i)) (root i) (stem i))
    ((fringe i).flatMap (FringeLeaf.nodes T))).trans ?_
  rw [List.flatMap_def]
  exact List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun j => linkNodes (T.strip (M.shore j)) (root j)
    (stem j) ++ (fringe j).flatMap (FringeLeaf.nodes T)) hi)

/-- The region of a black dart, its corner, copy node, stem and fringe, is a sublist of the nodes up
to permutation. -/
theorem region_subperm (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) :
    (M.cornerOf T.L hostIn i :: copyNode T.L (legs (M.vertex i)) ::
      linkNodes (T.strip (M.shore i)) (root i) (stem i)).Subperm m.2.2 := by
  refine List.Subperm.trans ?_ W.nodes.symm.subperm
  have h1 : [M.cornerOf T.L hostIn i].Subperm (M.corners T.L hostIn) :=
    (List.singleton_sublist.mpr (List.mem_map_of_mem hi)).subperm
  have h2 : [copyNode T.L (legs (M.vertex i))].Subperm (M.copies T.L legs) :=
    (List.singleton_sublist.mpr (List.mem_map_of_mem (f := fun v => copyNode T.L (legs v))
      (W.coloured.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1))).subperm
  have h3 := stem_sublist W hi
  have h4 := (h1.append h2).append h3
  refine h4.trans ?_
  refine List.Sublist.subperm ?_
  simp only [List.map_nil, List.append_nil]
  exact (List.sublist_append_left _ _)

/-- **At a black dart the walk returns the root and the links of the stem**, and the COPY node of the root is the
node on the root other than the node the walk leaves. -/
theorem stemWalk_black (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (hcn : CornerNodes T M m hostIn) {i : ℕ} (hi : i ∈ M.blackDarts) :
    ∃ c' ic, stemWalk (ofTable T) m.2.2 (M.name i) = (root i, c', stem i, true) ∧
      portNode? m.2.2 (root i) c' = some (ic, copyNode T.L (legs (M.vertex i))) := by
  have hcorners := corners_mem W
  obtain ⟨idx, hidx, hc⟩ := cornerIdx_black hcn hcorners hi
  have hshore := readShore_black hcn hcorners hi
  have hend := W.ends i hi
  obtain ⟨ic, hic⟩ := List.mem_iff_getElem?.mp (copy_mem W hi)
  have hS := region_subperm W hi
  obtain ⟨hlegs, hlen⟩ := chain_legs_nodup W.wf _ (root i) (stem i) _ _ hS
    (by rw [hend]; simp [LiveMap.cornerOf, cornerNode]) (root_mem_legs W hi)
  have hcopyL : hasLabel (T.strip (M.shore i)) (copyNode T.L (legs (M.vertex i))) = false := by
    have := (T.stripDistinct.2 (M.shore i)).1
    simp [hasLabel, copyNode, Ne.symm this]
  have hcl : hasLabel (T.strip (M.shore i)) (M.cornerOf T.L hostIn i) = false := by
    have h := T.stripDistinct.2 (M.shore i)
    cases hs : M.shore i <;> simp [hasLabel, LiveMap.cornerOf, cornerNode, LiveMap.cornerLabel, hs] <;>
      rw [hs] at h <;> tauto
  have hcne : M.cornerOf T.L hostIn i ≠ copyNode T.L (legs (M.vertex i)) := by
    intro e
    have := congrArg Prod.fst e
    simp only [LiveMap.cornerOf, cornerNode, copyNode, LiveMap.cornerLabel, Sum.inl.injEq] at this
    have hd := T.distinct
    split_ifs at this
    · exact hd.copyQ this.symm
    · exact hd.copyP this.symm
  have hnodes : ∀ v ∈ linkNodes (T.strip (M.shore i)) (root i) (stem i), v ∈ m.2.2 := fun v hv =>
    hS.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
  obtain ⟨c', v', hc', hr', hne', hw⟩ := walkFrom_chain (count_le_two W.wf) hic (root_mem_legs W hi) hcopyL (stem i)
    idx _ hc (by rw [hend]; simp [LiveMap.cornerOf, cornerNode]) hcl hcne hnodes hlegs hlen
  have hsw : stemWalk (ofTable T) m.2.2 (M.name i) = (root i, c', stem i, true) := by
    rw [stemWalk, hshore, ofTable_strip, hidx, ← hw, hend]
  have hneq : c' ≠ ic := by
    intro e
    rw [e, hic] at hc'
    exact hne' (Option.some.inj hc').symm
  exact ⟨c', ic, hsw, portNode?_eq hc' hic hneq hr' (root_mem_legs W hi) (count_le_two W.wf (root i))⟩

/-- **At a black dart the walk returns the root and the links of the stem.** -/
theorem stem_black (W : WrittenData T M m hostIn legs physical old root stem fringe) (hcn : CornerNodes T M m hostIn)
    {i : ℕ} (hi : i ∈ M.blackDarts) :
    readRoot (ofTable T) m.2.2 (M.name i) = root i ∧ readStem (ofTable T) m.2.2 (M.name i) = stem i := by
  obtain ⟨c', ic, hsw, -⟩ := stemWalk_black W hcn hi
  exact ⟨by rw [readRoot, hsw], by rw [readStem, hsw]⟩

/-- **At a black dart the legs read are the COPY legs of its vertex.** -/
theorem legs_black (W : WrittenData T M m hostIn legs physical old root stem fringe) (hcn : CornerNodes T M m hostIn)
    {i : ℕ} (hi : i ∈ M.blackDarts) : readLegs (ofTable T) m.2.2 (M.name i) = legs (M.vertex i) := by
  obtain ⟨c', ic, hsw, hp⟩ := stemWalk_black W hcn hi
  rw [readLegs, hsw]
  simp only
  rw [hp]
  simp [copyNode, Function.comp_def]

end Written

end SymPlGH.Record.Direct.CoreProg
