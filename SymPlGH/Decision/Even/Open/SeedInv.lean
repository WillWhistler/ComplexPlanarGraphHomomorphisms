module

public import SymPlGH.Decision.Even.Open.SeedTotal
public import SymPlGH.Decision.Even.Open.MarkInv
public import SymPlGH.Decision.Even.Open.TreeReroot

/-!
# The invariant of the seed state

Theorem 42.1 (the exterior is coloured white; a terminal has a white exterior corner between consecutive legs
leading from its COPY tree to the black hosts, where a physical leg is split off and run through that corner
to the boundary; at the entrance every bounded old coupon is allowed), with the incidence description of
Section 14 (`StateInv`).

The seed state of a good seed map has the invariant of the open state, given the selector data
(`SeedMap.stateInv`): its records are those of the seed map; the corner of the dart `(v, i)` is black for even `i`
(`SeedMap.state_black`), so the contour of the root tree of a vertex reads, from its root, the contents of its white
corners and the leaves of its black corners in turn (`SeedMap.items_state`); the trees are well formed with the words of
their legs; the leaves are the names of the black corners and the two marks, each once; every inner region map and the
two maps of the outer region on the intervals between the marks are plane (`SeedMap.outer_plane`). The outer reading
holds each mark once and the outer region has no tree piece (`SeedMap.marksOnce_state`, `SeedMap.rootsFirst_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

/-! ### Lists read in pairs -/

/-- Flattening the images of `range (2 n + 1)` groups them in pairs with the last one alone. -/
theorem flatten_range_pairs {α : Type} (h : ℕ → List α) : ∀ n : ℕ,
    ((List.range (2 * n + 1)).map h).flatten =
      ((List.range n).flatMap fun i => h (2 * i) ++ h (2 * i + 1)) ++ h (2 * n)
  | 0 => by simp
  | n + 1 => by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, List.range_succ, List.range_succ, List.map_append,
        List.map_append, List.flatten_append, List.flatten_append, flatten_range_pairs h n, List.range_succ,
        List.flatMap_append]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_assoc]
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring]

/-- The flat map of singletons is the map. -/
theorem flatMap_singleton_eq_map {α β : Type} (f : α → β) : ∀ l : List α, l.flatMap (fun a => [f a]) = l.map f
  | [] => rfl
  | a :: l => by simp [flatMap_singleton_eq_map f l]

/-- Two groupings of a run of blocks `B_i A_{i+1} L_{i+1}` and `A_{i+1} L_{i+1} B_{i+1}`. -/
theorem blocks_regroup {α : Type} (A B : ℕ → List α) (L : ℕ → α) : ∀ (n : ℕ) (T : List α),
    ((List.range n).flatMap fun i => ((if i = 0 then [] else B i) ++ A (i + 1)) ++ [L (i + 1)]) ++
        ((if n = 0 then [] else B n) ++ T) =
      ((List.range n).flatMap fun i => A (i + 1) ++ ([L (i + 1)] ++ B (i + 1))) ++ T
  | 0, T => by simp
  | n + 1, T => by
      have ih := blocks_regroup A B L n (A (n + 1) ++ ([L (n + 1)] ++ (B (n + 1) ++ T)))
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
        List.flatMap_singleton]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, List.append_assoc] at ih ⊢
      exact ih

/-- Taking until the first `a` from `X ++ a :: Y` with `a ∉ X` gives `X`. -/
theorem takeWhile_ne_append {α : Type} [DecidableEq α] {a : α} : ∀ {X : List α} (Y : List α), a ∉ X →
    (X ++ a :: Y).takeWhile (fun x => decide (x ≠ a)) = X
  | [], Y, _ => by simp
  | x :: X, Y, h => by
      have hx : x ≠ a := fun e => h (e ▸ List.mem_cons_self)
      have hX : a ∉ X := fun h' => h (List.mem_cons_of_mem _ h')
      simp only [List.cons_append, List.takeWhile_cons, ne_eq, hx, not_false_eq_true, decide_true, ↓reduceIte,
        takeWhile_ne_append Y hX]

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {Kt : OpenKit} (EK : EntKit Kt)
  (vcp : V → VCoupon)

/-! ### The corners of the seed state -/

/-- The dart `(v, j)`, read modulo the degree. -/
def dartMod (v : V) (j : ℕ) : SM.D :=
  ⟨v, ⟨j % (2 * SM.half v), Nat.mod_lt _ (by have := SM.half_pos v; omega)⟩⟩

/-- The remaining darts of a vertex are the darts after the root. -/
theorem rest_eq (v : V) : SM.rest v = (List.range (2 * SM.half v - 1)).map fun j => SM.dartMod v (j + 1) := by
  apply List.ext_getElem
  · simp [rest]
  · intro j h₁ h₂
    have hj : j + 1 < 2 * SM.half v := by simp [rest] at h₁; omega
    simp only [rest, List.getElem_map, List.getElem_tail, List.getElem_finRange, List.getElem_range, dartMod]
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    simp [Nat.mod_eq_of_lt hj]

/-- **The corner of the dart `(v, i)` is black for even `i`.** -/
theorem state_black (hG : SM.Good) (d : SM.D) : (SM.state EK vcp).black d = decide (d.2.val % 2 = 0) := by
  show SM.colour (SM.S.left d) = _
  rw [SM.colour_left, SM.colour_eq hG]
  rcases Nat.mod_two_eq_zero_or_one d.2.val with h | h <;> simp [h]

/-- The corner items of an odd dart are its segment. -/
theorem cornerItems_odd (hG : SM.Good) {d : SM.D} (hd : d.2.val % 2 = 1) :
    (SM.state EK vcp).cornerItems d = SM.segOf EK vcp d := by
  unfold OState.cornerItems
  rw [SM.state_black EK vcp hG]
  simp only [show ¬ d.2.val % 2 = 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The corner items of an even dart are its corner name. -/
theorem cornerItems_even (hG : SM.Good) {d : SM.D} (hd : d.2.val % 2 = 0) :
    (SM.state EK vcp).cornerItems d = [Sum.inr (SM.cnm d)] := by
  unfold OState.cornerItems
  rw [SM.state_black EK vcp hG]
  simp only [hd, decide_true, ↓reduceIte]
  rfl

/-- At an odd position `2 i + 1` in range, `dartMod` gives the dart of the vertex with that index. -/
theorem dartMod_white (v : V) {i : ℕ} (hi : i < SM.half v) :
    SM.dartMod v (2 * i + 1) = ⟨v, ⟨2 * i + 1, by omega⟩⟩ :=
  Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.mod_eq_of_lt (by omega))))

/-- The black darts of a vertex are its strip darts. -/
theorem dartMod_black (v : V) (i : ℕ) : SM.dartMod v (2 * i + 1 + 1) = SM.stripDart v (i + 1) :=
  Sigma.ext rfl (heq_of_eq (Fin.ext (by simp only [dartMod, stripDart]; congr 1)))

/-- The segment of a white dart is the strips on its two sides. -/
theorem segOf_white (v : V) {i : ℕ} (hi : i + 1 < SM.half v) :
    SM.segOf EK vcp (SM.dartMod v (2 * i + 1)) =
      (if i = 0 then [] else (SM.stripB EK vcp v i).map Sum.inl) ++ (SM.stripA EK vcp v (i + 1)).map Sum.inl := by
  rw [SM.dartMod_white v (by omega)]
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : SM.cornerIdx (⟨v, ⟨2 * i + 1, by omega⟩⟩ : SM.D) = i + 1 := by simp only [cornerIdx]; omega
  simp only [segOf, h1, ↓reduceIte, h2, cornerLegs, show i + 1 ≠ SM.half v by omega, Nat.add_sub_cancel,
    List.append_nil, List.map_append]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [h0]

/-- The segment of the top dart is the last strip, the decoder legs and the mark. -/
theorem segOf_top (v : V) :
    SM.segOf EK vcp (SM.dartMod v (2 * (SM.half v - 1) + 1)) =
      (if SM.half v - 1 = 0 then [] else (SM.stripB EK vcp v (SM.half v - 1)).map Sum.inl) ++
        ((SM.decLegs Kt vcp v).map Sum.inl ++ (SM.markOf v).map Sum.inr) := by
  have hm := SM.half_pos v
  rw [SM.dartMod_white v (by omega)]
  have h1 : (2 * (SM.half v - 1) + 1) % 2 = 1 := by omega
  have h2 : SM.cornerIdx (⟨v, ⟨2 * (SM.half v - 1) + 1, by omega⟩⟩ : SM.D) = SM.half v := by
    simp only [cornerIdx]; omega
  simp only [segOf, h1, ↓reduceIte, h2, cornerLegs, List.map_append, List.append_assoc]
  by_cases h0 : SM.half v = 1
  · simp [h0]
  · simp [h0, show SM.half v - 1 ≠ 0 by omega]

/-- The items of the tree at `v` are its strip names, leaf names and decoder legs in order. -/
theorem tree_items (v : V) : (SM.tree EK vcp v).items =
    ((List.range (SM.half v - 1)).flatMap fun i => (SM.stripA EK vcp v (i + 1)).map Sum.inl ++
      ([Sum.inr (SM.leafName v (i + 1))] ++ (SM.stripB EK vcp v (i + 1)).map Sum.inl)) ++
    ((SM.decLegs Kt vcp v).map Sum.inl ++ (SM.markOf v).map Sum.inr) := by
  simp only [tree, CTree.items, CForest.items_ofList, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [flatMap_singleton_eq_map]

/-- **The contour of a root tree reads its corners in turn** (Section 14, the corner-leaf invariant): from its root, the
contents of the white corners and the leaves of the black corners. -/
theorem items_state (hG : SM.Good) (v : V) :
    (SM.tree EK vcp v).items = ((SM.rest v).map (SM.state EK vcp).cornerItems).flatten := by
  obtain ⟨n, hn⟩ : ∃ n, SM.half v = n + 1 := ⟨SM.half v - 1, by have := SM.half_pos v; omega⟩
  rw [SM.rest_eq v, List.map_map, show 2 * SM.half v - 1 = 2 * n + 1 by omega, flatten_range_pairs]
  have e₁ : ∀ i ∈ List.range n, ((SM.state EK vcp).cornerItems ∘ fun j => SM.dartMod v (j + 1)) (2 * i) ++
      ((SM.state EK vcp).cornerItems ∘ fun j => SM.dartMod v (j + 1)) (2 * i + 1) =
      ((if i = 0 then [] else (SM.stripB EK vcp v i).map Sum.inl) ++ (SM.stripA EK vcp v (i + 1)).map Sum.inl) ++
        [Sum.inr (SM.leafName v (i + 1))] := by
    intro i hi
    have hi' := List.mem_range.mp hi
    simp only [Function.comp_apply]
    rw [SM.cornerItems_odd EK vcp hG (by rw [SM.dartMod_white v (by omega)]; show (2 * i + 1) % 2 = 1; omega),
      SM.segOf_white EK vcp v (by omega), SM.cornerItems_even EK vcp hG
        (by rw [SM.dartMod_black]; exact SM.stripDart_even v _), SM.dartMod_black]
    rfl
  have e₂ : ((SM.state EK vcp).cornerItems ∘ fun j => SM.dartMod v (j + 1)) (2 * n) =
      (if n = 0 then [] else (SM.stripB EK vcp v n).map Sum.inl) ++
        ((SM.decLegs Kt vcp v).map Sum.inl ++ (SM.markOf v).map Sum.inr) := by
    simp only [Function.comp_apply]
    have hseg := SM.segOf_top EK vcp v
    rw [hn, Nat.add_sub_cancel] at hseg
    rw [SM.cornerItems_odd EK vcp hG (by rw [SM.dartMod_white v (by omega)]; show (2 * n + 1) % 2 = 1; omega),
      hseg]
  rw [List.flatMap_congr e₁, e₂]
  have hr := blocks_regroup (fun i => (SM.stripA EK vcp v i).map Sum.inl) (fun i => (SM.stripB EK vcp v i).map Sum.inl)
    (fun i => (Sum.inr (SM.leafName v i) : Item)) n
    ((SM.decLegs Kt vcp v).map Sum.inl ++ (SM.markOf v).map Sum.inr)
  beta_reduce at hr
  rw [hr, SM.tree_items EK vcp v, hn, Nat.add_sub_cancel]

/-! ### The root trees -/

/-- The leaves of the tree of a vertex are its leaf names followed by its mark. -/
theorem tree_leaves (v : V) : (SM.tree EK vcp v).leaves =
    ((List.range (SM.half v - 1)).map fun i => SM.leafName v (i + 1)) ++ SM.markOf v := by
  simp only [tree, CTree.leaves, CForest.leaves_ofList, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [flatMap_singleton_eq_map, flatMap_singleton_eq_map, List.map_id']

/-- The tree of a vertex with chain grades is well formed. -/
theorem tree_wf {letters : List ℕ} (laws : EK.Laws letters) (v : V)
    (hg : ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) :
    (SM.tree EK vcp v).WF (Kt.strand (SM.shore v)) letters := by
  simp only [tree, CTree.WF]
  rw [CForest.WF_ofList]
  intro t ht
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ht
  rcases ht with (⟨i, hi, rfl⟩ | rfl) | ⟨k, -, rfl⟩
  · obtain ⟨h₁, h₂⟩ := hg.range (i + 1) (by omega) (by omega)
    refine ⟨by rw [SM.length_stripA EK vcp v, dualWord_length], by rw [SM.length_stripB EK vcp v, dualWord_length],
      onWord_dualWord fun x hx => laws.letters _ _ h₁ h₂ x hx, trivial⟩
  · simp [CTree.WF, decLegs, OpenKit.strand]
  · trivial

/-- The word of the tree of a vertex is the letters of its legs. -/
theorem tree_word (v : V) :
    (SM.tree EK vcp v).word (Kt.strand (SM.shore v)) = (SM.tree EK vcp v).legs.map (SM.ltr EK vcp) := by
  simp only [tree, CTree.word, CTree.legs, CForest.word_ofList, CForest.legs_ofList, List.map_flatMap]
  refine List.flatMap_congr fun t ht => ?_
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ht
  rcases ht with (⟨i, hi, rfl⟩ | rfl) | ⟨k, -, rfl⟩
  · simp only [CTree.word, CTree.legs, List.nil_append, List.map_append, dualWord_involutive]
    rw [SM.ltr_stripA EK vcp v (by omega) (by omega), SM.ltr_stripB EK vcp v (by omega) (by omega)]
  · simp only [CTree.word, CTree.legs, OpenKit.strand]
    rw [SM.ltr_decLegs EK vcp v]
  · simp [CTree.word, CTree.legs]

/-- The decoders of the tree of a vertex are among the decoders of its shore. -/
theorem tree_decsIn {decs : Bool → List ℕ} (hdec : ∀ v, (vcp v).dec ∈ decs (SM.shore v)) (v : V) :
    (SM.tree EK vcp v).DecsIn (decs (SM.shore v)) := by
  simp only [tree, CTree.DecsIn]
  rw [CForest.DecsIn_ofList]
  intro t ht
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ht
  rcases ht with (⟨i, hi, rfl⟩ | rfl) | ⟨k, -, rfl⟩
  · simp [CTree.DecsIn]
  · exact hdec v
  · simp [CTree.DecsIn]

/-- The marks of a vertex are the first mark at the first port and the second mark at a distinct
    second port. -/
theorem mem_markOf {v : V} {k : ℕ} (h : k ∈ SM.markOf v) :
    (v = SM.port₁ ∧ k = markOne) ∨ (v = SM.port₂ ∧ v ≠ SM.port₁ ∧ k = markTwo) := by
  unfold markOf at h
  split_ifs at h with h₁ h₂
  · exact Or.inl ⟨h₁, by simpa using h⟩
  · exact Or.inr ⟨h₂, h₁, by simpa using h⟩
  · simp at h

/-- The marks of a vertex are distinct. -/
theorem markOf_nodup (v : V) : (SM.markOf v).Nodup := by
  unfold markOf
  split_ifs <;> simp

/-- In a good seed map, the second port carries the second mark. -/
theorem markOf_port₂ (hG : SM.Good) : SM.markOf SM.port₂ = [markTwo] := by
  simp [markOf, Ne.symm hG.ports_ne]

/-- No leaf name is a mark. -/
theorem leafName_ne_mark (v w : V) (i : ℕ) {k : ℕ} (hk : k ∈ SM.markOf w) : SM.leafName v i ≠ k :=
  SM.cnm_ne_mark _ hk

/-- **The leaves of the root trees are distinct**: the names of the black corners after the roots and the two marks. -/
theorem leaves_nodup :
    ((Finset.univ.toList : List V).flatMap fun v => (SM.tree EK vcp v).leaves).Nodup := by
  simp only [SM.tree_leaves EK vcp]
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => List.nodup_append.mpr ⟨List.nodup_range.map_on fun i hi i' hi' h => ?_, SM.markOf_nodup v,
    fun a ha b hb e => ?_⟩, (Finset.nodup_toList _).pairwise_of_forall_ne fun v _ w _ hne => ?_⟩
  · have hi := List.mem_range.mp hi
    have hi' := List.mem_range.mp hi'
    have := SM.stripDart_injective v (by omega) (by omega) (SM.cnm_injective h)
    omega
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    exact SM.leafName_ne_mark v v _ hb e
  · rw [Function.onFun, List.disjoint_left]
    intro n hn hn'
    rcases List.mem_append.mp hn with hn | hn <;> rcases List.mem_append.mp hn' with hn' | hn'
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hn
      obtain ⟨i', -, e⟩ := List.mem_map.mp hn'
      exact hne (congrArg Sigma.fst (SM.cnm_injective e)).symm
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hn
      exact SM.leafName_ne_mark v w _ hn' rfl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hn'
      exact SM.leafName_ne_mark w v _ hn rfl
    · rcases SM.mem_markOf hn with ⟨h₁, rfl⟩ | ⟨h₁, h₂, rfl⟩ <;>
        rcases SM.mem_markOf hn' with ⟨h₁', e⟩ | ⟨h₁', h₂', e⟩
      · exact hne (h₁.trans h₁'.symm)
      · exact absurd e (by simp [markOne, markTwo])
      · exact absurd e (by simp [markOne, markTwo])
      · exact hne (h₁.trans h₁'.symm)

/-- The vertices carrying a mark are the ports, on the shore `L`. -/
theorem marks_left (hG : SM.Good) (v : V)
    (h : Sum.inr markOne ∈ (SM.tree EK vcp v).items ∨ Sum.inr markTwo ∈ (SM.tree EK vcp v).items) :
    SM.shore v = false := by
  have hl : ∀ k, Sum.inr k ∈ (SM.tree EK vcp v).items → k ∈ (SM.tree EK vcp v).leaves := fun k hk => by
    rw [CTree.leaves_eq_items]
    exact List.mem_filterMap.mpr ⟨_, hk, rfl⟩
  have hm : ∀ k, k = markOne ∨ k = markTwo → k ∈ (SM.tree EK vcp v).leaves → SM.shore v = false := by
    intro k hk hk'
    rw [SM.tree_leaves EK vcp v] at hk'
    rcases List.mem_append.mp hk' with hk' | hk'
    · obtain ⟨i, -, e⟩ := List.mem_map.mp hk'
      rcases hk with rfl | rfl
      · exact absurd e (SM.cnm_ne_markOne _)
      · exact absurd e (SM.cnm_ne_markTwo _)
    · rcases SM.mem_markOf hk' with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
      · exact hG.port₁_L
      · exact hG.port₂_L
  rcases h with h | h
  · exact hm _ (Or.inl rfl) (hl _ h)
  · exact hm _ (Or.inr rfl) (hl _ h)

/-! ### The regions of the seed state -/

/-- A mark is read only at the top corner of a vertex carrying it. -/
theorem mark_mem_segOf {d : SM.D} {k : ℕ} (h : Sum.inr k ∈ SM.segOf EK vcp d) :
    d = SM.topCorner d.1 ∧ k ∈ SM.markOf d.1 := by
  unfold segOf at h
  split_ifs at h with h₁ h₂
  · simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, false_or] at h
    obtain ⟨k', hk', e⟩ := h
    cases e
    refine ⟨?_, hk'⟩
    obtain ⟨v, i⟩ := d
    have := i.isLt
    simp only [cornerIdx] at h₂ h₁
    simp only [topCorner, Sigma.mk.injEq, heq_eq_eq, true_and]
    ext
    simp only
    omega
  · simp at h
  · simp at h

/-- **The marks are read at the top corners of the ports.** -/
theorem mark_corner {d : SM.D} {k : ℕ} (h : Sum.inr k ∈ SM.segOf EK vcp d) :
    (d = SM.topCorner SM.port₁ ∧ k = markOne) ∨ (d = SM.topCorner SM.port₂ ∧ k = markTwo) := by
  obtain ⟨hd, hk⟩ := SM.mark_mem_segOf EK vcp h
  rcases SM.mem_markOf hk with ⟨hv, rfl⟩ | ⟨hv, -, rfl⟩
  · exact Or.inl ⟨hd.trans (congrArg SM.topCorner hv), rfl⟩
  · exact Or.inr ⟨hd.trans (congrArg SM.topCorner hv), rfl⟩

/-- The segment of the top corner of the second port is its legs and the second mark. -/
theorem segOf_top₂ (hG : SM.Good) : SM.segOf EK vcp (SM.topCorner SM.port₂) =
    (SM.legsOf EK vcp (SM.topCorner SM.port₂)).map Sum.inl ++ [Sum.inr markTwo] := by
  simp only [segOf, legsOf, SM.topCorner_odd, ↓reduceIte, SM.cornerIdx_top, SM.topCorner_fst, SM.markOf_port₂ hG,
    List.map_cons, List.map_nil]

/-- No dart of a white face is an outer dart. -/
theorem white_not_outer (hG : SM.Good) {ds : List SM.D} (hds : ds ∈ SM.whites) {d : SM.D} (hd : d ∈ ds) :
    d ∉ SM.outer := by
  intro h
  have := hG.records.faceNodup
  rw [List.flatten_append, List.flatten_append] at this
  exact (List.nodup_append.mp this).2.2 d (List.mem_append_right _ (List.mem_flatten.mpr ⟨ds, hds, hd⟩)) d
    (by simpa using h) rfl

/-- **The inner white faces read no mark.** -/
theorem reading_no_mark (hG : SM.Good) {ds : List SM.D} (hds : ds ∈ SM.whites) (k : ℕ) :
    Sum.inr k ∉ (SM.state EK vcp).deco.reading ds := by
  rw [SM.reading_eq EK vcp ds]
  intro h
  obtain ⟨y, hy, hk⟩ := List.mem_flatMap.mp h
  have hr := SM.mem_readCorners hy
  rcases SM.mark_corner EK vcp hk with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact SM.white_not_outer hG hds hr (SM.mem_readCorners hG.top₁)
  · exact SM.white_not_outer hG hds hr (SM.mem_readCorners hG.top₂)

/-- **The inner region maps are plane.** -/
theorem region_mem (hG : SM.Good) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
    (hJ : ∀ s j, 1 ≤ j → j ≤ EK.N → PM.mem (EK.str s j ++ (WordNode.dualWord (EK.str s 1) ++
      WordNode.dualWord (EK.str s (predGrade EK.N j)))) (EK.jn s j))
    (hB : ∀ v, PM.mem (WordNode.dualWord (EK.str (SM.shore v) (vcp v).grade) ++ Kt.decWord (SM.shore v) (vcp v).dec)
      (vcp v).B)
    (hE : PM.mem (EK.str true 1 ++ EK.str false 1) EK.edge)
    (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) :
    ∀ w ∈ (SM.state EK vcp).whites,
      PM.mem ((SM.state EK vcp).legWord (itemLegs ((SM.state EK vcp).deco.reading w.ds))) w.R := by
  intro w hw
  obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hw
  show PM.mem ((itemLegs ((SM.state EK vcp).deco.reading ds)).map (SM.ltr EK vcp))
    (SM.regionOf EK vcp (SM.readCorners ds))
  rw [SM.reading_eq EK vcp ds, SM.itemLegs_flatMap]
  have hc := SM.readCorners_cycle (hG.records.whiteCycle ds hds).1
  refine SM.regionOf_mem EK vcp PM hJ hB hE hg _
    (hc.even_length (sh := fun y : SM.D => SM.shore y.1) SM.shore_psi) fun pr hpr => ?_
  obtain ⟨h1, h2, h3, h4, -⟩ :=
    SM.allPairs_shape hG pr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨ds, hds, hpr⟩))
  exact ⟨h1, h2, h3, h4⟩

/-! ### The outer region of the seed state -/

/-- The last outer corner is the top corner of the first port. -/
theorem outerCorners_last (hG : SM.Good) : ∃ L, SM.outerCorners = L ++ [SM.topCorner SM.port₁] := by
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hG.top₁
  have hnd := SM.readCorners_nodup (hG.records.outerCycle SM.outer (List.mem_singleton_self _)).1
  have hy₁ : SM.topCorner SM.port₁ ∉ L₁ := by
    intro h; rw [hL] at hnd
    exact (List.nodup_append.mp hnd).2.2 _ h _ List.mem_cons_self rfl
  have hidx : (SM.readCorners SM.outer).idxOf (SM.topCorner SM.port₁) = L₁.length := by
    rw [hL, List.idxOf_append_of_notMem hy₁, List.idxOf_cons_self, Nat.add_zero]
  refine ⟨L₂ ++ L₁, ?_⟩
  unfold outerCorners
  rw [hidx, hL, show L₁ ++ SM.topCorner SM.port₁ :: L₂ = (L₁ ++ [SM.topCorner SM.port₁]) ++ L₂ by simp,
    show L₁.length + 1 = (L₁ ++ [SM.topCorner SM.port₁]).length by simp, List.rotate_append_length_eq]
  simp

/-- The outer corners are distinct. -/
theorem outerCorners_nodup (hG : SM.Good) : SM.outerCorners.Nodup :=
  (List.nodup_rotate).mpr (SM.readCorners_nodup (hG.records.outerCycle SM.outer (List.mem_singleton_self _)).1)

/-- **The outer region read from the first mark**: the corners before the top corner of the second port, that corner,
the corners after it, and the top corner of the first port last. -/
theorem outerCorners_split (hG : SM.Good) : ∃ A B : List SM.D,
    SM.outerCorners = A ++ SM.topCorner SM.port₂ :: (B ++ [SM.topCorner SM.port₁]) ∧
      SM.topCorner SM.port₁ ∉ A ∧ SM.topCorner SM.port₂ ∉ A ∧ SM.topCorner SM.port₁ ∉ B ∧
        SM.topCorner SM.port₂ ∉ B := by
  obtain ⟨L, hL⟩ := SM.outerCorners_last hG
  have hnd := SM.outerCorners_nodup hG
  have hne : SM.topCorner SM.port₂ ≠ SM.topCorner SM.port₁ := fun e =>
    hG.ports_ne (congrArg Sigma.fst e).symm
  have h₂ : SM.topCorner SM.port₂ ∈ L := by
    have : SM.topCorner SM.port₂ ∈ SM.outerCorners := List.mem_rotate.mpr hG.top₂
    rw [hL] at this
    rcases List.mem_append.mp this with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h) hne
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h₂
  refine ⟨A, B, by rw [hL]; simp, ?_⟩
  rw [hL] at hnd
  obtain ⟨hnd₁, -, hdis⟩ := List.nodup_append.mp hnd
  obtain ⟨-, hB', hdis'⟩ := List.nodup_append.mp hnd₁
  exact ⟨fun h => hdis _ (List.mem_append_left _ h) _ (List.mem_singleton_self _) rfl,
    fun h => hdis' _ h _ List.mem_cons_self rfl,
    fun h => hdis _ (List.mem_append_right _ (List.mem_cons_of_mem _ h)) _ (List.mem_singleton_self _) rfl,
    (List.nodup_cons.mp hB').1⟩

/-- The corner pairs of an append with an even first part are the appended corner pairs. -/
theorem cornerPairs_append : ∀ (cs₁ cs₂ : List SM.D), Even cs₁.length →
    SM.cornerPairs (cs₁ ++ cs₂) = SM.cornerPairs cs₁ ++ SM.cornerPairs cs₂
  | [], _, _ => rfl
  | [_], _, he => by simp at he
  | y :: y' :: ys, cs₂, he => by
      simp only [List.cons_append, cornerPairs]
      rw [cornerPairs_append ys cs₂ (by simpa [Nat.even_add_one] using he)]

/-- **A region map splits at a pair boundary.** -/
theorem regionOf_append : ∀ (cs₁ cs₂ : List SM.D), Even cs₁.length → ∀ l : List ℕ,
    SM.regionOf EK vcp (cs₁ ++ cs₂) l =
      SM.regionOf EK vcp cs₁ (l.take (cs₁.flatMap (SM.legsOf EK vcp)).length) *
        SM.regionOf EK vcp cs₂ (l.drop (cs₁.flatMap (SM.legsOf EK vcp)).length)
  | [], cs₂, _, l => by simp [regionOf]
  | [_], _, he, _ => by simp at he
  | y :: y' :: ys, cs₂, he, l => by
      have ih := regionOf_append ys cs₂ (by simpa [Nat.even_add_one] using he)
      have hK : ((y :: y' :: ys).flatMap (SM.legsOf EK vcp)).length =
          ((SM.legsOf EK vcp y).length + (SM.legsOf EK vcp y').length) +
            (ys.flatMap (SM.legsOf EK vcp)).length := by
        simp only [List.flatMap_cons, List.length_append]
        ring
      rw [hK]
      simp only [List.cons_append, regionOf]
      rw [ih, List.take_take, Nat.min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel_left,
        List.drop_drop]
      ring

/-- Segments of corners other than the top corners of the ports have no right items. -/
theorem itemRights_segs {cs : List SM.D} (h : ∀ y ∈ cs, y ≠ SM.topCorner SM.port₁ ∧ y ≠ SM.topCorner SM.port₂) :
    itemRights (cs.flatMap (SM.segOf EK vcp)) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_
  obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hk
  obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
  cases x with
  | inl n => simp at e
  | inr k' =>
      simp only [Sum.getRight?_inr, Option.some.injEq] at e
      subst e
      rcases SM.mark_corner EK vcp hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (h _ hy).1 rfl
      · exact (h _ hy).2 rfl

/-- **The outer reading holds each mark once.** -/
theorem marksOnce_state (hG : SM.Good) : (SM.state EK vcp).MarksOnce := by
  obtain ⟨A, B, hs, h1A, h2A, h1B, h2B⟩ := SM.outerCorners_split hG
  unfold OState.MarksOnce
  rw [SM.outerReading_eq EK vcp (SM.readCorners_nodup (hG.records.outerCycle SM.outer
    (List.mem_singleton_self _)).1) hG.top₁, hs]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, itemRights_append,
    SM.segOf_top₂ EK vcp hG, SM.segOf_top₁, itemRights_map_inl]
  rw [SM.itemRights_segs EK vcp fun y hy => ⟨fun e => h1A (e ▸ hy), fun e => h2A (e ▸ hy)⟩,
    SM.itemRights_segs EK vcp fun y hy => ⟨fun e => h1B (e ▸ hy), fun e => h2B (e ▸ hy)⟩]
  exact List.Perm.swap _ _ _

/-- The outer region has no tree piece. -/
theorem rootsFirst_state : (SM.state EK vcp).RootsFirst :=
  OState.RootsFirst.of_faces fun P hP => ⟨SM.outer, by simpa [state] using hP⟩

/-- In a good seed map, the seed state has either one piece, whose reading contains both marks, or
    two pieces, the first containing the first mark and the second the second mark. -/
theorem pieces_shape (hG : SM.Good) :
    (∃ P, (SM.state EK vcp).pieces = [P] ∧ Sum.inr markOne ∈ (SM.state EK vcp).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (SM.state EK vcp).deco.pieceReading P) ∨
    ∃ P₁ P₂, (SM.state EK vcp).pieces = [P₁, P₂] ∧ Sum.inr markOne ∈ (SM.state EK vcp).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (SM.state EK vcp).deco.pieceReading P₂ := by
  refine Or.inl ⟨.face SM.outer, rfl, ?_, ?_⟩
  · show Sum.inr markOne ∈ (SM.state EK vcp).deco.reading SM.outer
    rw [SM.reading_eq EK vcp]
    exact List.mem_flatMap.mpr ⟨_, hG.top₁, by rw [SM.segOf_top₁]; simp⟩
  · show Sum.inr markTwo ∈ (SM.state EK vcp).deco.reading SM.outer
    rw [SM.reading_eq EK vcp]
    exact List.mem_flatMap.mpr ⟨_, hG.top₂, by rw [SM.segOf_top₂ EK vcp hG]; simp⟩

/-- **The outer region is plane on the two intervals between the marks** (Theorem 42.1: a tree joining two boundary arcs
leaves two regions, one on each interval): the pairs of the outer region up to the top corner of the second port, and
the pairs after it. -/
theorem outer_plane (hG : SM.Good) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
    (hJ : ∀ s j, 1 ≤ j → j ≤ EK.N → PM.mem (EK.str s j ++ (WordNode.dualWord (EK.str s 1) ++
      WordNode.dualWord (EK.str s (predGrade EK.N j)))) (EK.jn s j))
    (hB : ∀ v, PM.mem (WordNode.dualWord (EK.str (SM.shore v) (vcp v).grade) ++ Kt.decWord (SM.shore v) (vcp v).dec)
      (vcp v).B)
    (hE : PM.mem (EK.str true 1 ++ EK.str false 1) EK.edge)
    (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) :
    (SM.state EK vcp).OuterPlane Kt PM := by
  obtain ⟨A, B, hs, h1A, h2A, -, -⟩ := SM.outerCorners_split hG
  have hcyc := (hG.records.outerCycle SM.outer (List.mem_singleton_self _)).1
  have hrd := SM.outerReading_eq EK vcp (SM.readCorners_nodup hcyc) hG.top₁
  have hc : IsCycleList SM.psi SM.outerCorners := (SM.readCorners_cycle hcyc).rotate _
  have hsh := SM.shores_of_head hc (SM.outerCorners_head hcyc hG.top₁ hG.port₁_L)
  set cs₁ := A ++ [SM.topCorner SM.port₂] with hcs₁
  set cs₂ := B ++ [SM.topCorner SM.port₁] with hcs₂
  have hs' : SM.outerCorners = cs₁ ++ cs₂ := by rw [hs, hcs₁, hcs₂]; simp
  -- the top corner of the second port closes a pair
  have hev₁ : Even cs₁.length := by
    have hA : A.length < SM.outerCorners.length := by rw [hs]; simp
    have h := hsh A.length hA
    have e : SM.outerCorners[A.length]'hA = SM.topCorner SM.port₂ := by
      rw [List.getElem_of_eq hs hA]
      simp
    rw [e, SM.topCorner_fst, hG.port₂_L] at h
    have h1 : A.length % 2 = 1 := by
      by_contra h'
      simp [show A.length % 2 = 0 by omega] at h
    rw [hcs₁, List.length_append, List.length_singleton, Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_iff]
    exact h1
  have hev₂ : Even cs₂.length := by
    have h := hc.even_length (sh := fun y : SM.D => SM.shore y.1) SM.shore_psi
    rw [hs', List.length_append, Nat.even_add] at h
    exact h.mp hev₁
  have hpairs : ∀ pr ∈ SM.cornerPairs SM.outerCorners, pr.1.2.val % 2 = 1 ∧ pr.2.2.val % 2 = 1 ∧
      SM.shore pr.1.1 = true ∧ SM.shore pr.2.1 = false := fun pr hpr => by
    obtain ⟨h1, h2, h3, h4, -⟩ := SM.allPairs_shape hG pr (List.mem_append_right _ hpr)
    exact ⟨h1, h2, h3, h4⟩
  rw [hs', SM.cornerPairs_append _ _ hev₁] at hpairs
  have hm₁ := SM.regionOf_mem EK vcp PM hJ hB hE hg cs₁ hev₁ fun pr hpr => hpairs pr (List.mem_append_left _ hpr)
  have hm₂ := SM.regionOf_mem EK vcp PM hJ hB hE hg cs₂ hev₂ fun pr hpr => hpairs pr (List.mem_append_right _ hpr)
  -- the reading up to the second mark
  have hX : SM.outerCorners.flatMap (SM.segOf EK vcp) =
      (A.flatMap (SM.segOf EK vcp) ++ (SM.legsOf EK vcp (SM.topCorner SM.port₂)).map Sum.inl) ++
        Sum.inr markTwo :: cs₂.flatMap (SM.segOf EK vcp) := by
    rw [hs, List.flatMap_append, List.flatMap_cons, SM.segOf_top₂ EK vcp hG, hcs₂]
    simp
  have hnm : Sum.inr markTwo ∉ A.flatMap (SM.segOf EK vcp) ++
      (SM.legsOf EK vcp (SM.topCorner SM.port₂)).map Sum.inl := by
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, reduceCtorEq, and_false, exists_false, or_false,
      not_exists, not_and]
    intro y hy h
    rcases SM.mark_corner EK vcp h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact h1A hy
    · exact h2A hy
  have hlegs : itemLegs (SM.outerCorners.flatMap (SM.segOf EK vcp)) =
      cs₁.flatMap (SM.legsOf EK vcp) ++ cs₂.flatMap (SM.legsOf EK vcp) := by
    rw [SM.itemLegs_flatMap, hs', List.flatMap_append]
  show ∃ (k : ℕ) (g₁ g₂ : List ℕ → ℂ),
    k = (itemLegs ((SM.state EK vcp).frame.outerReading.takeWhile fun x => decide (x ≠ Sum.inr markTwo))).length ∧
      PM.mem ((SM.state EK vcp).legWord ((itemLegs (SM.state EK vcp).frame.outerReading).take k)) g₁ ∧
      PM.mem ((SM.state EK vcp).legWord ((itemLegs (SM.state EK vcp).frame.outerReading).drop k)) g₂ ∧
      ∀ l, (SM.state EK vcp).outerMap l = g₁ (l.take k) * g₂ (l.drop k)
  refine ⟨(cs₁.flatMap (SM.legsOf EK vcp)).length, SM.regionOf EK vcp cs₁, SM.regionOf EK vcp cs₂, ?_, ?_, ?_,
    fun l => SM.regionOf_append EK vcp cs₁ cs₂ hev₁ l ▸ (congrArg (fun cs => SM.regionOf EK vcp cs l) hs')⟩
  · rw [hrd, hX, takeWhile_ne_append _ hnm]
    simp only [itemLegs, List.filterMap_append, filterMap_getLeft_map_inl]
    rw [show A.flatMap (SM.segOf EK vcp) = A.flatMap (SM.segOf EK vcp) from rfl]
    have := SM.itemLegs_flatMap EK vcp A
    simp only [itemLegs] at this
    rw [this, hcs₁, List.flatMap_append, List.flatMap_singleton]
  · show PM.mem ((itemLegs (SM.state EK vcp).frame.outerReading).take _ |>.map (SM.ltr EK vcp)) _
    rw [hrd, hlegs, List.take_left' rfl]
    exact hm₁
  · show PM.mem ((itemLegs (SM.state EK vcp).frame.outerReading).drop _ |>.map (SM.ltr EK vcp)) _
    rw [hrd, hlegs, List.drop_left' rfl]
    exact hm₂

/-! ### The invariant -/

/-- The seed state satisfies the record invariant. -/
theorem records_state (hG : SM.Good) : RecInv (SM.state EK vcp).S (SM.state EK vcp).C
    ((SM.state EK vcp).verts.map fun v => (v.root, v.ds)) (SM.state EK vcp).blacks
    ((SM.state EK vcp).whites.map (·.ds)) (facePieces (SM.state EK vcp).pieces) := by
  have e₁ : ((SM.state EK vcp).verts.map fun v => (v.root, v.ds)) =
      (Finset.univ.toList : List V).map fun v => (SM.root v, SM.rest v) := by
    show (((Finset.univ.toList : List V).map fun v =>
      (⟨SM.root v, SM.rest v, SM.tree EK vcp v⟩ : VRec SM.D)).map fun v => (v.root, v.ds)) = _
    rw [List.map_map]
    rfl
  have e₂ : ((SM.state EK vcp).whites.map (·.ds)) = SM.whites := by
    show ((SM.whites.map fun ds => (⟨ds, SM.regionOf EK vcp (SM.readCorners ds)⟩ : WRec SM.D)).map (·.ds)) = _
    rw [List.map_map]
    exact List.map_id _
  rw [e₁, e₂]
  exact hG.records

/-- The legs of the objects of the seed state are the tree legs. -/
theorem objLegs_state : (SM.state EK vcp).objLegs = SM.treeLegs EK vcp := by
  simp [OState.objLegs, state, treeLegs, Deco.fringeLegs, OState.deco, treePieces, List.flatMap_map]

/-- **The seed state has the invariant of the open state** (for Theorem 42.1), given the selector data: its
records are those of the seed map, its root trees read their corners in turn and are well formed with the words of
their legs and listed decoders, its leaves and legs are distinct, the marks sit at the ports of `L`, and every region
map is plane. -/
theorem stateInv (hG : SM.Good) {letters : List ℕ} (laws : EK.Laws letters) {decs : Bool → List ℕ}
    (hdec : ∀ v, (vcp v).dec ∈ decs (SM.shore v)) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
    (hJ : ∀ s j, 1 ≤ j → j ≤ EK.N → PM.mem (EK.str s j ++ (WordNode.dualWord (EK.str s 1) ++
      WordNode.dualWord (EK.str s (predGrade EK.N j)))) (EK.jn s j))
    (hB : ∀ v, PM.mem (WordNode.dualWord (EK.str (SM.shore v) (vcp v).grade) ++ Kt.decWord (SM.shore v) (vcp v).dec)
      (vcp v).B)
    (hE : PM.mem (EK.str true 1 ++ EK.str false 1) EK.edge)
    (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v))
    (sel : OpenSelectorData (SM.state EK vcp).S (SM.state EK vcp).C (SM.state EK vcp).OuterP
      (SM.state EK vcp).markedP) :
    StateInv Kt letters decs PM (SM.state EK vcp) where
  records := SM.records_state EK vcp hG
  cname_inj := fun _ _ _ _ h => SM.cnm_injective h
  cname_mark := fun d _ => ⟨SM.cnm_ne_markOne d, SM.cnm_ne_markTwo d⟩
  corners := List.Perm.refl _
  items := by
    intro v hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact SM.items_state EK vcp hG w
  seg_items := by
    intro d _ x hx
    cases x with
    | inl n => exact Or.inl ⟨n, rfl⟩
    | inr k =>
        rcases SM.mark_corner EK vcp hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
  tree_ok := by
    intro v hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact ⟨SM.tree_wf EK vcp laws w (hg w), SM.tree_word EK vcp w, SM.tree_decsIn EK vcp hdec w⟩
  leaves_nodup := by
    show (((Finset.univ.toList : List V).map fun v =>
      (⟨SM.root v, SM.rest v, SM.tree EK vcp v⟩ : VRec SM.D)).flatMap fun v => v.tree.leaves).Nodup
    rw [List.flatMap_map]
    exact SM.leaves_nodup EK vcp
  marks_left := by
    intro v hv h
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact SM.marks_left EK vcp hG w h
  fringe_ok := fun _ f hf => absurd hf List.not_mem_nil
  piece_ok := fun m t ht => by
    have : Piece.tree m t = Piece.face SM.outer := List.mem_singleton.mp ht
    cases this
  legs_nodup := SM.treeLegs_nodup EK vcp
  legs_obj := by rw [SM.objLegs_state EK vcp]; rfl
  region_mem := SM.region_mem EK vcp hG PM hJ hB hE hg
  inner_marks := by
    intro w hw
    obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hw
    exact ⟨SM.reading_no_mark EK vcp hG hds markOne, SM.reading_no_mark EK vcp hG hds markTwo⟩
  pieces_shape := SM.pieces_shape EK vcp hG
  outer_ok := SM.outer_plane EK vcp hG PM hJ hB hE hg
  sel := sel

end SeedMap

end SymPlGH.Decision.Even.Open
