module

public import SymPlGH.Even.Direct.ClearStepRegion

/-!
# The words and the joins of the clearing

Lemmas 14.7, 14.8, 14.23 and 14.34. After the clearing the
`Y` ribbons of the cleared chain keep their words, and the bundled wires `B`, `B'` and the middle wires of the moved
chain carry the concatenated word of the crossings (`ReplayTable.clearStep_bundleWords`). The events carry the `i`-th
letter of the crossings to the `i`-th letter of `B` and on to the `i`-th letter of every wire continuing it
(`clearEvents_strands`).

Every letter of an outer ribbon is joined to the letter of the inner ribbon of its link at its place
(`ReplayTable.clearStep_crossJoin`): the bundling junction joins it to `B'`, the moved strips join `B'` to `B` through
the middle wires (`stripChain_joins`), and the unbundling junction joins `B` to the inner ribbon. So the new region
joins what the old one joined (`ReplayTable.clearStep_joins`): a strip of the cleared chain joined the letters of its
two `Y` ribbons, the COPY node joins none, and every letter of the new region is joined to its one origin.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **The strands into the wires of a clearing**: the `i`-th letter of the crossings reaches the `i`-th letter of `B`
through the events of the wire, and the `i`-th letter of every wire continuing it. -/
theorem clearEvents_strands (len tmp : ℕ → ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) {i : ℕ}
    {z : ℕ × ℕ} (hz : (crossPos len (chainCross links))[i]? = some z) :
    ∀ y ∈ B :: (chainMiddles ts ++ [B']),
      Relation.TransGen (StrandStep (clearEvents len tmp links ts B B')) z (y, i) := by
  have hB := transGen_strandStep_mono (E' := clearEvents len tmp links ts B B')
    (fun ev hev => List.mem_append_left _ hev) (strands_bundleEvents len tmp B (chainCross links) i z hz)
  have hi : i < crossLength len (chainCross links) := by
    rw [← length_crossPos]
    exact (List.getElem?_eq_some_iff.mp hz).1
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hB
  · exact hB.tail ⟨_, List.mem_append_right _ (List.mem_map_of_mem (f := fun w => (WiringEvent.continuation,
      [(B, 0, crossLength len (chainCross links)), (w, 0, crossLength len (chainCross links))])) hy),
      step_continuation.mpr ⟨i, hi, rfl, rfl⟩⟩

/-- The leg ribbons a clearing removes are legs of the chain. -/
theorem stemClearInternal_sub (root : ℕ) (links : List StripLink) :
    ∀ x ∈ stemClearInternal root links, x ∈ linkLegs root links := fun x hx => by
  unfold stemClearInternal at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_of_mem_tail ((List.dropLast_sublist _).subset hx)
  · rw [List.mem_singleton.mp hx]
    exact head_mem_linkLegs _ _

/-- **The outer and the inner ribbon of a link** are `Y` ribbons of the chain carrying one word. -/
theorem link_outer_inner {word : ℕ → Word} {oldLetters : List ℕ} {letterPath : ℕ → ℕ × ℕ} {x root : ℕ}
    {links : List StripLink} (cw : ChainWords word oldLetters letterPath x root links) {l : StripLink}
    (hl : l ∈ links) :
    linkOuter l ∈ chainYs links ∧ linkInner l ∈ chainYs links ∧ word (linkInner l) = word (linkOuter l) := by
  have y₁ : l.1 ∈ chainYs links := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
  have y₂ : l.2.1 ∈ chainYs links := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
  unfold linkOuter linkInner
  split_ifs
  · exact ⟨y₂, y₁, ((cw.2 l hl).1).symm⟩
  · exact ⟨y₁, y₂, (cw.2 l hl).1⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The moved strips join the letters of their wires at one place** (Section 14): when all the wires of a chain of
strips carry one word, the letter of the wire entering the chain at an old place is joined to the letter of every later
wire at that place, through the strips of the chain. -/
theorem stripChain_joins (p : MacroState) (s : Bool) (N : List MacroVertex) {W : Word} {k : ℕ} {a : Letter}
    (ha : W[k]? = some a) (old : a.1 ∈ T.oldLetters) :
    ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)), (∀ v ∈ stripChain (T.strip s) yIn ts, v ∈ N) →
      (∀ y ∈ yIn :: ts.map (·.2.2), macroWord p.1 y = W) →
      ∀ y ∈ ts.map (·.2.2), Relation.EqvGen (fun x y => OldPlace T p x ∧ OldPlace T p y ∧
        ∃ v ∈ N, PassesAt T listOne tsrc p v x y) (yIn, k) (y, k)
  | _, [], _, _, y, hy => absurd hy List.not_mem_nil
  | yIn, (o, f, w) :: rest, hN, hW, y, hy => by
      have wIn : macroWord p.1 yIn = W := hW yIn List.mem_cons_self
      have wW : macroWord p.1 w = W := hW w (List.mem_cons_of_mem _ List.mem_cons_self)
      have oIn : OldPlace T p (yIn, k) := ⟨a, by rw [show (yIn, k).1 = yIn from rfl, wIn]; exact ha, old⟩
      have oW : OldPlace T p (w, k) := ⟨a, by rw [show (w, k).1 = w from rfl, wW]; exact ha, old⟩
      have hk : k < (macroWord p.1 yIn).length := by
        rw [wIn]
        exact (List.getElem?_eq_some_iff.mp ha).1
      have step : Relation.EqvGen (fun x y => OldPlace T p x ∧ OldPlace T p y ∧
          ∃ v ∈ N, PassesAt T listOne tsrc p v x y) (yIn, k) (w, k) :=
        Relation.EqvGen.rel _ _ ⟨oIn, oW, _, hN _ List.mem_cons_self, passesAt_strip T listOne tsrc p s o yIn w f hk⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact step
      · exact Relation.EqvGen.trans _ _ _ step (stripChain_joins p s N ha old w rest
          (fun v hv => hN v (List.mem_cons_of_mem _ hv)) (fun y' hy' => hW y' (List.mem_cons_of_mem _ hy')) y hy)

/-- The address of the bundled wire in the bundled chain is the concatenated word. -/
theorem bundleChainStep_address (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (B B' e₀ : ℕ)
    (BNew : B ∉ m.ribbonNames) :
    ((T.bundleChainStep m s root links B B' e₀).2.1.lookup B).getD 0 = m.crossAt (chainCross links) := by
  unfold bundleChainStep Macro.replaceRegion
  dsimp only
  rw [lookup_append_of_none _ _ B (lookup_eq_none_of_not_mem _ B fun hm => ?_)]
  · simp
  · obtain ⟨r, hr, e⟩ := List.mem_map.mp hm
    exact BNew (by rw [← e]; exact List.mem_map_of_mem (List.mem_filter.mp hr).1)

section Clear

variable {st st' : MacroState} {s : Bool} {root : ℕ} {links : List StripLink} {ts : List (ℕ × ℕ × ℕ)}
  {B B' e₀ : ℕ} {tmp : ℕ → ℕ}

/-- **The words after the clearing** (Section 14): the `Y` ribbons of the cleared chain are ribbons
of both drawings that
keep their words and that no event writes, and the bundled wires and the middle wires of the moved chain carry the
concatenated word of the crossings. -/
theorem clearStep_bundleWords
    (h : RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (midNew : ∀ x ∈ chainMiddles ts, x ∉ st.1.ribbonNames) :
    (∀ e ∈ chainYs links, e ∈ st.1.ribbonNames ∧ e ∈ st'.1.ribbonNames ∧ macroWord st'.1 e = macroWord st.1 e ∧
      ∀ ev ∈ clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B', ∀ iv ∈ ev.outputs, iv.1 ≠ e) ∧
    ∀ y ∈ B :: (chainMiddles ts ++ [B']), macroWord st'.1 y = crossWord (macroWord st.1) (chainCross links) := by
  have disLY := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.2
  -- every `Y` ribbon is a port of a strip of the region, off its internal ribbons
  have kept : ∀ e ∈ chainYs links, e ∈ st.1.ribbonNames ∧ e ∈ st'.1.ribbonNames := fun e he => by
    obtain ⟨l, hl, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨legIn, legOut, hmem⟩ := linkNodes_of_link (T.strip s) root links l hl
    have hvR : stripNode (T.strip s) legIn l.1 l.2.1 legOut ∈ T.stemClearRegion s root links ts :=
      List.mem_append_left _ hmem
    obtain ⟨q, hq, hqe⟩ : ∃ q ∈ (stripNode (T.strip s) legIn l.1 l.2.1 legOut).2, q.1 = e := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl
      · exact ⟨(l.1, false), by simp [stripNode], rfl⟩
      · exact ⟨(l.2.1, true), by simp [stripNode], rfl⟩
    have off : q.1 ∉ stemClearInternal root links := fun hI =>
      disLY _ (stemClearInternal_sub root links _ hI) _ (hqe ▸ he) rfl
    obtain ⟨v', hv', hq'⟩ := h.ports _ hvR q hq off
    have hv's : v' ∈ st'.1.2.2 := by rw [h.nodes_eq]; exact List.mem_append_right _ hv'
    exact ⟨hqe ▸ h.wf.ports _ (h.nodes _ hvR) q hq, hqe ▸ h.wf'.ports v' hv's q hq'⟩
  have crossIn : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ st.1.2.1.map Prod.fst := fun e he => by
    simp only [chainCross, List.map_map, Function.comp_def, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    refine (kept _ (List.mem_flatMap.mpr ⟨l, hl, ?_⟩)).1
    rcases linkOuter_mem l with h₁ | h₁ <;> rw [h₁] <;> simp
  have cwd : (st.1.1 ++ crossNodes st.1.address st.1.1.length (chainCross links)).word
      (st.1.crossAt (chainCross links)) = crossWord (macroWord st.1) (chainCross links) :=
    st.1.word_crossAt h.wf _ crossIn
  refine ⟨fun e he => ⟨(kept e he).1, (kept e he).2, (h.both_ribbon (kept e he).2 (kept e he).1).1,
    (h.both_ribbon (kept e he).2 (kept e he).1).2⟩, fun y hy => ?_⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · rw [h.fresh_word (e := y) (a := st.1.crossAt (chainCross links)) (by simp [stemClearFresh]) BNew]
    exact cwd
  rcases List.mem_append.mp hy with hy | hy
  · have hm : (y, ((T.bundleChainStep st.1 s root links B B' e₀).2.1.lookup B).getD 0) ∈
        T.stemClearFresh st.1 s root links ts B B' e₀ :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem
        (f := fun w => (w, ((T.bundleChainStep st.1 s root links B B' e₀).2.1.lookup B).getD 0)) hy))
    rw [h.fresh_word hm (midNew y hy), T.bundleChainStep_address st.1 s root links B B' e₀ BNew]
    exact cwd
  · rw [List.mem_singleton.mp hy,
      h.fresh_word (e := B') (a := st.1.crossAt (chainCross links)) (by simp [stemClearFresh]) B'New]
    exact cwd

/-- **No event of the clearing writes a place of the crossings**: it is a letter of a `Y` ribbon of the chain. -/
theorem clearStep_placeOff
    (h : RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (midNew : ∀ x ∈ chainMiddles ts, x ∉ st.1.ribbonNames) :
    ∀ (i : ℕ) (z : ℕ × ℕ), (crossPos (fun e => (macroWord st.1 e).length) (chainCross links))[i]? = some z →
      z.1 ∈ chainYs links ∧
        ∀ ev ∈ clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B', ∀ iv ∈ ev.outputs, iv.1 ≠ z.1 := by
  intro i z hz
  obtain ⟨⟨q, hq, hqz⟩, -⟩ := crossPos_mem (List.mem_of_getElem? hz)
  simp only [chainCross, List.mem_map] at hq
  obtain ⟨l, hl, rfl⟩ := hq
  have hY : z.1 ∈ chainYs links := by
    rw [← hqz]
    refine List.mem_flatMap.mpr ⟨l, hl, ?_⟩
    rcases linkOuter_mem l with h₁ | h₁ <;> rw [h₁] <;> simp
  exact ⟨hY, ((T.clearStep_bundleWords h nd BNew B'New midNew).1 _ hY).2.2.2⟩

/-- **The places of the junctions of a clearing**: the concatenated word is at its address, the crossings keep their
places, and the inner ribbons read by the unbundling junction have the places of the outer ones. -/
theorem clearStep_places
    (h : RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (midNew : ∀ x ∈ chainMiddles ts, x ∉ st.1.ribbonNames) :
    st'.1.1.word (st.1.crossAt (chainCross links)) = crossWord (macroWord st.1) (chainCross links) ∧
      crossPlaces st' (chainCross links) = crossPos (fun e => (macroWord st.1 e).length) (chainCross links) ∧
      crossPlaces st' ((chainCross links).map fun q => (chainPartner links q.1, q.2)) =
        (crossPos (fun e => (macroWord st.1 e).length) (chainCross links)).map
          fun x => (chainPartner links x.1, x.2) := by
  obtain ⟨kept, -⟩ := T.clearStep_bundleWords h nd BNew B'New midNew
  have ndC := (List.nodup_append.mp nd).2.1
  have ndOuter : (links.map linkOuter).Nodup :=
    (List.nodup_append.mp ((chainYs_outer_inner links).nodup_iff.mp (List.nodup_append.mp ndC).2.1)).1
  have crossIn : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ st.1.2.1.map Prod.fst := fun e he => by
    simp only [chainCross, List.map_map, Function.comp_def, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    exact (kept _ (link_outer_inner cw hl).1).1
  refine ⟨by rw [h.drawing]; exact st.1.word_crossAt h.wf _ crossIn, ?_, ?_⟩
  · rw [crossPlaces_eq]
    refine crossPos_congr fun q hq => ?_
    simp only [chainCross, List.mem_map] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    rw [(kept _ (link_outer_inner cw hl).1).2.2.1]
  · rw [crossPlaces_eq]
    refine crossPos_rename _ _ (chainPartner links) _ fun q hq => ?_
    simp only [chainCross, List.mem_map] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    obtain ⟨-, hIn, io⟩ := link_outer_inner cw hl
    show (macroWord st'.1 (chainPartner links (linkOuter l))).length = (macroWord st.1 (linkOuter l)).length
    rw [chainPartner_outer links ndOuter l hl, (kept _ hIn).2.2.1, io]

/-- **The joins at a place of the crossings of a clearing** (Lemma 14.23): through the new nodes,
the bundling junction joins
the letter of `B'` at the place to the letter of the crossings there, the moved strips join the letters of `B`, of the
middle wires and of `B'`, and the unbundling junction joins the letter of `B` to the letter of the inner ribbon. -/
theorem clearStep_placeJoins
    (h : RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (midNew : ∀ x ∈ chainMiddles ts, x ∉ st.1.ribbonNames) (tsne : ts ≠ []) (tsOut : chainOut B ts = B')
    {i : ℕ} {z : ℕ × ℕ} (hi : (crossPos (fun e => (macroWord st.1 e).length) (chainCross links))[i]? = some z)
    (old : OldPlace T st z) :
    let rel := fun x y => OldPlace T st' x ∧ OldPlace T st' y ∧
      ∃ v ∈ T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links)),
        PassesAt T listOne tsrc st' v x y
    (∀ y ∈ B :: (chainMiddles ts ++ [B']), Relation.EqvGen rel (y, i) z) ∧
      Relation.EqvGen rel (chainPartner links z.1, z.2) z := by
  intro rel
  obtain ⟨kept, wds⟩ := T.clearStep_bundleWords h nd BNew B'New midNew
  obtain ⟨ww, cpEq, cpσ⟩ := T.clearStep_places h nd cw BNew B'New midNew
  have ndC := (List.nodup_append.mp nd).2.1
  have ndOuter : (links.map linkOuter).Nodup :=
    (List.nodup_append.mp ((chainYs_outer_inner links).nodup_iff.mp (List.nodup_append.mp ndC).2.1)).1
  have lenξ : (crossPlaces st' (chainCross links)).length =
      (st'.1.1.word (st.1.crossAt (chainCross links))).length := by
    rw [cpEq, ww, length_crossPos, length_crossWord]
  have lenσ : (crossPlaces st' ((chainCross links).map fun q => (chainPartner links q.1, q.2))).length =
      (st'.1.1.word (st.1.crossAt (chainCross links))).length := by
    rw [cpσ, List.length_map, ww, length_crossPos, length_crossWord]
  have lenW : ∀ y ∈ B :: (chainMiddles ts ++ [B']), (macroWord st'.1 y).length =
      (st'.1.1.word (st.1.crossAt (chainCross links))).length := fun y hy => by rw [wds y hy, ww]
  -- the old letters on the way
  obtain ⟨⟨q, hq, hqz⟩, -⟩ := crossPos_mem (List.mem_of_getElem? hi)
  simp only [chainCross, List.mem_map] at hq
  obtain ⟨l, hl, rfl⟩ := hq
  simp only at hqz
  obtain ⟨a₀, ha₀, hold⟩ := old
  have hfst : ((crossWord (macroWord st.1) (chainCross links))[i]?).map Prod.fst = some a₀.1 := by
    rw [crossWord_fst (macroWord st.1) (chainCross links) i z hi, ha₀]
    rfl
  obtain ⟨c, hc', hcfst⟩ := Option.map_eq_some_iff.mp hfst
  have oY : ∀ y ∈ B :: (chainMiddles ts ++ [B']), OldPlace T st' (y, i) := fun y hy =>
    ⟨c, by rw [show (y, i).1 = y from rfl, wds y hy]; exact hc', hcfst ▸ hold⟩
  obtain ⟨hOut, hIn, io⟩ := link_outer_inner cw hl
  have oZ : OldPlace T st' z :=
    ⟨a₀, by rw [← hqz, (kept _ hOut).2.2.1, hqz]; exact ha₀, hold⟩
  have hpart : chainPartner links z.1 = linkInner l := by rw [← hqz, chainPartner_outer links ndOuter l hl]
  have oP : OldPlace T st' (chainPartner links z.1, z.2) :=
    ⟨a₀, by rw [show (chainPartner links z.1, z.2).1 = chainPartner links z.1 from rfl, hpart,
      (kept _ hIn).2.2.1, io, hqz]; exact ha₀, hold⟩
  -- the passages through the new nodes
  have mB : bundleNode e₀ (st.1.crossAt (chainCross links)) B' (chainCross links) ∈
      T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links)) := by simp [stemClearNodes]
  have mU : unbundleNode e₀ (st.1.crossAt (chainCross links)) B (chainPartner links) (chainCross links) ∈
      T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links)) := by simp [stemClearNodes]
  have pB : PassesAt T listOne tsrc st' (bundleNode e₀ (st.1.crossAt (chainCross links)) B' (chainCross links))
      (B', i) z :=
    passesAt_bundle T listOne tsrc st' e₀ _ B' _ (lenW B' (by simp)) lenξ (by rw [cpEq]; exact hi)
  have pU : PassesAt T listOne tsrc st'
      (unbundleNode e₀ (st.1.crossAt (chainCross links)) B (chainPartner links) (chainCross links))
      (chainPartner links z.1, z.2) (B, i) :=
    passesAt_unbundle T listOne tsrc st' e₀ _ B (chainPartner links) _ (lenW B List.mem_cons_self) lenσ
      (by rw [cpσ, List.getElem?_map, hi]; rfl)
  have outs : ts.map (·.2.2) = chainMiddles ts ++ [B'] := by rw [chainOuts_eq B ts tsne, tsOut]
  have sj := T.stripChain_joins listOne tsrc st' s
    (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) hc' (hcfst ▸ hold) B ts
    (fun v hv => by
      simp only [stemClearNodes, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr hv))
    (fun y hy => by rw [outs] at hy; exact wds y hy)
  have j₁ : Relation.EqvGen rel (B', i) z := Relation.EqvGen.rel _ _ ⟨oY B' (by simp), oZ, _, mB, pB⟩
  have jB : Relation.EqvGen rel (B, i) z := Relation.EqvGen.trans _ _ _ (sj B' (by rw [outs]; simp)) j₁
  refine ⟨fun y hy => ?_, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
    ⟨oP, oY B List.mem_cons_self, _, mU, pU⟩) jB⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · exact jB
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (sj y (by rw [outs]; exact hy))) jB

/-- **A letter of an outer ribbon of the cleared chain is joined to the letter of its inner ribbon at its place.** -/
theorem clearStep_crossJoin
    (h : RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (midNew : ∀ x ∈ chainMiddles ts, x ∉ st.1.ribbonNames) (tsne : ts ≠ []) (tsOut : chainOut B ts = B')
    {l : StripLink} (hl : l ∈ links) {k : ℕ} (old : OldPlace T st (linkOuter l, k)) :
    Relation.EqvGen (fun x y => OldPlace T st' x ∧ OldPlace T st' y ∧
      ∃ v ∈ T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links)),
        PassesAt T listOne tsrc st' v x y) (linkOuter l, k) (linkInner l, k) := by
  have ndC := (List.nodup_append.mp nd).2.1
  have ndOuter : (links.map linkOuter).Nodup :=
    (List.nodup_append.mp ((chainYs_outer_inner links).nodup_iff.mp (List.nodup_append.mp ndC).2.1)).1
  have hk : k < (macroWord st.1 (linkOuter l)).length := by
    obtain ⟨a₀, ha₀, -⟩ := old
    exact (List.getElem?_eq_some_iff.mp ha₀).1
  obtain ⟨i, hi⟩ := crossPos_index (fun e => (macroWord st.1 e).length) (chainCross links)
    (linkOuter l, !l.2.2.2) (List.mem_map_of_mem (f := fun l => (linkOuter l, !l.2.2.2)) hl) k hk
  have j := (T.clearStep_placeJoins listOne tsrc h nd cw BNew B'New midNew tsne tsOut hi old).2
  simp only [chainPartner_outer links ndOuter l hl] at j
  exact Relation.EqvGen.symm _ _ j

/-- **The new region of a clearing joins what the old one joined** (Section 14): every letter of the new region is
joined to its one origin, the letters of the bundled wires and of the middle wires through the crossing at their place,
and every strip of the cleared chain joins the letters of its two `Y` ribbons through the junctions and the moved
strips; the COPY node joins no letters. -/
theorem clearStep_joins
    (h : RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (midNew : ∀ x ∈ chainMiddles ts, x ∉ st.1.ribbonNames) (tsne : ts ≠ []) (tsOut : chainOut B ts = B')
    (tmpOut : ∀ j, tmp j ∉ st'.1.ribbonNames)
    (outsNodup : (outNames (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')).Nodup) :
    LocalJoins T listOne tsrc st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links)))
      (T.stemClearFresh st.1 s root links ts B B' e₀) := by
  obtain ⟨-, wds⟩ := T.clearStep_bundleWords h nd BNew B'New midNew
  have placeOff := T.clearStep_placeOff h nd BNew B'New midNew
  refine localJoins_of_rep T listOne tsrc id (fun x hxR z hz => ?_) (fun a' b' oa ob hab => ?_)
  · obtain ⟨hxD, oX, -⟩ := hxR
    by_cases hw : ∀ ev ∈ clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B', ∀ iv ∈ ev.outputs,
        iv.1 ≠ x.1
    · have e := moveOrigin_unique outsNodup hz (Or.inl ⟨hw, rfl⟩)
      subst e
      exact Relation.EqvGen.refl _
    · push Not at hw
      obtain ⟨ev, hev, iv, hiv, hx1⟩ := hw
      obtain ⟨x₁, x₂⟩ := x
      obtain ⟨e₁, he₁, hj₁⟩ := List.mem_flatMap.mp hxD
      obtain ⟨j₁, -, hj₁e⟩ := List.mem_map.mp hj₁
      simp only [Prod.mk.injEq] at hj₁e
      obtain ⟨rfl, rfl⟩ := hj₁e
      simp only at hx1
      rcases clearEvents_outputs _ _ _ _ _ _ ev hev iv hiv with h₁ | ⟨j, h₁⟩
      · have hy : e₁ ∈ B :: (chainMiddles ts ++ [B']) := hx1 ▸ h₁
        obtain ⟨z₀, hz₀, oz₀⟩ := bundle_place T (wds e₁ hy) oX
        have e := moveOrigin_unique outsNodup hz
          (Or.inr ⟨clearEvents_strands _ tmp links ts B B' hz₀ e₁ hy, (placeOff j₁ z₀ hz₀).2⟩)
        subst e
        exact (T.clearStep_placeJoins listOne tsrc h nd cw BNew B'New midNew tsne tsOut hz₀ oz₀).1 e₁ hy
      · rw [h₁] at hx1
        subst hx1
        exact absurd he₁ (tmpOut j)
  · obtain ⟨v, hvR, hp⟩ := hab
    rcases List.mem_append.mp hvR with hvR | hvR
    · obtain ⟨⟨y₁, y₂, nx, fr⟩, hl, legIn, legOut, -, -, rfl⟩ := mem_linkNodes (T.strip s) root links v hvR
      rcases hp with ⟨recipe, hrec, -⟩ | ⟨yI, yO, k, hvk, rfl, rfl, -⟩
      · simp [stripNode] at hrec
      rcases hvk with ⟨s₁, lI, lO, hst⟩ | ⟨g', -, -, hg'⟩
      · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
        obtain ⟨-, -, e₃, -, e₅⟩ := hst
        subst e₃
        subst e₅
        cases fr
        · exact T.clearStep_crossJoin listOne tsrc h nd cw BNew B'New midNew tsne tsOut hl oa
        · exact Relation.EqvGen.symm _ _ (T.clearStep_crossJoin listOne tsrc h nd cw BNew B'New midNew tsne tsOut hl ob)
      · simp [stripNode, hostPassNode] at hg'
    · rw [List.mem_singleton] at hvR
      subst hvR
      exact absurd hp (not_passesAt_of_unflagged T listOne tsrc rfl (fun q hq => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hq
        rfl) a' b')

end Clear

end ReplayTable

end SymPlGH.Record.Direct
