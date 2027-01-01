module

public import SymPlGH.Even.Direct.ClearStepJoins

/-!
# The labels through the clearing

Lemmas 14.7, 14.8, 14.23 and 14.34. The clearing of a stem
with its events (`clearEvents`) keeps the labels (`ReplayTable.clearStep_labels`):

* the events write on the bundled wire and on every wire continuing it the labelled letters of the crossings read at
  their ports, and keep every other ribbon but the auxiliary ones (`replay_clearEvents_labels`);
* the labelled old letters of the new drawing come from the drawing with their labels
  (`ReplayTable.clearStep_origins`): a letter of a wire of the clearing from the crossing at its place; the new legs
  carry the strand letter of the root (`ReplayTable.clearStep_legWords`);
* the new nodes start no strand at an old letter (`ReplayTable.clearStep_starts`): the junctions join every letter to
  its mirror, the moved strips are passages, and the COPY node reads strand letters only;
* the moved strips carry equal replays (`ReplayTable.clearStep_strips`): they read `B`, the middle wires and `B'`,
  which carry one labelled word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **The replay of a clearing with its labels** (Section 14): the bundled wire and the wires continuing it
receive the labelled letters of the crossings read at their ports, and every other ribbon but the auxiliary ones keeps
its labelled letters. -/
theorem replay_clearEvents_labels (len tmp : ℕ → ℕ) (inj : Function.Injective tmp) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) (L : ℕ → LabelledWord)
    (lens : ∀ p ∈ chainCross links, (L p.1).length = len p.1)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshO : ∀ w ∈ chainMiddles ts ++ [B'], L w = [])
    (ndO : (chainMiddles ts ++ [B']).Nodup) (BO : B ∉ chainMiddles ts ++ [B'])
    (tmpNe : ∀ j, tmp j ≠ B ∧ (∀ p ∈ chainCross links, tmp j ≠ p.1) ∧ ∀ w ∈ chainMiddles ts ++ [B'], tmp j ≠ w)
    (Bξ : ∀ p ∈ chainCross links, B ≠ p.1) :
    (∀ y ∈ B :: (chainMiddles ts ++ [B']), replayRecord L (clearEvents len tmp links ts B B') y =
        (chainCross links).flatMap (crossLabelled L)) ∧
      ∀ x, x ∉ B :: (chainMiddles ts ++ [B']) → (∀ j, x ≠ tmp j) →
        replayRecord L (clearEvents len tmp links ts B B') x = L x := by
  obtain ⟨bw, bo⟩ := replay_bundleEvents_labels len tmp B inj (chainCross links) L lens freshT freshB
    (fun j => ⟨(tmpNe j).1, (tmpNe j).2.1⟩) Bξ
  set L₁ := replayRecord L (bundleEvents len tmp B (chainCross links)) with hL₁
  have lenB : (L₁ B).length ≤ crossLength len (chainCross links) := by
    rw [bw, List.length_flatMap]
    unfold crossLength
    refine le_of_eq (congrArg List.sum (List.map_congr_left fun p hp => ?_))
    rw [length_crossLabelled, lens p hp]
  obtain ⟨cw, co⟩ := replay_contEvents B (crossLength len (chainCross links)) (chainMiddles ts ++ [B']) L₁ lenB BO
    ndO (fun w hw => by
      rw [bo w (by rintro rfl; exact BO hw) (fun j h => (tmpNe j).2.2 w hw h.symm)]
      exact freshO w hw)
  have rr : replayRecord L (clearEvents len tmp links ts B B') =
      replayRecord L₁ (contEvents B (crossLength len (chainCross links)) (chainMiddles ts ++ [B'])) := by
    simp only [clearEvents, replayRecord_append, hL₁]
  refine ⟨fun y hy => ?_, fun x hx hj => ?_⟩
  · rw [rr]
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [co _ BO, bw]
    · rw [cw y hy, bw]
  · rw [rr, co x (fun h => hx (List.mem_cons_of_mem _ h)), bo x (fun h => hx (h ▸ List.mem_cons_self)) hj]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The address of a ribbon that the bundling of a chain keeps. -/
theorem bundleChainStep_lookup (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (B B' e₀ e : ℕ)
    (hI : e ∉ (linkLegs root links).tail.dropLast) (hB : e ≠ B) (hB' : e ≠ B') :
    (T.bundleChainStep m s root links B B' e₀).2.1.lookup e = m.2.1.lookup e := by
  unfold bundleChainStep Macro.replaceRegion
  exact (lookup_append_of_not_mem _ _ e (by simp [hB, hB'])).trans
    (lookup_filter_of_keep _ _ e fun v => by simp [hI])

section Clear

variable {st st' : MacroState} {s : Bool} {root : ℕ} {links : List StripLink} {ts : List (ℕ × ℕ × ℕ)}
  {B B' e₀ : ℕ} {tmp : ℕ → ℕ}

/-- **The new legs of the COPY node carry the word of the root**, the strand letter of the shore. -/
theorem clearStep_legWords
    (h : RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (newLegs : ∀ x ∈ ts.map (·.2.1), x ∉ st.1.ribbonNames) :
    ∀ x ∈ ts.map (·.2.1), macroWord st'.1 x = [(T.L.strand s, false)] := by
  have rootIn : root ∈ st.1.ribbonNames :=
    h.wf.ports _ (h.nodes _ (List.mem_append_right _ (List.mem_singleton_self _))) (root, false)
      (by simp [copyNode])
  have rootI : root ∉ (linkLegs root links).tail.dropLast := fun h' => by
    have ndL := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
    rw [linkLegs_eq_cons_tail] at ndL
    exact (List.nodup_cons.mp ndL).1 ((List.dropLast_sublist _).subset h')
  have rB : root ≠ B := fun e => BNew (e ▸ rootIn)
  have rB' : root ≠ B' := fun e => B'New (e ▸ rootIn)
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  have hm : (t.2.1, ((T.bundleChainStep st.1 s root links B B' e₀).2.1.lookup root).getD 0) ∈
      T.stemClearFresh st.1 s root links ts B B' e₀ :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem
      (f := fun t => (t.2.1, ((T.bundleChainStep st.1 s root links B B' e₀).2.1.lookup root).getD 0)) ht))
  rw [h.fresh_word hm (newLegs _ hx), T.bundleChainStep_lookup st.1 s root links B B' e₀ root rootI rB rB']
  exact (WordProgram.word_append _ _ (st.1.address_lt h.wf root rootIn)).trans (cw.1 root (head_mem_linkLegs _ _))

/-- **The labelled old letters after the clearing come from the drawing, with their labels** (Section 14): a letter of
`B`, of a middle wire or of `B'` from the crossing at its place; the new legs carry no old letter. -/
theorem clearStep_origins
    (h : RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (midNew : ∀ x ∈ chainMiddles ts, x ∉ st.1.ribbonNames) (newLegs : ∀ x ∈ ts.map (·.2.1), x ∉ st.1.ribbonNames)
    (lens : ∀ p ∈ chainCross links,
      (replayRecord (startsLabelled st.strands) st.wiring p.1).length = (macroWord st.1 p.1).length)
    (rep : ∀ y ∈ B :: (chainMiddles ts ++ [B']), replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
      (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B') y =
        (chainCross links).flatMap (crossLabelled (replayRecord (startsLabelled st.strands) st.wiring))) :
    OriginsInDrawing T st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B') := by
  obtain ⟨kept, wds⟩ := T.clearStep_bundleWords h nd BNew B'New midNew
  have placeOff := T.clearStep_placeOff h nd BNew B'New midNew
  have legWords := T.clearStep_legWords h nd cw BNew B'New newLegs
  have rep' : ∀ y, replayRecord (startsLabelled st'.strands) st'.wiring y =
      replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B') y := fun y => by
    rw [h.strands, h.wiring, replayRecord_append]
  have zIn : ∀ i z, (crossPos (fun e => (macroWord st.1 e).length) (chainCross links))[i]? = some z →
      z ∈ drawingPositions st.1 := fun i z hz =>
    mem_drawingPositions (kept _ (placeOff i z hz).1).1 (crossPos_mem (List.mem_of_getElem? hz)).2
  refine h.origins_in_drawing T fun x hx hs old _ => ?_
  obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hj
  have hf := (h.names_sub he).resolve_left hs
  rw [T.stemClearFresh_names] at hf
  have wire : e ∈ B :: (chainMiddles ts ++ [B']) ∨ e ∈ ts.map (·.2.1) := by
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hf ⊢
    tauto
  rcases wire with hy | hleg
  · obtain ⟨z, hz, oz⟩ := bundle_place T (wds e hy) old
    refine ⟨z, Or.inr ⟨clearEvents_strands _ tmp links ts B B' hz e hy, (placeOff j z hz).2⟩, zIn j z hz, oz, ?_⟩
    show ((replayRecord (startsLabelled st'.strands) st'.wiring e)[j]?).map Prod.snd =
      ((replayRecord (startsLabelled st.strands) st.wiring z.1)[z.2]?).map Prod.snd
    rw [rep' e, rep e hy]
    exact crossLabelled_crossPos _ _ _ lens j z hz
  · exfalso
    obtain ⟨c, hc, hold⟩ := old
    rw [show (e, j).1 = e from rfl, legWords e hleg] at hc
    rw [List.mem_singleton.mp (List.mem_of_getElem? hc)] at hold
    exact T.strand_not_old s hold

/-- **The new nodes of a clearing start no strand at an old letter**: the junctions join every letter to its mirror,
the moved strips are passages, and the COPY node reads strand letters only. So the node starts of the clearing are
those of the nodes it keeps. -/
theorem clearStep_starts
    (h : RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀))
    (ne : links ≠ []) (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (midNew : ∀ x ∈ chainMiddles ts, x ∉ st.1.ribbonNames) (newLegs : ∀ x ∈ ts.map (·.2.1), x ∉ st.1.ribbonNames) :
    NewNodeStarts T listOne tsrc st st' := by
  obtain ⟨-, wds⟩ := T.clearStep_bundleWords h nd BNew B'New midNew
  obtain ⟨ww, cpEq, cpσ⟩ := T.clearStep_places h nd cw BNew B'New midNew
  have legWords := T.clearStep_legWords h nd cw BNew B'New newLegs
  have cpLen : (crossPlaces st' (chainCross links)).length =
      (crossWord (macroWord st.1) (chainCross links)).length := by
    rw [cpEq, length_crossPos, length_crossWord]
  have cpσLen : (crossPlaces st' ((chainCross links).map fun q => (chainPartner links q.1, q.2))).length =
      (crossWord (macroWord st.1) (chainCross links)).length := by
    rw [cpσ, List.length_map, length_crossPos, length_crossWord]
  -- the last leg is a ribbon of the drawing
  have ℓIn : linkEnd root links ∈ st.1.ribbonNames := by
    obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp (linkLegs_mem_portList (T.strip s) root links ne _ (linkEnd_mem _ _))
    obtain ⟨p, hp', hpe⟩ := List.mem_map.mp hp
    exact hpe ▸ h.wf.ports v (h.nodes v (List.mem_append_left _ hv)) p hp'
  have noStart : ∀ v ∈ T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links)),
      ∀ x ∈ nodeStartsAt T listOne tsrc st' v, OldPlace T st' x → False := by
    intro v hv x hx old
    simp only [stemClearNodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl) | rfl | hv
    · have hl : ((bundleNode e₀ (st.1.crossAt (chainCross links)) B' (chainCross links)).2.flatMap
          (portPlaces st')).length = 2 * (st'.1.1.word (st.1.crossAt (chainCross links))).length := by
        rw [bundleNode_places, List.length_append, List.length_reverse, length_portPlaces, cpLen, ww]
        simp only [wds B' (by simp)]
        omega
      rw [show bundleNode e₀ (st.1.crossAt (chainCross links)) B' (chainCross links) =
        (.inr (junctionRecipe e₀ (st.1.crossAt (chainCross links))),
          (bundleNode e₀ (st.1.crossAt (chainCross links)) B' (chainCross links)).2) from rfl,
        nodeStartsAt_junction T listOne tsrc st' _ _ _ hl] at hx
      exact absurd hx List.not_mem_nil
    · have hl : ((unbundleNode e₀ (st.1.crossAt (chainCross links)) B (chainPartner links) (chainCross links)).2.flatMap
          (portPlaces st')).length = 2 * (st'.1.1.word (st.1.crossAt (chainCross links))).length := by
        rw [unbundleNode_places, List.length_append, List.length_reverse, length_portPlaces, cpσLen, ww]
        simp only [wds B List.mem_cons_self]
        omega
      rw [show unbundleNode e₀ (st.1.crossAt (chainCross links)) B (chainPartner links) (chainCross links) =
        (.inr (junctionRecipe e₀ (st.1.crossAt (chainCross links))),
          (unbundleNode e₀ (st.1.crossAt (chainCross links)) B (chainPartner links) (chainCross links)).2) from rfl,
        nodeStartsAt_junction T listOne tsrc st' _ _ _ hl] at hx
      exact absurd hx List.not_mem_nil
    · refine not_oldPlace_of_ports T listOne tsrc (fun q hq c hc => ?_) hx old
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      rcases List.mem_cons.mp hy with rfl | hy
      · have hC : copyNode T.L (linkEnd root links :: ts.map (·.2.1)) ∈ st'.1.2.2 := by
          rw [h.nodes_eq]
          exact List.mem_append_right _ (by simp [stemClearNodes])
        have ℓIn' : linkEnd root links ∈ st'.1.ribbonNames :=
          h.wf'.ports _ hC (linkEnd root links, false) (by simp [copyNode])
        rw [show ((linkEnd root links, false) : ℕ × Bool).1 = linkEnd root links from rfl,
          (h.both_ribbon ℓIn' ℓIn).1, cw.1 _ (linkEnd_mem _ _), List.mem_singleton] at hc
        rw [hc]
        exact T.strand_not_old s
      · rw [show ((y, false) : ℕ × Bool).1 = y from rfl, legWords y hy, List.mem_singleton] at hc
        rw [hc]
        exact T.strand_not_old s
    · obtain ⟨t, -, y, -, rfl⟩ := mem_stripChain (T.strip s) B ts v hv
      rw [nodeStartsAt_strip] at hx
      exact absurd hx List.not_mem_nil
  exact h.newNodeStarts T listOne tsrc (fun _ => none) (fun _ _ _ _ _ _ _ hy => by simp at hy)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hy _ => by simp at hy) fun v hv _ x hx old _ => (noStart v hv x hx old).elim

/-- **The strips carry equal replays after the clearing** (item 6): the moved strips read `B`, the middle wires and
`B'`, which carry one labelled word. -/
theorem clearStep_strips
    (h : RegionStep st st' (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀))
    (tsne : ts ≠ []) (tsOut : chainOut B ts = B')
    (rep : ∀ y ∈ B :: (chainMiddles ts ++ [B']), replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
      (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B') y =
        (chainCross links).flatMap (crossLabelled (replayRecord (startsLabelled st.strands) st.wiring)))
    (hs : StripLabels T st) : StripLabels T st' := by
  have rep' : ∀ y, replayRecord (startsLabelled st'.strands) st'.wiring y =
      replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B') y := fun y => by
    rw [h.strands, h.wiring, replayRecord_append]
  have outs : ts.map (·.2.2) = chainMiddles ts ++ [B'] := by rw [chainOuts_eq B ts tsne, tsOut]
  refine h.stripLabels hs fun v hv' _ sh legIn yIn yOut legOut hst => ?_
  simp only [stemClearNodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv'
  rcases hv' with (rfl | rfl) | rfl | hv'
  · exact absurd (congrArg Prod.fst hst) (by simp [bundleNode, stripNode])
  · exact absurd (congrArg Prod.fst hst) (by simp [unbundleNode, stripNode])
  · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hq
      rfl) _ _ _ _ _)
  · obtain ⟨t, ht, y, hy, rfl⟩ := mem_stripChain (T.strip s) B ts v hv'
    simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
    obtain ⟨-, -, rfl, -, rfl⟩ := hst
    have hyIn : y ∈ B :: (chainMiddles ts ++ [B']) := by rw [← outs]; exact hy
    have hyOut : t.2.2 ∈ B :: (chainMiddles ts ++ [B']) :=
      List.mem_cons_of_mem _ (by rw [← outs]; exact List.mem_map_of_mem ht)
    rw [rep', rep', rep _ hyIn, rep _ hyOut]

end Clear

end ReplayTable

end SymPlGH.Record.Direct
