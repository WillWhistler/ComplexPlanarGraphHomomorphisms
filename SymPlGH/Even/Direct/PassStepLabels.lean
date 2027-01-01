module

public import SymPlGH.Even.Direct.PassStepJoins

/-!
# The labels through the corner pass

Lemmas 14.8, 14.23 and 14.34. The items of the corner pass as a
writer step:

* the labelled old letters of the new drawing come from the drawing with their labels
  (`ReplayTable.passStep_origins`): the letters of the bundled wires from the crossings at their places, with the
  labelled word the events of the wire write (`replay_passEvents_labels`), the letters of a renamed old ribbon from its
  original; the new leg carries no old letter;
* the strips carry equal replays (`ReplayTable.passStep_strips`): the strip of the bundled wire reads `B` and `B'`,
  which carry one labelled word, and a renamed strip of a passed leaf reads the renamed copies of the two `Y` ribbons
  of the strip it renames.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **The strips of a chain with renamed `Y` ribbons are the renamed strips of the chain.** -/
theorem linkNodes_renamed_strip (label : ℕ) (σ : ℕ → ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    ∀ v ∈ linkNodes label prev (links.map fun l => (σ l.1, σ l.2.1, l.2.2.1, l.2.2.2)), ∃ l ∈ links,
      ∃ legIn legOut, v = stripNode label legIn (σ l.1) (σ l.2.1) legOut ∧
        stripNode label legIn l.1 l.2.1 legOut ∈ linkNodes label prev links
  | _, [], _, hv => absurd hv List.not_mem_nil
  | prev, (y₁, y₂, next, fr) :: rest, v, hv => by
      simp only [linkNodes, List.map_cons, List.mem_cons] at hv ⊢
      rcases hv with rfl | hv
      · refine ⟨(y₁, y₂, next, fr), Or.inl rfl, ?_⟩
        cases fr
        · exact ⟨next, prev, rfl, Or.inl rfl⟩
        · exact ⟨prev, next, rfl, Or.inl rfl⟩
      · obtain ⟨l, hl, legIn, legOut, e, hr⟩ := linkNodes_renamed_strip label σ next rest v hv
        exact ⟨l, Or.inr hl, legIn, legOut, e, Or.inr hr⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

section Pass

variable {st st' : MacroState} {s : Bool} {σ : ℕ → ℕ} {fs : List FringeLeaf} {ℓ a b h₀ g B B' e₀ : ℕ}
  {tmp : ℕ → ℕ}

/-- **The labelled old letters after the corner pass come from the drawing, with their labels** (Section 14): a letter
of `B` or `B'` from the crossing at its place, a letter of a renamed old ribbon from its original; the new leg carries
no old letter, and the internal ribbons written again are ribbons of the drawing. -/
theorem passStep_origins
    (h : RegionStep st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)))
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames)
    (σWord : ∀ e ∈ fs.flatMap leafOld, macroWord st'.1 (σ e) = macroWord st.1 e)
    (gWord : macroWord st'.1 g = macroWord st.1 ℓ) (wℓ : macroWord st.1 ℓ = [(T.L.strand s,false)])
    (lens : ∀ e ∈ fs.flatMap leafOld,
      (replayRecord (startsLabelled st.strands) st.wiring e).length = (macroWord st.1 e).length)
    (repB : replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
      (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B') B =
        (pathCrossings fs).flatMap (crossLabelled (replayRecord (startsLabelled st.strands) st.wiring)))
    (repB' : replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
      (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B') B' =
        (pathCrossings fs).flatMap (crossLabelled (replayRecord (startsLabelled st.strands) st.wiring)))
    (repσ : ∀ e ∈ fs.flatMap leafOld, replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
      (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B') (σ e) =
        replayRecord (startsLabelled st.strands) st.wiring e) :
    OriginsInDrawing T st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B') := by
  obtain ⟨kept, wB, wB'⟩ := T.passStep_bundleWords h BNew B'New
  have placeOff := T.passStep_placeOff h BNew B'New
  have rep' : ∀ y, replayRecord (startsLabelled st'.strands) st'.wiring y =
      replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
        (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B') y := fun y => by
    rw [h.strands, h.wiring, replayRecord_append]
  have crossLens : ∀ p ∈ pathCrossings fs,
      (replayRecord (startsLabelled st.strands) st.wiring p.1).length = (macroWord st.1 p.1).length := fun p hp =>
    lens p.1 ((pathCrossings_perm fs).subset (List.mem_map_of_mem hp))
  -- the labels of a bundled wire are those of the crossings at their places
  have labB : ∀ y, replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
      (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B') y =
        (pathCrossings fs).flatMap (crossLabelled (replayRecord (startsLabelled st.strands) st.wiring)) →
      ∀ i z, (crossPos (fun e => (macroWord st.1 e).length) (pathCrossings fs))[i]? = some z →
        positionLabel st' (y, i) = positionLabel st z := fun y hy i z hz => by
    show ((replayRecord (startsLabelled st'.strands) st'.wiring y)[i]?).map Prod.snd =
      ((replayRecord (startsLabelled st.strands) st.wiring z.1)[z.2]?).map Prod.snd
    rw [rep' y, hy]
    exact crossLabelled_crossPos _ _ _ crossLens i z hz
  have inI := T.passStep_internalIn st.1 h.wf s ℓ a h₀ fs h.nodes
  have zIn : ∀ i z, (crossPos (fun e => (macroWord st.1 e).length) (pathCrossings fs))[i]? = some z →
      z ∈ drawingPositions st.1 := fun i z hz => by
    obtain ⟨⟨q, hq, hqz⟩, hzl⟩ := crossPos_mem (List.mem_of_getElem? hz)
    have hq' := (kept q.1 ((pathCrossings_perm fs).subset (List.mem_map_of_mem hq))).1
    rw [hqz] at hq'
    exact mem_drawingPositions hq' hzl
  refine h.origins_in_drawing T fun x hx hs old _ => ?_
  obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
  obtain ⟨j, hjr, rfl⟩ := List.mem_map.mp hj
  have hf := (h.names_sub he).resolve_left hs
  rw [bundlePassFresh_names] at hf
  rcases List.mem_append.mp hf with hσ | hf
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hσ
    have hjn : j < (macroWord st.1 e').length := by
      rw [← σWord e' he']
      exact List.mem_range.mp hjr
    refine ⟨(e', j), Or.inr ⟨Relation.TransGen.single (passEvents_strand_renamed _ tmp σ fs B B' he' hjn),
      (kept e' he').2.2.2⟩, mem_drawingPositions (kept e' he').1 hjn, ?_, ?_⟩
    · obtain ⟨c, hc, hold⟩ := old
      exact ⟨c, by rw [show (e', j).1 = e' from rfl, ← σWord e' he']; exact hc, hold⟩
    · show ((replayRecord (startsLabelled st'.strands) st'.wiring (σ e'))[j]?).map Prod.snd =
        ((replayRecord (startsLabelled st.strands) st.wiring e')[j]?).map Prod.snd
      rw [rep', repσ e' he']
  · simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | hI
    · exfalso
      obtain ⟨c, hc, hold⟩ := old
      rw [show (e, j).1 = e from rfl, gWord, wℓ] at hc
      rw [List.mem_singleton.mp (List.mem_of_getElem? hc)] at hold
      exact T.strand_not_old s hold
    · obtain ⟨z, hz, oz⟩ := bundle_place T wB old
      exact ⟨z, Or.inr ⟨(passEvents_strands_bundle _ tmp σ fs e B' hz).1, placeOff j z hz⟩, zIn j z hz, oz,
        labB e repB j z hz⟩
    · obtain ⟨z, hz, oz⟩ := bundle_place T wB' old
      exact ⟨z, Or.inr ⟨(passEvents_strands_bundle _ tmp σ fs B e hz).2, placeOff j z hz⟩, zIn j z hz, oz,
        labB e repB' j z hz⟩
    · exact absurd (inI e (List.mem_cons.mpr hI)) hs

/-- **The strips carry equal replays after the corner pass** (item 6): the strip of the bundled wire reads `B` and
`B'`, which carry one labelled word, and a renamed strip of a passed leaf reads the renamed copies of the two `Y`
ribbons of the strip it renames, whose replays were equal. -/
theorem passStep_strips
    (h : RegionStep st st' (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)))
    (repB : replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
      (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B') B =
        (pathCrossings fs).flatMap (crossLabelled (replayRecord (startsLabelled st.strands) st.wiring)))
    (repB' : replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
      (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B') B' =
        (pathCrossings fs).flatMap (crossLabelled (replayRecord (startsLabelled st.strands) st.wiring)))
    (repσ : ∀ e ∈ fs.flatMap leafOld, replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
      (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B') (σ e) =
        replayRecord (startsLabelled st.strands) st.wiring e)
    (hs : StripLabels T st) : StripLabels T st' := by
  have rep' : ∀ y, replayRecord (startsLabelled st'.strands) st'.wiring y =
      replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
        (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B') y := fun y => by
    rw [h.strands, h.wiring, replayRecord_append]
  refine h.stripLabels hs fun v hv' _ sh legIn yIn yOut legOut hst => ?_
  unfold bundlePassNodes at hv'
  simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv'
  rcases hv' with (rfl | rfl | rfl) | hv' | rfl
  · exact absurd (congrArg Prod.fst hst) (by simp [bundleNode, stripNode])
  · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
    obtain ⟨-, -, rfl, -, rfl⟩ := hst
    rw [rep', rep', repB, repB']
  · exact absurd (congrArg Prod.fst hst) (by simp [unbundleNode, stripNode])
  · obtain ⟨f', hf', hvf⟩ := List.mem_flatMap.mp hv'
    -- the shifted leaf is a renamed passed leaf with other host ribbons
    have fields := congrArg (fun L => (f'.shore, f'.decoder, f'.input, f'.leg, f'.links) ∈ L)
      (shiftPath_fields h₀ (fs.map (renameLeaf σ)) a)
    simp only [eq_iff_iff] at fields
    obtain ⟨f₁, hf₁, e₁⟩ := List.mem_map.mp (fields.mp (List.mem_map_of_mem hf'))
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf₁
    simp only [renameLeaf, Prod.mk.injEq] at e₁
    obtain ⟨es, -, -, el, elk⟩ := e₁
    simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at hvf
    rcases hvf with rfl | hvs | rfl
    · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
        simp only [decoderNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl) _ _ _ _ _)
    · rw [← es, ← el, ← elk] at hvs
      obtain ⟨l, hl, lI, lO, rfl, hv₀⟩ := linkNodes_renamed_strip (T.strip f.shore) σ f.leg f.links v hvs
      simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
      obtain ⟨-, -, rfl, -, rfl⟩ := hst
      have h₁ : l.1 ∈ fs.flatMap leafOld :=
        List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_self⟩)⟩
      have h₂ : l.2.1 ∈ fs.flatMap leafOld := List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩
      have v₀s : stripNode (T.strip f.shore) lI l.1 l.2.1 lO ∈ st.1.2.2 :=
        h.nodes _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f, hf, by
          simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl hv₀)⟩))
      rw [rep', rep', repσ _ h₁, repσ _ h₂]
      exact hs _ v₀s f.shore lI l.1 l.2.1 lO rfl
    · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)
  · exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
      simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _)

end Pass

end ReplayTable

end SymPlGH.Record.Direct
