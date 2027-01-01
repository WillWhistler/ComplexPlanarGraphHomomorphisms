module

public import SymPlGH.Even.Direct.RetireStepLabels
public import SymPlGH.Even.Direct.RetireOwnerTyped
public import SymPlGH.Even.Direct.LabelCarry
public import SymPlGH.Even.Direct.ShapeLabelReplay

/-!
# The label invariants through the retirement

Lemmas 14.22, 14.23 and 14.34.

The label invariants of a state (`ReplayTable.RouteLabels`) are three: its owners are typed by the labels of their
ports (`OwnerLabels`), its labels are passage components (`LabelComponents`) and its strips carry equal replays
(`StripLabels`). The retirement keeps them (`ReplayTable.retireAll_routeLabels`) along the steps of its run
(`ReplayTable.retireRun_induction`):

* the deletion of a bare COPY node is a step in region form with the items of the per-writer template
  (`ReplayTable.deleteBare_labels`), and it keeps every owner with its words and the labels of its ports;
* the retirement of a root tree carries the label components and the strip labels (`ReplayTable.retireState_labels`)
  and keeps the owner labels (`ReplayTable.retireState_ownerLabels`), the replay of the starts giving the contour
  ports of the tree, ribbons of old letters (`RootTree.ports_old`), the lengths of their words (`LabelReplay.lens`).

The island tables, the strip cups, the vacua and the decoders of the shore enter as tables of the table sources.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A contour port of a graft is its input or one of the two `Y` ribbons of one of its strips. -/
theorem mem_graftPorts_fst : ∀ (links : List StripLink) (input : ℕ) {q : ℕ × Bool}, q ∈ graftPorts links input →
    q.1 = input ∨ ∃ l ∈ links, q.1 = l.1 ∨ q.1 = l.2.1
  | [], input, q, h => by
      simp only [graftPorts, List.mem_singleton] at h
      exact Or.inl (by rw [h])
  | (y₁, y₂, z, fr) :: rest, input, q, h => by
      have tail : ∀ {q : ℕ × Bool}, q ∈ graftPorts rest input →
          q.1 = input ∨ ∃ l ∈ (y₁, y₂, z, fr) :: rest, q.1 = l.1 ∨ q.1 = l.2.1 := fun hq => by
        rcases mem_graftPorts_fst rest input hq with e | ⟨l, hl, e⟩
        · exact Or.inl e
        · exact Or.inr ⟨l, List.mem_cons_of_mem _ hl, e⟩
      unfold graftPorts at h
      split_ifs at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr ⟨_, List.mem_cons_self, Or.inl rfl⟩
        · rcases List.mem_append.mp h with h | h
          · exact tail h
          · obtain rfl := List.mem_singleton.mp h
            exact Or.inr ⟨_, List.mem_cons_self, Or.inr rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr ⟨_, List.mem_cons_self, Or.inr rfl⟩
        · rcases List.mem_append.mp h with h | h
          · exact tail h
          · obtain rfl := List.mem_singleton.mp h
            exact Or.inr ⟨_, List.mem_cons_self, Or.inl rfl⟩

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The contour ports of a good root tree are ribbons of old letters**: the inputs of the decoders and the `Y`
ribbons of the strips. -/
theorem RootTree.ports_old {t : RootTree} {word : ℕ → Word} (good : t.Good T word) :
    ∀ q ∈ t.ports, ∀ a ∈ word q.1, a.1 ∈ T.oldLetters := by
  intro q hq a ha
  obtain ⟨g, hg, hqg⟩ := List.mem_flatMap.mp hq
  rcases mem_graftPorts_fst g.links g.input hqg with e | ⟨l, hl, e | e⟩
  · rw [e] at ha
    exact good.inputsOld g hg a ha
  · rw [e] at ha
    exact ((good.chains g hg).2 l hl).2.1 a ha
  · rw [e, ((good.chains g hg).2 l hl).1] at ha
    exact ((good.chains g hg).2 l hl).2.1 a ha

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The label invariants of a state** (for Lemma 14.13): its owners typed by the labels of their ports, its
labels passage components, and its strips carrying equal replays. -/
def ReplayTable.RouteLabels (s : MacroState) : Prop :=
  OwnerLabels listOne tsrc s ∧ LabelComponents T listOne tsrc s ∧ StripLabels T s

/-- **The retirement keeps the label invariants** (Lemmas 14.22, 14.23 and 14.34): on a state that writes the
live map with its detached trees, when the table sources give the island tables of the charts of both shores and the
cups of the strips, and start the vacua and the decoders. -/
theorem ReplayTable.retireAll_routeLabels [DecidableEq K] {X : T.FoldedExtraction} (ι : K →+* ℂ)
    (hι : ∀ a, ι (star a) = star (ι a)) (I : ∀ b, T.IslandCompletion X b)
    (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {s : MacroState} (h : StateWithDetached T entrance M s)
    (cups : ∀ b, TreeAddrs.StripCups T.islandLabel (T.L.strand b) listOne tsrc)
    (tabs : ∀ b N ch, ch ∈ T.charts b → IslandTables T.islandLabel (T.L.strand b) N ch tsrc)
    (vac : ∀ b, ∀ ω ∈ T.vacua b, ∀ i, tsrc ω 0 1 i = none)
    (decFresh : ∀ b, ∀ d ∈ T.decoders b, ∀ m' i, tsrc d 0 m' i = none)
    (hs : T.RouteLabels listOne tsrc s) : T.RouteLabels listOne tsrc (T.retireAll X I s) := by
  obtain ⟨hostIn, legs, detached, physical, old, shape⟩ := h
  have hlen : detached.length ≤ s.1.2.2.length := by
    have sub : (detached.map (copyNode T.L)).Subperm s.1.2.2 := by
      refine List.Subperm.trans ?_ shape.nodes.symm.subperm
      have : (detached.map (copyNode T.L)).Sublist
          (M.corners T.L hostIn ++ M.copies T.L legs ++ detached.map (copyNode T.L) ++ physical ++ old) :=
        (List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
      exact this.subperm
    simpa using sub.length_le
  refine T.retireRun_induction ι hι I cand cubes apart col
    (fun s s' => T.RouteLabels listOne tsrc s → T.RouteLabels listOne tsrc s') (fun _ h => h)
    (fun _ _ _ h₁ h₂ h => h₂ (h₁ h)) ?_ ?_ s.1.2.2.length detached s physical old hlen shape hs
  · intro s detached physical old shape hnil hs
    have hin : copyNode T.L [] ∈ s.1.2.2 := shape.nodes.symm.subset
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨[], hnil, rfl⟩))))
    have hR := T.deleteBare_regionStep shape.wiring shape.wellFormed hin
    obtain ⟨hj, ho, hn, hst⟩ := T.deleteBare_labels listOne tsrc shape.wiring shape.wellFormed hin
    have carry := ReplayTable.CarriesLabels.of_items ⟨hR, hj, ho, hn, hst⟩
    refine ⟨fun v hv recipe hrec => ?_, carry.1 hs.2.1, carry.2 hs.2.2⟩
    have hv' := hv
    rw [hR.nodes_eq, List.mem_append] at hv'
    rcases hv' with hvk | hvo
    · have hvS : v ∈ s.1.2.2 := (eraseAll_sublist' _ _).subset hvk
      obtain ⟨hports, hwords⟩ := hR.kept_node hvS hv
      obtain ⟨lab', hT, hsrc, htgt⟩ := hs.1 v hvS recipe hrec
      refine ⟨lab', (Expr.labelTypedOcc_congr recipe lab' fun w hw => (hwords recipe hrec w hw).symm).mp hT, hsrc, ?_⟩
      rw [htgt]
      exact List.flatMap_congr fun q hq => ((hports q hq).2).symm
    · exact absurd hvo List.not_mem_nil
  · intro s detached physical old t ω ℓ shape tLegs hℓ good sub hω hs
    obtain ⟨Wh, -, -, lr, -⟩ := shape.labelReplay
    have lens : ∀ q ∈ t.ports,
        (replayRecord (startsLabelled s.strands) s.wiring q.1).length = (macroWord s.1 q.1).length := fun q hq =>
      lr.lens (RootTree.port_mem_names T shape.wellFormed good sub hq).1 (RootTree.ports_old T good q hq)
    have hch := (I t.shore).chartRawMem ω hω
    obtain ⟨hR, hj, ho, hn, hst⟩ := T.retireState_labels T.islandLabel listOne tsrc shape.wiring shape.wellFormed good
      sub hℓ (X.vacLetter ω) ((I t.shore).chartRaw ω) ω (cups t.shore) lens
    have carry := ReplayTable.CarriesLabels.of_items ⟨hR, hj, ho, hn, hst⟩
    refine ⟨?_, carry.1 hs.2.1, carry.2 hs.2.2⟩
    exact T.retireState_ownerLabels T.islandLabel shape.wiring shape.wellFormed good sub hℓ (X.vacLetter ω)
      ((I t.shore).chartRaw ω) ω (tabs t.shore (X.vacLetter ω) _ hch) (vac t.shore ω hω)
      (fun g hg m' i => decFresh t.shore g.decoder (good.decoders g hg) m' i) hs.2.2 lens hs.1

end SymPlGH.Record.Direct
