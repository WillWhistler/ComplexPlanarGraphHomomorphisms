module

public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeRuns
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvTrees

/-!
# Faces kept by a change of the trees that keeps their crossings (proof of Lemma 14.23, the cover of the faces)

The occurrences at the sides of the readings depend on the program, the crossings of the trees with their passages,
and the readout leaves (`Record.SideOcc`). A record with the same program and expressions, the same crossings and the
same passages, and at least the readout leaves of another keeps its occurrences at the sides (`sideOcc_mono`). When
the trees of the vertices change by a map that keeps the crossings of each tree and its readout leaves, a face with the
same reading and the same content as a face of the other record stays covered (`faceCoverAt_of_treesMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **The occurrences at the sides are kept** by the same program, crossings and passages, and more readout leaves. -/
theorem sideOcc_mono {s s' : Record} (hp : s'.program = s.program)
    (hX : Record.crossingItems s' = Record.crossingItems s) (hD : Record.sideDual s' = Record.sideDual s)
    (hR : ∀ x ∈ Record.readoutItems s, x ∈ Record.readoutItems s') {q κ c : ℕ} {sd : ℕ × Bool}
    (h : Record.SideOcc Cat s q κ c sd) : Record.SideOcc Cat s' q κ c sd := by
  obtain ⟨h1, p', h2, h3⟩ := h
  unfold Record.SideOcc
  rw [hX, hD, hp]
  refine ⟨?_, p', ?_, h3⟩
  · rcases h1 with ⟨p'', hp'', hc⟩ | ⟨p'', d, hd, hc⟩
    · exact .inl ⟨p'', hp'', hc⟩
    · exact .inr ⟨p'', d, hR _ hd, hc⟩
  · rcases h2 with h | ⟨d, hd⟩
    · exact .inl h
    · exact .inr ⟨d, hR _ hd⟩

theorem exprLegs_congr_fc {s s' : Record} (hp : s'.program = s.program) (he : s'.exprs = s.exprs) :
    s'.exprLegs K = s.exprLegs K := by
  funext i; unfold Record.exprLegs; rw [hp, he]

theorem nodeTagged_congr_fc {s s' : Record} (hp : s'.program = s.program) (he : s'.exprs = s.exprs) (i : ℕ) :
    Record.nodeTagged Cat K s' i = Record.nodeTagged Cat K s i := by
  have hl : s'.exprLegs K = s.exprLegs K := exprLegs_congr_fc hp he
  unfold Record.nodeTagged
  rw [hp, he, hl]

section TreesMap

variable {s s' : Record} (g : ℕ × RTree → ℕ × RTree) (hst : s'.stretches = s.stretches)
  (hv : s'.vertexTrees = s.vertexTrees.map g)

include hst hv in
theorem crossingItems_treesMap (hX : ∀ v, (g v).2.crossingsKN = v.2.crossingsKN) :
    Record.crossingItems s' = Record.crossingItems s := by
  simp only [Record.crossingItems, Record.trees_eq, hv, hst, List.flatMap_append, List.flatMap_map, List.map_map,
    Function.comp_def, hX]

include hst hv in
theorem crossingInvs_treesMap (hI : ∀ v, (g v).2.crossingsKI = v.2.crossingsKI) :
    Record.crossingInvs s' = Record.crossingInvs s := by
  simp only [Record.crossingInvs, Record.trees_eq, hv, hst, List.flatMap_append, List.flatMap_map, List.map_map,
    Function.comp_def, hI]

include hst hv in
theorem readoutItems_treesMap (hR : ∀ v, ∀ x ∈ v.2.readoutsKND, x ∈ (g v).2.readoutsKND) :
    ∀ x ∈ Record.readoutItems s, x ∈ Record.readoutItems s' := by
  intro x hx
  simp only [Record.readoutItems, Record.trees_eq, hv, hst, List.flatMap_append, List.mem_append,
    List.mem_flatMap, List.mem_map] at hx ⊢
  rcases hx with ⟨t, ⟨v, hv', rfl⟩, hx⟩ | hx
  · exact .inl ⟨(g v).2, ⟨g v, ⟨v, hv', rfl⟩, rfl⟩, hR v x hx⟩
  · exact .inr hx

include hst hv in
/-- **A face kept by a change of the trees of the vertices that keeps their crossings is covered.** -/
theorem faceCoverAt_of_treesMap (hp : s'.program = s.program) (he : s'.exprs = s.exprs)
    (hX : ∀ v, (g v).2.crossingsKN = v.2.crossingsKN) (hI : ∀ v, (g v).2.crossingsKI = v.2.crossingsKI)
    (hR : ∀ v, ∀ x ∈ v.2.readoutsKND, x ∈ (g v).2.readoutsKND) {f ι : ℕ} (hf : f < s'.faces.length)
    (hlt : ι < s.faces.length) (hface : s'.faces.getD f ([], [], 0) = s.faces.getD ι ([], [], 0))
    (hc : FaceCover Cat K s) : FaceCoverAt (Cat := Cat) (K := K) s' f := by
  have hfc : Record.faceContent s' f = Record.faceContent s ι := by unfold Record.faceContent; rw [hface]
  have hD : Record.sideDual s' = Record.sideDual s := by
    funext κ c; unfold Record.sideDual; rw [crossingInvs_treesMap g hst hv hI]
  refine faceCoverAt_ofFace hp hf hlt (by rw [hface]) (by rw [hfc, nodeTagged_congr_fc hp he])
    (by rw [hfc, exprLegs_congr_fc hp he]) (fun q κ c sd hs _ => ?_) hc
  exact sideOcc_mono hp (crossingItems_treesMap g hst hv hX) hD (readoutItems_treesMap g hst hv hR) hs

include hst hv in
/-- **A face with the reading and the content of a face of the other record is covered**, after a change of the
trees of the vertices that keeps their crossings. -/
theorem faceCoverAt_of_treesMap_reading (hp : s'.program = s.program) (he : s'.exprs = s.exprs)
    (hX : ∀ v, (g v).2.crossingsKN = v.2.crossingsKN) (hI : ∀ v, (g v).2.crossingsKI = v.2.crossingsKI)
    (hR : ∀ v, ∀ x ∈ v.2.readoutsKND, x ∈ (g v).2.readoutsKND) {f ι : ℕ} (hf : f < s'.faces.length)
    (hlt : ι < s.faces.length)
    (hrd : Record.faceReading (s'.faces.getD f ([], [], 0)) = Record.faceReading (s.faces.getD ι ([], [], 0)))
    (hfc : Record.faceContent s' f = Record.faceContent s ι)
    (hc : FaceCover Cat K s) : FaceCoverAt (Cat := Cat) (K := K) s' f := by
  have hD : Record.sideDual s' = Record.sideDual s := by
    funext κ c; unfold Record.sideDual; rw [crossingInvs_treesMap g hst hv hI]
  have eI : Record.itemLen Cat s' = Record.itemLen Cat s := by funext q; unfold Record.itemLen; rw [hp]
  refine faceCoverAt_ofFaceMap hp id hf hlt (by unfold Record.readingSlots; rw [hrd, eI, List.map_id])
    (by rw [hfc, nodeTagged_congr_fc hp he]) (by rw [hfc, exprLegs_congr_fc hp he])
    (fun q κ c sd hs _ => ⟨κ, c, sd, ?_, fun _ _ => rfl⟩) hc
  exact sideOcc_mono hp (crossingItems_treesMap g hst hv hX) hD (readoutItems_treesMap g hst hv hR) hs

end TreesMap

end SymPlGH.Paper.Section14Record
