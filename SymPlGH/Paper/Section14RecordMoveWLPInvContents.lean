module

public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsSep

/-!
# The contents of the faces after the move at an unshaded doubled leaf (proof of Lemma 14.23, Step 1 (c))

The faces other than the bigon and the face beyond keep their contents and readings, whose items keep their strings;
the face beyond has the new content (`wlpStep_beyond`). So after the move the legs of every content stand at the items
of its reading, and the target of every content is the string of its reading, with its dimensions
(`wlpStep_contents`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- A dart lies in one face only. -/
theorem face_unique_wlp (hI : StageInv K letters r) {f g : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hg : g ∈ r.faces) {i : ℕ} (hif : i ∈ f.1) (hig : i ∈ g.1) : f = g := by
  have e := filter_faces_eq Prod.fst r.faces f i hI.facesNodup.1 hf hif
  have : g ∈ r.faces.filter (fun f => decide (i ∈ f.1)) := List.mem_filter.mpr ⟨hg, by simpa using hig⟩
  rw [e, List.mem_singleton] at this
  exact this.symm

/-- **The faces after the move, with their readings**: the other faces with their readings and contents, and the face
beyond with the new entries and the new content. -/
theorem wlpStep_face_cases' (hI : StageInv K letters r) (hF : LeafFaces r d (r.leafU d))
    (h : wlpStep ops lk r d = some r') {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) {f' : List ℕ × List (List RItem) × ℕ}
    (hf' : f' ∈ r'.faces) :
    (Record.faceReading f' = (r.leafEntries lk d U (r.faceWith (r.graph.leafKi d))).reverse.flatten ∧
      f'.2.2 = (wlpContent ops lk r d U (r.wlpNew lk d)).2.node) ∨
    ∃ f ∈ r.faces, d ∉ f.1 ∧ r.graph.leafKi d ∉ f.1 ∧ Record.faceReading f' = Record.faceReading f ∧
      f'.2.2 = f.2.2 := by
  obtain ⟨U', cz', th', hs', -, -, -, -, -, -, hfaces, -⟩ := wlpStep_all h
  rw [hs] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, -, -⟩ := hs'
  rw [hfaces, List.mem_filterMap] at hf'
  obtain ⟨f, hf, e⟩ := hf'
  by_cases hd : d ∈ f.1
  · simp [hd] at e
  · by_cases hk : r.graph.leafKi d ∈ f.1
    · simp only [hd, hk, ite_false, ite_true, Option.some.injEq] at e
      have hfY : f = r.faceWith (r.graph.leafKi d) := face_unique_wlp hI hf hF.beyond.1 hk hF.beyond.2.1
      left
      subst e
      refine ⟨?_, rfl⟩
      unfold Record.faceReading
      rw [hfY]
      rfl
    · simp only [hd, hk, ite_false, Option.some.injEq] at e
      right
      subst e
      exact ⟨f, hf, hd, hk, rfl, rfl⟩

/-- **The contents after the move**: their legs stand at the items of their readings, and their targets are the
strings of their readings, with their dimensions. -/
theorem wlpStep_contents (hK : K.DetachedLocal) (hI : StageInv K letters r) (hS : LeafShape r d) (hP : LeafForms r d)
    (hl : LeafRefsLaw lk r d) (hL : LeafLegsLaw K lk r d) (hlkB : Backward (r.program ++ lk.prog r d))
    (hlkE : ∀ e ∈ lk.exprs r d, e.NodesBelow (r.program ++ lk.prog r d).length)
    (hro : ∀ x, lk.readout r d = some x → x.2 < (r.program ++ lk.prog r d).length)
    (hlkNE : NoEmpty (lk.prog r d)) (h : wlpStep ops lk r d = some r') :
    r'.ContentItems K ∧
      (∀ f ∈ r'.faces, (nodeValue K r' f.2.2).tgt = (Record.faceReading f).flatMap r'.itemWord) ∧
      ∀ f ∈ r'.faces, (nodeValue K r' f.2.2).tgt.map (fun a => K.A.dim a.1) =
        (Record.faceReading f).flatMap fun it => (r'.itemWord it).map fun a => K.A.dim a.1 := by
  obtain ⟨U, cz, th, hs, its, hlegs, hfa, htgt⟩ := wlpStep_beyond hK hI hS hP hl hL hlkB hlkE hro hlkNE h
  have hF' : LeafFaces r d (r.leafU d) := hS.faces
  have hF : LeafFaces r d U := leafU_eq hs ▸ hF'
  obtain ⟨-, -, -, -, -, -, -, hprog, hex, -⟩ := wlpStep_parts h
  have hE : r.Extends r' := ⟨hprog, hex⟩
  have word : ∀ f ∈ r'.faces, (nodeValue K r' f.2.2).tgt = (Record.faceReading f).flatMap r'.itemWord := by
    intro f' hf'
    rcases wlpStep_face_cases' hI hF' h hs hf' with ⟨hr, hc⟩ | ⟨f, hf, hd, hk, hr, hc⟩
    · rw [hc, hr]; exact htgt
    · obtain ⟨its₀, hl₀, -⟩ := hI.contentItems f hf
      rw [hc, hr, nodeValue_extend hK hE hI.backward hI.exprsBelow _ (exprLegs_lt_of_some hl₀), hI.contentWord f hf]
      refine List.flatMap_congr fun it hit => ?_
      have hO : it ∈ r.leafOther d := by
        unfold Record.leafOther
        refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hk)),
          ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hd))]
        exact (flatten_reverse_perm _).subset hit
      exact (wlpStep_itemWord hI h hS.trees hs (leafOther_not_U hI hF hO)
        (allItems_node_lt hI it (mem_allItems_of_face hf hit))).symm
  refine ⟨fun f' hf' => ?_, word, fun f hf => ?_⟩
  · rcases wlpStep_face_cases' hI hF' h hs hf' with ⟨hr, hc⟩ | ⟨f, hf, hd, hk, hr, hc⟩
    · refine ⟨its, by rw [hc]; exact hlegs, ?_⟩
      rw [hr]
      exact forall₂_imp_of_mem (fun it l _ _ e => by rw [e, itemWord_length_eq]) hfa
    · obtain ⟨its₀, hl₀, hfa₀⟩ := contentItems_extend hI hK hE hf
      exact ⟨its₀, by rw [hc]; exact hl₀, by rw [hr]; exact hfa₀⟩
  · rw [word f hf, List.map_flatMap]

end SymPlGH.Paper.Section14Record
