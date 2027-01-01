module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesReading
public import SymPlGH.Paper.Section14RecordMoveShadedFacesInner
public import SymPlGH.Paper.Section14RecordMoveShadedFacesState
public import SymPlGH.Paper.Section14RecordMoveShadedFacesContent

/-!
# The merged content before the closings against the state (proof of Lemma 14.23)

The merged content of the shaded bigon before the closings of the removed crossings reads, on the reading of the merged
face before the normal forms, the maps of the two opposite faces of the black bigon of the state at their readings and
the joins of the fresh legs, as the library's merged map does (`sb_pre_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Letters of contours -/

mutual
theorem RTree.ritems_node_contour : ∀ t : RTree, t.ritems.map (·.node) = t.contour.map (·.1)
  | .equality cs => RForest.ritems_node_contour cs
  | .crossing key p inv c => by
    simp only [RTree.ritems, RTree.contour, List.map_cons, List.map_append, RTree.ritems_node_contour c]
    rfl
  | .readout _ _ p _ => rfl
  | .corner _ => rfl

theorem RForest.ritems_node_contour : ∀ cs : RForest, cs.ritems.map (·.node) = cs.contour.map (·.1)
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.ritems, RForest.contour, List.map_append, RTree.ritems_node_contour t, RForest.ritems_node_contour rest]
end

theorem sbItemsLen_eq (ws : WordProgram) (l : List RItem) :
    sbItemsLen ws l = ((l.map (·.node)).map fun p => (ws.word p).length).sum := by
  simp [sbItemsLen, List.map_map, Function.comp_def]

theorem itemsString_length_pairs (ws : WordProgram) (l : List (ℕ × Bool)) :
    (itemsString ws l).length = ((l.map (·.1)).map fun p => (ws.word p).length).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [itemsString, length_crossWord] at ih ⊢; rw [ih]

theorem RTree.sbItemsLen_ritems (ws : WordProgram) (t : RTree) :
    sbItemsLen ws t.ritems = (itemsString ws t.contour).length := by
  rw [sbItemsLen_eq, itemsString_length_pairs, RTree.ritems_node_contour]

theorem sbItemsLen_stretchItemsOf (ws : WordProgram) :
    ∀ fs : List (Bool × RTree), sbItemsLen ws (stretchItemsOf fs) = (itemsString ws (stretchContour fs)).length
  | [] => rfl
  | f :: fs => by
    have h₁ := RTree.sbItemsLen_ritems ws f.2
    have h₂ := sbItemsLen_stretchItemsOf ws fs
    simp only [stretchItemsOf, stretchContour, List.flatMap_cons] at h₂ ⊢
    simp only [sbItemsLen, List.map_append, List.sum_append] at h₁ h₂ ⊢
    simp only [itemsString, List.flatMap_append, List.length_append] at h₁ h₂ ⊢
    omega

theorem length_stretchLegs (ws : WordProgram) (nm : Naming) :
    ∀ fs : List (Bool × RTree), (∀ f ∈ fs, f.2.ReadoutsFit ws) →
      (stretchLegs ws nm fs).length = (itemsString ws (stretchContour fs)).length
  | [], _ => rfl
  | f :: fs, h => by
    have h₁ := readingLegs_ritems ws nm f.2 (h f List.mem_cons_self)
    have h₂ := length_stretchLegs ws nm fs fun g hg => h g (List.mem_cons_of_mem _ hg)
    have h₃ : (f.2.toCTree ws nm).legs.length = (itemsString ws f.2.contour).length := by
      rw [CTree.legs_eq_items]
      change (itemLegs (f.2.toCTree ws nm).items).length = _
      rw [← h₁, readingLegs_length, RTree.sbItemsLen_ritems]
    simp only [stretchLegs, stretchContour, List.flatMap_cons, List.length_append] at h₂ ⊢
    rw [h₃]
    simp only [itemsString, List.flatMap_append, List.length_append] at h₂ ⊢
    omega

section Pre

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

/-- A dart of a white face lies on the face of the record that holds it. -/
theorem dart_mem_face (hd : DenotesE Kt K r nm e st) (hI : RunInv K r) {w : WRec D} (hw : w ∈ st.whites) {x : D}
    (hx : x ∈ w.ds) : (e x).val ∈ (r.faces.getD (faceOf r (e x).val) ([], [], 0)).1 := by
  obtain ⟨f', hf', hm⟩ := face_of_white hd hw
  have hxi : (e x).val ∈ f'.1 := by
    obtain ⟨-, j', t, hds, -, -⟩ := hm
    rw [hds, List.mem_rotate] at hx
    exact mem_face_of_dartsOf e hx
  rw [(faceOf_getD hI.facesNodup.1 hf' hxi).1]
  exact hxi

/-- **The merged content before the closings** (both opposite faces inner): on the reading of the merged face before the
normal forms it reads the maps of the two opposite faces of the black bigon at their readings, times the joins of the
fresh legs, at every labelling valid on the readings of the two old faces. -/
theorem sb_pre_value (hK : K.DetachedLocal) (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ}
    {e₀ : D} {pl : BBPlan D} (dat : BBData ((st.liftAt c).bbNorm e₀) pl)
    (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (move₁ : BigonAt ((st.liftAt c).bbNorm e₀).S ((st.liftAt c).bbNorm e₀).OuterP pl.e₁)
    (fresh : BBFresh Kt ((st.liftAt c).bbNorm e₀) pl) (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d)
    (H : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (((st.liftAt c).bbNorm e₀).bbJ pl)
      (((st.liftAt c).bbNorm e₀).bbI pl))
    (hf₁ : r.sbF₁ d ∈ r.faces) (hf₂ : r.sbF₂ d ∈ r.faces)
    (hnd : (((st.liftAt c).bbNorm e₀).bbA₂ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++ pl.zpy ++
      pl.zLy.reverse ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++
      pl.zLx ++ pl.zpx.reverse ++ itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl))).Nodup)
    (ℓ : ℕ → ℕ)
    (hv₁ : Valid K.A.dim ((readingLegs r.program nm (Record.faceReading (r.sbF₁ d))).map st.ltr)
      ((readingLegs r.program nm (Record.faceReading (r.sbF₁ d))).map ℓ))
    (hv₂ : Valid K.A.dim ((readingLegs r.program nm (Record.faceReading (r.sbF₂ d))).map st.ltr)
      ((readingLegs r.program nm (Record.faceReading (r.sbF₂ d))).map ℓ)) :
    contentMap K (r.sb d) (r.exprs.length + 7)
        ((readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (r.sbReading₀ d)).map ℓ) =
      pl.R₂ ((intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++
          itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl)) ++
          ((st.liftAt c).bbNorm e₀).bbA₂ pl).map ℓ) *
        pl.R₁ ((intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl).map ℓ) *
        (joinVal pl.zpx pl.zpy ℓ * joinVal pl.zLx pl.zLy ℓ) := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  obtain ⟨⟨w₁, hw₁, j₁, hW₁, hL₁⟩, ⟨w₂, hw₂, j₂, hW₂, hL₂⟩⟩ := bbW_link hu hp spot e₀ dat
  obtain ⟨hr₁, hr₂, -⟩ := dat.readings inv₁ move₁ fresh
  obtain ⟨b₁, b₂, b₃⟩ := sb_W_blocks hd hu hp spot hI hs dat inv₁ move₁ fresh he he₀
  have hx₁ : S₀.bbRe₁ pl = st.S.right e₀ := by show S₀.S.right pl.e₁ = _; rw [he]; rfl
  have hx₂ : S₀.bbRe₂ pl = st.S.right (facePerm st.S e₀) := by
    show S₀.S.right (facePerm S₀.S pl.e₁) = _; rw [he]; rfl
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => hd.2.1.2.1 z
  have hFx : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z).val := sb_enum_face hd.2.1.1 hd.2.1.2.1
  have hQ : (e (S₀.bbRe₁ pl)).val = r.graph.sbQ d := by rw [hx₁, hRx, he₀]; rfl
  have hP : (e (S₀.bbRe₂ pl)).val = r.graph.sbP d := by rw [hx₂, hRx, hFx, he₀]; rfl
  have hlift : ∀ {w : WRec D}, w ∈ st.whites → ∀ {L : List D}, (∃ j, L = w.ds.rotate j) →
      S₀.deco.reading L = st.deco.reading L := by
    intro w hw L hL
    show (st.liftAt c).deco.reading L = _
    rw [OState.liftAt_deco]
    obtain ⟨j, rfl⟩ := hL
    exact st.deco.reading_withSeg_of_not c _ fun w' hw' => spot.inner_not hu hp hw w' (List.mem_rotate.mp hw')
  have hI' : r.stretchItems (e (st.S.right (S₀.bbRe₁ pl))).val = stretchItemsOf (r.sbParts d).I := by
    rw [hx₁, hinv, he₀]; rfl
  have hJ' : r.stretchItems (e (st.S.right (S₀.bbRe₂ pl))).val = stretchItemsOf (r.sbParts d).J := by
    rw [hx₂, hinv, hFx, he₀]; rfl
  have hfI : readingLegs r.program nm (stretchItemsOf (r.sbParts d).I) = intervalLegs (S₀.bbI pl) := by
    rw [← hI', ← fringe_legs hd hs, hx₁, hinv, ← he]; rfl
  have hfJ : readingLegs r.program nm (stretchItemsOf (r.sbParts d).J) = intervalLegs (S₀.bbJ pl) := by
    rw [← hJ', ← fringe_legs hd hs, hx₂, hinv, ← he]; rfl
  have hxw₁ : S₀.bbRe₁ pl ∈ w₁.ds :=
    List.mem_rotate.mp (hW₁ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  have hxw₂ : S₀.bbRe₂ pl ∈ w₂.ds :=
    List.mem_rotate.mp (hW₂ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨-, hlegs₁, hval₁⟩ := white_endAt hd hI hw₁ ⟨j₁, hW₁⟩ (x := S₀.bbRe₁ pl)
    (by simpa using List.getLast?_concat (l := pl.w₁ :: pl.L₁) (a := S₀.bbRe₁ pl))
  obtain ⟨-, hlegs₂, hval₂⟩ := white_endAt hd hI hw₂ ⟨j₂, hW₂⟩ (x := S₀.bbRe₂ pl)
    (by simpa using List.getLast?_concat (l := pl.w₂ :: pl.L₂) (a := S₀.bbRe₂ pl))
  rw [hQ] at hlegs₁ hval₁
  rw [hP] at hlegs₂ hval₂
  have hi₁ : r.graph.sbQ d ∈ (r.sbF₁ d).1 := by
    have := dart_mem_face hd hI hw₁ hxw₁; rw [hQ] at this; exact this
  have hi₂ : r.graph.sbP d ∈ (r.sbF₂ d).1 := by
    have := dart_mem_face hd hI hw₂ hxw₂; rw [hP] at this; exact this
  have hpre₁ : stretchItemsOf (r.sbParts d).I <+: (r.sbG₁ d).2.1.getLastD [] := by
    have := white_last_prefix hd hI hw₁ hxw₁; rw [hI', hQ] at this; exact this
  have hpre₂ : stretchItemsOf (r.sbParts d).J <+: (r.sbG₂ d).2.1.getLastD [] := by
    have := white_last_prefix hd hI hw₂ hxw₂; rw [hJ', hP] at this; exact this
  have hX₁ : readingLegs r.program nm (Record.faceReading ((r.sbG₁ d).1, (r.sbG₁ d).2.1, 0)) =
      readingLegs r.program nm (stretchItemsOf (r.sbParts d).I) ++ S₀.bbA₁ pl := by
    have := hlegs₁
    rw [← hlift hw₁ ⟨j₁, hW₁⟩, hr₁, ← hfI] at this
    exact this
  have hX₂ : readingLegs r.program nm (Record.faceReading ((r.sbG₂ d).1, (r.sbG₂ d).2.1, 0)) =
      readingLegs r.program nm (stretchItemsOf (r.sbParts d).J) ++ (itemLegs (S₀.seg (S₀.bbH₂ pl)) ++ S₀.bbA₂ pl) := by
    have := hlegs₂
    rw [← hlift hw₂ ⟨j₂, hW₂⟩, hr₂, ← hfJ, List.append_assoc] at this
    exact this
  have hN₁ := sb_rotation r.program nm (r.sbF₁ d) (r.graph.sbQ d) (hI.facesNodup.2.2 _ hf₁) hi₁ _ _ hpre₁ hX₁
  have hN₂ := sb_rotation r.program nm (r.sbF₂ d) (r.graph.sbP d) (hI.facesNodup.2.2 _ hf₂) hi₂ _ _ hpre₂ hX₂
  rw [hfI] at hN₁
  rw [hfJ] at hN₂
  have hb₂ : (itemLegs (S₀.seg (S₀.bbH₂ pl))).length =
      sbItemsLen r.program (((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length) := by
    rw [← b₃, readingLegs_length]
  have hlI : (intervalLegs (S₀.bbI pl)).length = r.sbLI d := by
    rw [← hfI, readingLegs_length, sbItemsLen_stretchItemsOf]; rfl
  have hfit : ∀ f ∈ leftTrees ((r.sbParts d).J ++ (r.sbParts d).I), f.2.ReadoutsFit r.program := by
    intro f hf
    have hf' := (List.mem_filter.mp hf).1
    rcases List.mem_append.mp hf' with h | h
    · exact (Record.fine_stretch hI _ f h).2.2
    · exact (Record.fine_stretch hI _ f h).2.2
  have hlL : (lLegs (S₀.bbJ pl ++ S₀.bbI pl)).length = r.sbLL d := by
    rw [H.fr.lLegs, length_stretchLegs _ _ _ hfit]; rfl
  have hc₁ : contentMap K r (r.sbF₁ d).2.2 ((readingLegs r.program nm (Record.faceReading (r.sbF₁ d))).map ℓ) =
      pl.R₁ ((intervalLegs (S₀.bbI pl) ++ S₀.bbA₁ pl).map ℓ) := by
    rw [← hr₁, hL₁ ℓ]; exact (hval₁ ℓ hv₁).symm
  have hc₂ : contentMap K r (r.sbF₂ d).2.2 ((readingLegs r.program nm (Record.faceReading (r.sbF₂ d))).map ℓ) =
      pl.R₂ ((intervalLegs (S₀.bbJ pl) ++ itemLegs (S₀.seg (S₀.bbH₂ pl)) ++ S₀.bbA₂ pl).map ℓ) := by
    rw [← hr₂, hL₂ ℓ]; exact (hval₂ ℓ hv₂).symm
  rw [sbReading₀_legs hd hu hp spot hI hs dat inv₁ move₁ fresh he he₀ H hf₁ hf₂ hnd,
    Record.sb_merged_value hK hI d hf₁ hf₂ nm _ _ _ _ _ _ _ _ _ ℓ (by rw [H.lzpy, hlI]) (by rw [H.lzpx, hlI])
      (by rw [H.lzLy, hlL]) (by rw [H.lzLx, hlL]) hN₂ hN₁ hb₂, hc₁, hc₂]

end Pre

end SymPlGH.Paper.Section14Record