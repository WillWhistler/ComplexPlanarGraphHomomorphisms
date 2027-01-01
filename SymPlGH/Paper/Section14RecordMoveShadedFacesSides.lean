module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesDeadState

/-!
# The strip pairs that the cleaning sums in a face (proof of Lemma 14.23)

A leg read by a face of an unmarked state is a leg of the state (`uinv_reading_mem_legs`). When the cleaning removes
exactly the names on the sides of some strip pairs `D` of the state with distinct names, the strip pairs that a face
form of the cleaning sums in a face have as sides exactly the names of `D` read in the face, and their atoms are those
of the pairs of `D` read in the face (`FaceForm.sides_iff`, `FaceForm.atoms_perm`). In particular a face that reads
no name of `D` sums over nothing (`FaceForm.sides_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **A leg read by a face of an unmarked state is a leg of the state.** -/
theorem uinv_reading_mem_legs {t : OState D} (hu : UInv Kt letters decs PM t) {L : List D}
    (hL : L ∈ t.whites.map (·.ds) ++ facePieces t.pieces) {n : ℕ} (hn : n ∈ itemLegs (t.deco.reading L)) :
    n ∈ t.legs := by
  refine hu.legs_obj.mem_iff.mp ?_
  obtain ⟨w, hw, w', hw', hx⟩ := Deco.mem_reading (mem_itemLegs.mp hn)
  unfold Deco.entry at hx
  unfold OState.objLegs
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨m, hm, e⟩ := List.mem_map.mp hx
    cases e
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_flatMap.mpr ⟨_, uinv_right_black hu hL hw, hm⟩
  · have hwh : t.black (t.S.right w') = false := by
      rw [OState.black_right]; exact uinv_face_white hu hL w' hw'
    obtain ⟨u, hu', hds⟩ := uinv_white_mem hu hwh
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, hu', ?_⟩))
    rw [CTree.legs_eq_items, hu.items u hu']
    refine List.mem_filterMap.mpr ⟨Sum.inl n, List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, hds, rfl⟩, ?_⟩, rfl⟩
    unfold OState.cornerItems
    rw [if_neg (by rw [hwh]; decide)]
    exact hx

mutual
theorem CTree.mem_stripPairs_of_dead {q : List ℕ × List ℕ} : ∀ {T : CTree}, q ∈ T.deadPairs → q ∈ T.stripPairs
  | .copy cs, h => CForest.mem_stripPairs_of_dead (cs := cs) h
  | .strip W a b c, h => by
    simp only [CTree.deadPairs, List.mem_append] at h
    simp only [CTree.stripPairs, List.mem_cons]
    rcases h with h | h
    · exact .inr (CTree.mem_stripPairs_of_dead h)
    · split at h
      · simp at h
      · simp only [List.mem_singleton] at h
        exact .inl h
  | .decoder _ _, h => by simp [CTree.deadPairs] at h
  | .leaf _, h => by simp [CTree.deadPairs] at h

theorem CForest.mem_stripPairs_of_dead {q : List ℕ × List ℕ} : ∀ {cs : CForest}, q ∈ CForest.deadPairs cs →
    q ∈ cs.stripPairs
  | .nil, h => by simp [CForest.deadPairs] at h
  | .cons t rest, h => by
    simp only [CForest.deadPairs, List.mem_append] at h
    simp only [CForest.stripPairs, List.mem_append]
    rcases h with h | h
    · exact .inl (CTree.mem_stripPairs_of_dead h)
    · exact .inr (CForest.mem_stripPairs_of_dead h)
end

/-- **The sides that a face form sums are the removed legs read in the face**: when the cleaning removes from the legs
read in a face exactly those of `Dl`, the sides of the strip pairs of a face form are the names of `Dl` read in the
face. -/
theorem pairSides_iff_removed {st st' : OState D} {L : List D} {ps : List (List ℕ × List ℕ)} {Dl : List ℕ}
    (hside : ∀ n ∈ pairSides ps, n ∈ itemLegs (st.deco.reading L) ∧ n ∉ st'.legs)
    (hrd : st'.deco.reading L = (st.deco.reading L).filter (ghostKeep (pairSides ps)))
    (hrl : ∀ n ∈ itemLegs (st'.deco.reading L), n ∈ st'.legs)
    (hrem : ∀ n ∈ itemLegs (st.deco.reading L), n ∉ st'.legs ↔ n ∈ Dl) (n : ℕ) :
    n ∈ pairSides ps ↔ n ∈ itemLegs (st.deco.reading L) ∧ n ∈ Dl := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := hside n h
    exact ⟨h₁, (hrem n h₁).mp h₂⟩
  · rintro ⟨h₁, h₂⟩
    by_contra hn
    have h₃ : n ∈ itemLegs (st'.deco.reading L) := by
      rw [hrd]; exact (mem_itemLegs_filter _ _).mpr ⟨h₁, hn⟩
    exact (hrem n h₁).mpr h₂ (hrl n h₃)

/-- **The strip pairs that a face form sums are fixed by their sides, up to atoms**: two lists of strip pairs of an
unmarked state with distinct names on their sides and the same names have the same atoms up to order. -/
theorem atoms_of_sides {st : OState D} (hu : UInv Kt letters decs PM st) {ps qs : List (List ℕ × List ℕ)}
    (hps : ∀ p ∈ ps, st.HasStrip p) (hqs : ∀ q ∈ qs, st.HasStrip q) (hnp : (pairSides ps).Nodup)
    (hnq : (pairSides qs).Nodup) (hs : ∀ n, n ∈ pairSides ps ↔ n ∈ pairSides qs) :
    (atomsOf ps).Perm (atomsOf qs) :=
  atomsOf_perm_of_cover (OState.stripFamily_nodup hu) (fun p hp => OState.mem_stripFamily (hps p hp))
    (fun q hq => OState.mem_stripFamily (hqs q hq)) hnp hnq hs

/-- The dead strips of the first two vertex trees have distinct names on their sides. -/
theorem pairSides_dead_nodup {st : OState D} (hu : UInv Kt letters decs PM st) {v₁ v₂ : VRec D}
    {rest : List (VRec D)} (hv : st.verts = v₁ :: v₂ :: rest) :
    (pairSides (v₁.tree.deadPairs ++ v₂.tree.deadPairs)).Nodup := by
  have hobj : st.objLegs.Nodup := hu.legs_obj.nodup_iff.mpr hu.legs_nodup
  unfold OState.objLegs at hobj
  rw [hv] at hobj
  simp only [List.flatMap_cons, List.append_assoc] at hobj
  have h₁₂ : (v₁.tree.legs ++ v₂.tree.legs).Nodup := by
    rw [← List.append_assoc] at hobj
    exact hobj.sublist (List.sublist_append_left _ _)
  have hp : (v₁.tree.legs ++ v₂.tree.legs).Perm (((CTree.clearDead v₁.tree).legs ++ (CTree.clearDead v₂.tree).legs) ++
      pairSides (v₁.tree.deadPairs ++ v₂.tree.deadPairs)) := by
    have a := CTree.legs_perm_clearDead v₁.tree
    have b := CTree.legs_perm_clearDead v₂.tree
    rw [pairSides_append]
    refine perm_of_count fun x => ?_
    have e₁ := (List.perm_iff_count.mp a) x
    have e₂ := (List.perm_iff_count.mp b) x
    simp only [List.count_append] at e₁ e₂ ⊢
    omega
  exact (hp.nodup_iff.mp h₁₂).of_append_right

variable {K : RecordKit} {r : Record} {d : ℕ} {nm : Naming}

/-- **The ghost strips of the shaded bigon in a face** (proof of Lemma 14.23): the cleaning after the shaded bigon sums,
in every face, over strip pairs whose sides are exactly the names on the sides of the crossings that the normal forms
remove, as read in the face; in the merged face, which reads all of them, they have the names and the atoms of the
pairs of sides of the removed crossings. -/
theorem SBCase.ghost_stubs (hI : RunInv K r) (k : SBCase D)
    (hu : UInv Kt letters decs PM (k.next Kt).strip) {ds₀ : List k.Dart} (hp : (k.next Kt).strip.pieces = [.face ds₀])
    (hfr : ∀ e ∈ (k.next Kt).strip.blacks.flatten, ∀ f ∈ (k.next Kt).strip.fringes e,
      f.2.hasGhost = false ∧ notGhostF f = true)
    (hrest : ∀ v ∈ k.pl.restV.filterMap (VRec.pullTo (k.move₁.cut k.S₀.C).flag), v.tree.stripMarks.LeglessGhosts)
    (H : SBGraftIn Kt r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy (k.S₀.bbJ k.pl) (k.S₀.bbI k.pl))
    (X₀ Y₀ : CTree)
    (hX : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm) X₀.clean)
    (hY : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm) Y₀.clean)
    (hdisX : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hdisY : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hrootX : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 ≠
        r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) ∈
        (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames)
    (hrootY : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠
        r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames)
    (hTx : k.pl.Tx.stripMarks.clean = (sbAx r.graph X₀ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).clean)
    (hTy : k.pl.Ty.stripMarks.clean = (sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).clean)
    (hcP : k.S₀.cname (k.S₀.bbRe₂ k.pl) = r.graph.sbCname (r.graph.sbP d))
    (hcQ : k.S₀.cname (k.S₀.bbRe₁ k.pl) = r.graph.sbCname (r.graph.sbQ d))
    (hmP : r.graph.sbCname (r.graph.sbP d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbP d) ≠ markTwo)
    (hmQ : r.graph.sbCname (r.graph.sbQ d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbQ d) ≠ markTwo)
    (hgX : markOne ∉ (k.S₀.bbXg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbXg k.pl Kt).leaves)
    (hgY : markOne ∉ (k.S₀.bbYg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbYg k.pl Kt).leaves)
    {a b : VRec k.Dart} (hpx : (k.S₀.bbX' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some a)
    (hpy : (k.S₀.bbY' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some b)
    {L : List k.Dart} (hL₀ : L ∈ (k.next Kt).strip.whites.map (·.ds) ++ facePieces (k.next Kt).strip.pieces)
    (hL : L ∈ ((k.next Kt).strip.clean₃ Kt).whites.map (·.ds) ++ facePieces ((k.next Kt).strip.clean₃ Kt).pieces)
    {ps : List (List ℕ × List ℕ)} (hps : ∀ p ∈ ps, (k.next Kt).strip.HasStrip p) (hnd : (pairSides ps).Nodup)
    (hside : ∀ n ∈ pairSides ps, n ∈ itemLegs ((k.next Kt).strip.deco.reading L) ∧
      n ∉ ((k.next Kt).strip.clean₃ Kt).legs)
    (hrd : ((k.next Kt).strip.clean₃ Kt).deco.reading L =
      ((k.next Kt).strip.deco.reading L).filter (ghostKeep (pairSides ps))) :
    (∀ n, n ∈ pairSides ps ↔ n ∈ itemLegs ((k.next Kt).strip.deco.reading L) ∧
        n ∈ closeNames (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (NormStep.stubs (r.sbParts d).steps)) ∧
      ((∀ n ∈ closeNames (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (NormStep.stubs (r.sbParts d).steps), n ∈ itemLegs ((k.next Kt).strip.deco.reading L)) →
        (closeNames (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (NormStep.stubs (r.sbParts d).steps)).Perm (pairSides ps) ∧
        (atomsOf (closePairs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (NormStep.stubs (r.sbParts d).steps))).Perm (atomsOf ps)) := by
  set st := (k.next Kt).strip with hst
  obtain ⟨v₁, v₂, rest, hv, hrestEq, hatoms, hsides⟩ := SBCase.dead_pairs hI k H X₀ Y₀ hX hY hdisX hdisY hrootX
    hrootY hTx hTy hcP hcQ hmP hmQ hgX hgY hpx hpy
  have hrest' : ∀ v ∈ rest, v.tree.LeglessGhosts := by
    rw [hrestEq]
    intro v hv'
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv'
    exact hrest u hu'
  have hu' := uinv_clean₃' hu hp
  have hrem : ∀ n ∈ itemLegs (st.deco.reading L), n ∉ (st.clean₃ Kt).legs ↔
      n ∈ pairSides (v₁.tree.deadPairs ++ v₂.tree.deadPairs) := fun n hn =>
    OState.clean₃_removed hu hp hfr hv hrest' (uinv_reading_mem_legs hu hL₀ hn)
  have hiff := pairSides_iff_removed hside hrd (fun n hn => uinv_reading_mem_legs hu' hL hn) hrem
  refine ⟨fun n => (hiff n).trans (and_congr_right fun _ => hsides.mem_iff.symm), fun hcl => ?_⟩
  have hiff' : ∀ n, n ∈ pairSides ps ↔ n ∈ closeNames (r.sb d).program
      (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (NormStep.stubs (r.sbParts d).steps) := fun n =>
    (hiff n).trans ⟨fun h => hsides.mem_iff.mpr h.2, fun h => ⟨hcl n h, hsides.mem_iff.mp h⟩⟩
  have hdn := pairSides_dead_nodup hu hv
  have hnc := hsides.nodup_iff.mpr hdn
  refine ⟨(List.perm_ext_iff_of_nodup hnc hnd).mpr fun n => (hiff' n).symm, ?_⟩
  have hqs : ∀ q ∈ v₁.tree.deadPairs ++ v₂.tree.deadPairs, st.HasStrip q := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl ⟨v₁, by rw [hv]; exact List.mem_cons_self, CTree.mem_stripPairs_of_dead hq⟩
    · exact Or.inl ⟨v₂, by rw [hv]; exact List.mem_cons_of_mem _ List.mem_cons_self,
        CTree.mem_stripPairs_of_dead hq⟩
  exact hatoms.trans (atoms_of_sides hu hqs hps hdn hnd fun n =>
    hsides.mem_iff.symm.trans (hiff' n).symm)

end SymPlGH.Paper.Section14Record