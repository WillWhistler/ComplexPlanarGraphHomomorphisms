module

public import SymPlGH.Paper.Section14RecordMoveShadedTrees
public import SymPlGH.Paper.Section14RecordMoveShadedSetup

/-!
# The trees of `x` and `y` after the shaded bigon (Lemma 14.9(a), proof of Lemma 14.23)

The state after the shaded bigon (`SBCase.final`) removes the ghosts of the stripped state, wraps the ghost roots
and removes the ghosts again. Every vertex record of it has the root and the darts of the record of the stripped
state, and its tree cleans like the stripped tree with its dead strips removed, live or not (`final_verts_clean`):
after the wrapping a dead root tree is an equality tensor, which cleans to the empty one. The first two records are
those of `x` and `y`, and their trees match the new trees of `x` and `y` of the record after the move, under its
program and the naming `sbNaming` (`SBCase.final_trees`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Live trees and equality tensors -/

/-- A tree that is live or an equality tensor. -/
def LiveOrCopy (t : CTree) : Prop := CTree.live t = true ∨ ∃ cs, t = .copy cs

theorem LiveOrCopy.dropGhost {t : CTree} (h : LiveOrCopy t) : LiveOrCopy t.dropGhost := by
  rcases h with h | ⟨cs, rfl⟩
  · exact Or.inl (by rw [CTree.live_dropGhost]; exact h)
  · exact Or.inr ⟨_, rfl⟩

theorem liveOrCopy_wrapGhost {t : CTree} (h : t.hasGhost = false) : LiveOrCopy t.wrapGhost := by
  cases t with
  | copy cs => exact Or.inr ⟨cs, rfl⟩
  | decoder _ _ => exact Or.inl rfl
  | leaf _ => exact Or.inl rfl
  | strip W a b c =>
    by_cases hc : c.isGhost = true
    · simp only [CTree.wrapGhost, hc, ite_true]
      exact Or.inr ⟨_, rfl⟩
    · simp only [CTree.wrapGhost, hc, Bool.false_eq_true, ite_false]
      exact Or.inl (CTree.live_of_noGhost c h (by simpa using hc))

/-- **A tree without ghosts that is live or an equality tensor has no dead strip, up to cleaning.** -/
theorem clean_eq_clearDead {t : CTree} (hg : t.hasGhost = false) (h : LiveOrCopy t) :
    t.clean = (CTree.clearDead t).clean := by
  rcases h with h | ⟨cs, rfl⟩
  · rw [CTree.clearDead_of_noGhost t hg h]
  · cases cs with
    | nil => rfl
    | cons u rest =>
      have hl : CTree.live (.copy (.cons u rest)) = true := by
        have h' : (CForest.cons u rest).hasGhost = false := hg
        simp only [CForest.hasGhost, Bool.or_eq_false_iff] at h'
        simp [CTree.live, CForest.live, CTree.live_of_noGhost u h'.1.2 h'.1.1]
      rw [CTree.clearDead_of_noGhost _ hg hl]

section State

variable {D : Type} [Fintype D] [DecidableEq D]

theorem ghostRel_wrapGhost (v : VRec D) : GhostRel v ⟨v.root, v.ds, v.tree.wrapGhost⟩ := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rcases v.tree.wrapGhost_cases with h | h <;> simp only [h]
    simp [CTree.live, CForest.live]
  · rcases v.tree.wrapGhost_cases with h | h <;> simp only [h]
    show (CForest.clean (.cons (CTree.clearDead v.tree) .nil)).collapse = _
    simp only [CForest.clean]
    split_ifs with he
    · rw [CTree.eq_of_isEmptyCopy he]; rfl
    · rfl

theorem forall₂_wrapRoot (st : OState D) : List.Forall₂ GhostRel st.verts st.wrapRoot.verts := by
  unfold OState.wrapRoot
  simp only
  induction st.verts with
  | nil => exact .nil
  | cons v vs ih => exact .cons (ghostRel_wrapGhost v) ih

theorem liveOrCopy_ghostVerts : ∀ vs : List (VRec D), (∀ v ∈ vs, LiveOrCopy v.tree) →
    ∀ w ∈ ghostVerts vs, LiveOrCopy w.tree
  | [], _, w, hw => by simp [ghostVerts] at hw
  | v :: vs, h, w, hw => by
    simp only [ghostVerts] at hw
    split_ifs at hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact (h v List.mem_cons_self).dropGhost
      · exact h w (List.mem_cons_of_mem _ hw)
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact h _ List.mem_cons_self
      · exact liveOrCopy_ghostVerts vs (fun u hu => h u (List.mem_cons_of_mem _ hu)) w hw

theorem liveOrCopy_dropGhost (Kt : OpenKit) (st : OState D) (h : ∀ v ∈ st.verts, LiveOrCopy v.tree) :
    ∀ w ∈ (st.dropGhost Kt).verts, LiveOrCopy w.tree := by
  unfold OState.dropGhost
  split
  · exact liveOrCopy_ghostVerts st.verts h
  · cases st.ghostEdge with
    | none => exact h
    | some e => exact h

theorem liveOrCopy_iterate (Kt : OpenKit) : ∀ (n : ℕ) (st : OState D), (∀ v ∈ st.verts, LiveOrCopy v.tree) →
    ∀ w ∈ ((OState.dropGhost Kt)^[n] st).verts, LiveOrCopy w.tree
  | 0, _, h => h
  | n + 1, st, h => by
    rw [Function.iterate_succ_apply]
    exact liveOrCopy_iterate Kt n _ (liveOrCopy_dropGhost Kt st h)

theorem forall₂_final_aux : ∀ {vs us : List (VRec D)}, List.Forall₂ GhostRel vs us →
    (∀ u ∈ us, u.tree.hasGhost = false ∧ LiveOrCopy u.tree) →
    List.Forall₂ (fun v u : VRec D => v.root = u.root ∧ v.ds = u.ds ∧
      u.tree.clean = (CTree.clearDead v.tree).clean) vs us
  | [], [], .nil, _ => .nil
  | _ :: _, u :: _, .cons hvu hr, hn => by
    refine .cons ⟨hvu.1, hvu.2.1, ?_⟩ (forall₂_final_aux hr fun w hw => hn w (List.mem_cons_of_mem _ hw))
    obtain ⟨h₁, h₂⟩ := hn u List.mem_cons_self
    rw [clean_eq_clearDead h₁ h₂, hvu.2.2.2]

/-- **The records after removing the ghosts, wrapping the ghost roots and removing the ghosts again**: the roots
and darts are kept, and every tree cleans like the tree before with its dead strips removed. -/
theorem final_verts_clean (Kt : OpenKit) (st : OState D) :
    List.Forall₂ (fun v u : VRec D => v.root = u.root ∧ v.ds = u.ds ∧
      u.tree.clean = (CTree.clearDead v.tree).clean) st.verts
      (((st.dropGhosts Kt).wrapRoot).dropGhosts Kt).verts := by
  have h₁ := forall₂_dropGhost_iterate Kt (ghostSize st) st
  have h₂ := forall₂_wrapRoot (st.dropGhosts Kt)
  have h₃ := forall₂_dropGhost_iterate Kt (ghostSize (st.dropGhosts Kt).wrapRoot) (st.dropGhosts Kt).wrapRoot
  refine forall₂_final_aux (forall₂_ghostRel_trans h₁ (forall₂_ghostRel_trans h₂ h₃)) fun u hu => ?_
  refine ⟨(dropGhosts_noGhost Kt _).1 u hu, ?_⟩
  refine liveOrCopy_iterate Kt _ _ ?_ u hu
  intro w hw
  obtain ⟨v, hv, rfl⟩ := mem_wrapRoot_verts hw
  exact liveOrCopy_wrapGhost ((dropGhosts_noGhost Kt st).1 v hv)

end State

/-! ## The trees of `x` and `y` -/

variable {K : RecordKit} {Kt : OpenKit} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D] [DecidableEq D]

theorem VRec.pullTo_tree {E : Type} {f : E ↪ D} {v : VRec D} {a : VRec E} (h : v.pullTo f = some a) :
    a.tree = v.tree := by
  unfold VRec.pullTo at h
  split at h
  · cases h
  · cases h; rfl

/-- **The trees of `x` and `y` after the shaded bigon match the new trees of the record** (Lemma 14.9(a)): the first
two records of the state after the move are those of `x` and `y`, with the roots and darts of the library's records
on the surviving darts, and at every side their trees match the normal forms `nx`, `ny` under the program and the
naming of the record after the move. -/
theorem SBCase.final_trees (hI : RunInv K r) (k : SBCase D)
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
    (hpy : (k.S₀.bbY' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some b) :
    ∃ u₁ u₂ rest, (k.final Kt).verts = u₁ :: u₂ :: rest ∧ u₁.root = a.root ∧ u₁.ds = a.ds ∧
      u₂.root = b.root ∧ u₂.ds = b.ds ∧ ∀ s : Bool,
      CTree.Matches Kt s u₁.tree ((r.sbParts d).nx.1.toCTree (r.sbParts d).ny.2.1.1
        (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)) ∧
      CTree.Matches Kt s u₂.tree ((r.sbParts d).ny.1.toCTree (r.sbParts d).ny.2.1.1
        (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)) := by
  have hv : (k.next Kt).verts = a :: b :: k.pl.restV.filterMap (VRec.pullTo (k.move₁.cut k.S₀.C).flag) := by
    show (k.S₀.bbX' k.pl Kt :: k.S₀.bbY' k.pl Kt :: k.pl.restV).filterMap _ = _
    rw [List.filterMap_cons_some hpx, List.filterMap_cons_some hpy]
  have hs : (k.next Kt).strip.verts = ⟨a.root, a.ds, a.tree.stripMarks⟩ :: ⟨b.root, b.ds, b.tree.stripMarks⟩ ::
      (k.pl.restV.filterMap (VRec.pullTo (k.move₁.cut k.S₀.C).flag)).map
        fun v => ⟨v.root, v.ds, CTree.stripMarks v.tree⟩ := by
    show (k.next Kt).verts.map _ = _
    rw [hv]; rfl
  have hf := final_verts_clean Kt (k.next Kt).strip
  rw [hs] at hf
  obtain ⟨u₁, us, hu₁, hus, e₁⟩ := List.forall₂_cons_left_iff.mp hf
  obtain ⟨u₂, rest, hu₂, -, e₂⟩ := List.forall₂_cons_left_iff.mp hus
  have hfin : (k.final Kt).verts = u₁ :: u₂ :: rest := by rw [← e₂]; exact e₁
  refine ⟨u₁, u₂, rest, hfin, hu₁.1.symm, hu₁.2.1.symm, hu₂.1.symm, hu₂.2.1.symm, fun s => ⟨?_, ?_⟩⟩
  · refine sb_x_matches hI H X₀ hX hdisX hrootX k.pl.Tx hTx hmP.1 hmP.2 hgX.1 hgX.2 u₁.tree ?_ s
    rw [hu₁.2.2, VRec.pullTo_tree hpx]
    show (CTree.clearDead (k.pl.Tx.substAt (k.S₀.cname (k.S₀.bbRe₂ k.pl)) (k.S₀.bbXg k.pl Kt)).stripMarks).clean = _
    rw [hcP]
    rfl
  · refine sb_y_matches hI H Y₀ hY hdisY hrootY k.pl.Ty hTy hmQ.1 hmQ.2 hgY.1 hgY.2 u₂.tree ?_ s
    rw [hu₂.2.2, VRec.pullTo_tree hpy]
    show (CTree.clearDead (k.pl.Ty.substAt (k.S₀.cname (k.S₀.bbRe₁ k.pl)) (k.S₀.bbYg k.pl Kt)).stripMarks).clean = _
    rw [hcQ]
    rfl

end SymPlGH.Paper.Section14Record
