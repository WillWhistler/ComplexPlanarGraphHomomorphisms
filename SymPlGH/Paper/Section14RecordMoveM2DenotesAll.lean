module

public import SymPlGH.Paper.Section14RecordMoveM2DenotesNext
public import SymPlGH.Paper.Section14RecordMoveM2DenotesReadouts
public import SymPlGH.Paper.Section14RecordMoveM2AssemblyMerged
public import SymPlGH.Paper.Section14RecordMoveShadedTreesGhosts

/-!
# The record after the contraction describes the cleaned state (Lemma 14.8 with Lemma 14.23)

The cleaning of a state keeps every vertex record with the cleaned tree of its tree with the strips on legs that end
nowhere removed (`forall₂_ghostRel_clean₃`); a tree of the cleaned state of a clean state is the cleaned tree of what
it came from (`clean_of_ghostRel`). So the merged vertex of the cleaned state after the contraction matches the merged
tree of the record (`M2Run.clean_head`), and with the other vertex records, the fringes, the faces, the letters, the
readout leaves, the legs and the corners, the record after the move describes the cleaned state after the move
(`M2Run.denotes_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The cleaning and the trees without dead strips -/

section Generic

variable {D : Type} [Fintype D] [DecidableEq D] (Kt : OpenKit)

/-- **Wrapping a ghost root keeps the liveness and the cleaned tree without dead strips.** -/
theorem ghostRel_wrap (v : VRec D) : GhostRel v ⟨v.root, v.ds, v.tree.wrapGhost⟩ := by
  rcases v.tree.wrapGhost_cases with e | e
  · refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [e]
  · have hg : v.tree.isGhost = true := by
      cases hv : v.tree with
      | strip W a b c =>
        rw [hv] at e
        simp only [CTree.wrapGhost] at e
        split at e
        · simpa [CTree.isGhost] using (by assumption : c.isGhost = true)
        · cases e
      | copy _ => rw [hv] at e; cases e
      | decoder _ _ => rw [hv] at e; cases e
      | leaf _ => rw [hv] at e; cases e
    have hl := CTree.live_of_isGhost hg
    refine ⟨rfl, rfl, ?_, ?_⟩
    · show CTree.live v.tree.wrapGhost = CTree.live v.tree
      rw [e]; simp [CTree.live, CForest.live, hl]
    · show (CTree.clearDead v.tree.wrapGhost).clean = (CTree.clearDead v.tree).clean
      rw [e, CTree.clean_clearDead_dead _ hl]
      simp only [CTree.clearDead, CForest.clearDead, CTree.clean_copy, CForest.clean,
        CTree.clean_clearDead_dead _ hl, CTree.isEmptyCopy, ↓reduceIte]
      rfl

/-- **The cleaning keeps every vertex record, with its liveness and its cleaned tree without dead strips.** -/
theorem forall₂_ghostRel_clean₃ (st : OState D) : List.Forall₂ GhostRel st.verts (st.clean₃ Kt).verts := by
  have h₁ := forall₂_dropGhost_iterate Kt (ghostSize st) st
  have h₃ := forall₂_dropGhost_iterate Kt (ghostSize (st.dropGhosts Kt).wrapRoot) (st.dropGhosts Kt).wrapRoot
  have h₂ : List.Forall₂ GhostRel (st.dropGhosts Kt).verts ((st.dropGhosts Kt).wrapRoot).verts := by
    show List.Forall₂ GhostRel (st.dropGhosts Kt).verts
      ((st.dropGhosts Kt).verts.map fun v => (⟨v.root, v.ds, v.tree.wrapGhost⟩ : VRec D))
    generalize (st.dropGhosts Kt).verts = l
    induction l with
    | nil => exact .nil
    | cons v l ih => exact .cons (ghostRel_wrap v) ih
  exact forall₂_ghostRel_trans (forall₂_ghostRel_trans h₁ h₂) h₃

mutual
/-- A tree without ghosts that is not a ghost has a leaf or a decoder. -/
theorem CTree.live_of_noGhost_m2d : ∀ {t : CTree}, t.hasGhost = false → t.isGhost = false → CTree.live t = true
  | .copy .nil, _, h => by simp [CTree.isGhost] at h
  | .copy (.cons u rest), hg, _ => by
    simp only [CTree.hasGhost, CForest.hasGhost, Bool.or_eq_false_iff] at hg
    simp [CTree.live, CForest.live, CTree.live_of_noGhost_m2d hg.1.2 hg.1.1]
  | .strip _ _ _ c, hg, hi => CTree.live_of_noGhost_m2d (t := c) hg hi
  | .decoder _ _, _, _ => rfl
  | .leaf _, _, _ => rfl
end

/-- **A tree without ghosts nor ghost strips related to a tree is the cleaned tree of that tree without its dead
strips.** -/
theorem clean_of_ghostRel {v w : VRec D} (h : GhostRel v w) (hg : w.tree.hasGhost = false)
    (hn : w.tree.NoGhostStrip) : w.tree.clean = (CTree.clearDead v.tree).clean := by
  cases hl : CTree.live v.tree
  · have hw : CTree.live w.tree = false := by rw [h.2.2.1, hl]
    have hgh : w.tree.isGhost = true := by
      cases hi : w.tree.isGhost
      · rw [CTree.live_of_noGhost_m2d hg hi] at hw; exact absurd hw (by decide)
      · rfl
    rw [CTree.eq_nil_of_isGhost hn hgh, CTree.clean_clearDead_dead _ hl]
    rfl
  · have hw : CTree.live w.tree = true := by rw [h.2.2.1, hl]
    rw [← h.2.2.2, CTree.clearDead_of_noGhost _ hg hw]

end Generic

/-! ## The merged vertex -/

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r' : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- The merged record after the contraction: rooted at a survivor of `ra`, with the merged tree, marks made
trivial. -/
theorem M2Run.next_verts_head (R : M2Run Kt K letters decs PM r nm d st) :
    ∃ (y₀ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart) (ds₀ : List _),
      (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y₀ = st.S.left⁻¹ (st.S.right R.x₀) ∧
      R.next.verts = ⟨y₀, ds₀, (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys).tree.stripMarks⟩ ::
        R.next.verts.tail := by
  obtain ⟨y₀, hy₀⟩ := m2ra_survives ((st.liftAt R.c).m2Norm R.x₀).C R.move₁
  refine ⟨y₀, pullList (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag
    (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys).ds, hy₀, ?_⟩
  show List.map (fun v => (⟨v.root, v.ds, v.tree.stripMarks⟩ : VRec _))
      ((((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys :: (st.liftAt R.c).m2Rest₃ R.x₀).filterMap
        (VRec.pullTo (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag)) = _
  have hpull : VRec.pullTo (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag
      (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys) =
      some ⟨y₀, pullList (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag
        (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys).ds,
        (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys).tree⟩ := by
    unfold VRec.pullTo
    have : (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys).root =
        (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y₀ := hy₀.symm
    rw [this, pullList_cons_image]
  rw [List.filterMap_cons_some hpull, R.next_verts_tail]
  rfl

/-- **The vertex records of the cleaned state after the contraction match the vertex trees of the record after the
move.** -/
theorem M2Run.clean_verts (hD : Denotes Kt K r nm st) (hc : st.Clean) (hu : UInv Kt letters decs PM st)
    (hI : RunInv K r) (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁)
    (hI₁ : RunInvCore K r₁) (h : m2Core r₁ d = some r')
    (e' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin r'.graph.count)
    (he' : ∀ y, (e' y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) :
    ∃ vs : List (VRec (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart), vs.Perm (R.next.clean₃ Kt).verts ∧
      List.Forall₂ (fun (v : VRec _) (w : ℕ × RTree) => (e' v.root).val = w.1 ∧
        CTree.Matches Kt ((R.next.clean₃ Kt).C.shore v.root) v.tree
          (w.2.toCTree r'.program (r₁.m2Naming nm d R.yf R.ys))) vs r'.vertexTrees := by
  obtain ⟨vs, hvs, hF⟩ := R.clean_rest hc hu hI hA hI₁ h e' he'
  obtain ⟨y₀, ds₀, hy₀, hhead⟩ := R.next_verts_head
  have hg := forall₂_ghostRel_clean₃ Kt R.next
  rw [hhead] at hg
  obtain ⟨w₀, ws, hw, hgh, hgt⟩ : ∃ w₀ ws, (R.next.clean₃ Kt).verts = w₀ :: ws ∧
      GhostRel ⟨y₀, ds₀, (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys).tree.stripMarks⟩ w₀ ∧
      List.Forall₂ GhostRel R.next.verts.tail ws := by
    revert hg
    generalize (R.next.clean₃ Kt).verts = l
    intro hg
    cases hg with
    | cons h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  have hwt : (R.next.clean₃ Kt).verts.tail = ws := by rw [hw]; rfl
  rw [hwt] at hvs
  refine ⟨w₀ :: vs, by rw [hw]; exact hvs.cons w₀, ?_⟩
  have hT : r'.vertexTrees = (rankBelow (r.graph.m2Keep (r.m2z d)) (r.graph.m2ra (r.m2z d)), (r₁.m2dNf d).1) ::
      r'.vertexTrees.tail := by rw [m2Core_vertexTrees_d h, hA.m2z, hA.graph]; rfl
  rw [hT]
  refine .cons ⟨?_, ?_⟩ hF
  · rw [← hgh.1, he', hy₀, ← m2ra_enum r.graph R.e R.hL R.hR, R.hx]
  · -- the merged tree
    have hcl := clean_clean₃ Kt R.next
    have hw₀ : w₀ ∈ (R.next.clean₃ Kt).verts := by rw [hw]; exact List.mem_cons_self
    have hcleq := clean_of_ghostRel hgh (hcl.1.1 w₀ hw₀) (hcl.2 w₀ hw₀)
    obtain ⟨u, hu₁, hFz, hM, hroot⟩ := R.z_tree hu
    obtain ⟨-, -, hz'⟩ := R.record_facts hu
    have hzr : (r.treeAt (r.m2z d)).2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem (treeAt_mem_d hz'))
    have hok := hu.tree_ok u hu₁
    rw [hroot] at hok
    have hW : intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) =
        piecesWord r₁.program (intervalPieces (r₁.m2Fz d)) := by
      obtain ⟨more₀, hm₀⟩ := hA.program
      rw [hFz, m2_intervalWord_pieces hD hu hI R u.tree hM hok.1 hok.2.1, hm₀, hA.m2Fz,
        piecesWord_append_d _ _ _ (m2Pieces_below hI.toCore)]
      rfl
    have hy : intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) = r₁.m2OldLegs nm d := by
      rw [hFz, hA.m2OldLegs hI.toCore nm d hz']
      exact (m2OldLegs_eq_intervalLegs (K := K) R.e R.hR R.hL R.hFr hI.fit d R.hx u.tree hM.1.legs
        (hI.fit _ hzr)).symm
    have hMM := R.merged_matches hu hI hA hI₁ hW hy ((R.next.clean₃ Kt).C.shore w₀.root)
    rw [m2Core_program_d h]
    exact hMM.of_clean hcleq

/-! ## The description of the cleaned state -/

/-- **The record after the contraction describes the cleaned state after the move**, given the faces (the white
faces and the outer face of the cleaned state matching the faces of the record). -/
theorem M2Run.denotes_next (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (hI : RunInv K r) (laws : KitLaws Kt letters decs) (R : M2Run Kt K letters decs PM r nm d st)
    {r₁ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁) (h : m2Core r₁ d = some r')
    (hu'' : UInv Kt letters decs PM (R.next.clean₃ Kt))
    (hFaces : ∀ e' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin r'.graph.count,
      (∀ y, (e' y).val = rankBelow (r.graph.m2Keep (r.m2z d))
        (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) →
      ∃ outer inner, r'.faces = outer :: inner ∧
        (∃ ds₀, (R.next.clean₃ Kt).pieces = [.face ds₀] ∧
          FaceMatch K r' (r₁.m2Naming nm d R.yf R.ys) e' (R.next.clean₃ Kt).frame.dc.entry
            (R.next.clean₃ Kt).ltr outer ds₀ (R.next.clean₃ Kt).outerMap (R.next.clean₃ Kt).frame.outerReading) ∧
        ∃ ws : List (WRec _), ws.Perm (R.next.clean₃ Kt).whites ∧
          List.Forall₂ (fun f (w : WRec _) =>
            FaceMatch K r' (r₁.m2Naming nm d R.yf R.ys) e' (R.next.clean₃ Kt).frame.dc.entry
              (R.next.clean₃ Kt).ltr f w.ds w.R ((R.next.clean₃ Kt).frame.dc.reading w.ds)) inner ws) :
    Denotes Kt K r' (r₁.m2Naming nm d R.yf R.ys) (R.next.clean₃ Kt) := by
  obtain ⟨e', he', hL', hR', hS', hC', hN'⟩ := R.clean_darts hA h
  have hV := R.clean_verts hD hc hu hI hA hI₁ h e' he'
  have hltr : (R.next.clean₃ Kt).ltr = st.ltr := (clean₃_kept Kt R.next).2.2.2.2.2.1
  refine ⟨hD.dim, ⟨e', hL', hR', hS', hC', hN', hV, R.clean_fringes hc hu hI laws hA hI₁ h e' he',
    Denotes.faces_of_piece (hFaces e' he')⟩,
    R.clean_letters hc hu hI laws hA hI₁ h e' he' hu'' hV hS', ?_,
    R.clean_legs hc hu hI laws hA hI₁ h e' he' hu'' hV hD, R.clean_corners hc hu hI laws hA hI₁ h e' he' hu'' hV⟩
  rw [hltr]
  exact R.next_readoutWords hD hu hI hA hI₁ h

end SymPlGH.Paper.Section14Record
