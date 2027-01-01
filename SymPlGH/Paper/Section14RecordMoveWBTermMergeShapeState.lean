module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeDenotesMain

/-!
# The unshaded bigon on records: the shapes of the merge from the state (Theorem 14.10)

When the record describes the state before the merge, stripped and with every ghost removed at once, the two faces of
the merge have the shape the merge reads, with the exact readings of the disk (`merge_shapes_of_state`): the corners of
the disk read the first side of the root strip and the first sides of the stack at `d`, and nothing at `φ d`
(`merge_canon_entries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

section Shapes

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)

include inv dat in
/-- **The cleaned corners of the disk**: at `d` the first side of the root strip and the first sides of the stack, at
`φ d` nothing. -/
theorem merge_canon_entries :
    itemLegs ((st.strip.canonU Kt).deco.entry pl.d (facePerm st.S pl.d)) = pl.a ++ stackFirst pl.ps ∧
      itemLegs ((st.strip.canonU Kt).deco.entry (facePerm st.S pl.d) pl.d) = [] := by
  have hf : ∀ x, st.fringes x = [] → st.strip.canonBase.deco.fringeLegs x = [] := fun x hx => by
    rw [canonBase_deco_eq]
    show (if x ∈ st.blacks.flatten then fringeClean (st.fringes x) else st.fringes x).flatMap _ = []
    rw [hx]; split <;> rfl
  have hf₁ := hf _ dat.fringe₁
  have hf₂ := hf _ dat.fringe₂
  have hkeep : ((pl.a ++ stackFirst pl.ps).map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item)).filter notMark =
      (pl.a ++ stackFirst pl.ps).map Sum.inl := List.filter_eq_self.mpr fun x hx => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; rfl
  have hkeep' : ((pl.a ++ stackFirst pl.ps).map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item)).filter
      (ghostKeep st.strip.ghostLegsAll) = (pl.a ++ stackFirst pl.ps).map Sum.inl :=
    List.filter_eq_self.mpr fun x hx => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
      have : n ∉ st.strip.ghostLegsAll := acd_not_ghost inv dat (by
        simp only [MergePlan.acd, List.mem_append] at hn ⊢; tauto)
      simp [ghostKeep, this]
  have hs : ∀ x, st.strip.canonBase.deco.seg x =
      ((st.seg x).filter notMark).filter (ghostKeep st.strip.ghostLegsAll) := fun x => rfl
  constructor
  · change itemLegs ((st.strip.canonBase.deco.fringeLegs (st.S.right pl.d)).map Sum.inl ++
      st.strip.canonBase.deco.seg (st.S.right (facePerm st.S pl.d))) = _
    rw [hf₁, hs, dat.right_phi inv, (dat.split_x inv).1, hkeep, hkeep', List.map_nil, List.nil_append,
      itemLegs_map_inl]
  · change itemLegs ((st.strip.canonBase.deco.fringeLegs (st.S.right (facePerm st.S pl.d))).map Sum.inl ++
      st.strip.canonBase.deco.seg (st.S.right pl.d)) = _
    rw [hf₂, hs, (dat.split_y inv).1]
    rfl

include inv dat in
/-- **The shapes of the merge from the state**: the shape of the two faces of the merge, with the exact readings of the
disk. -/
theorem merge_shapes_of_state (hsup : Supply st.ltr) {ds₀ : List D} (hp : st.pieces = [.face ds₀])
    {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e (st.strip.canonU Kt)) (hS : StageInv K letters r) (vis : Bool)
    (hshape : MergeShape r nm (e pl.d).val (r.mgRoot (e pl.d).val vis) pl.W pl.a pl.b) :
    MergeContentShape r (e pl.d).val vis ∧
      (∀ κ p, r.mgS (e pl.d).val vis = [⟨κ, some true, p⟩] →
        Record.faceReading (r.mgFD (e pl.d).val) = rootItems (r.mgRoot (e pl.d).val vis) ++ [⟨κ, some false, p⟩] ∧
          r.mgDiskPre (e pl.d).val vis = rootItems (r.mgRoot (e pl.d).val vis)) ∧
      (r.mgS (e pl.d).val vis = [] →
        Record.faceReading (r.mgFD (e pl.d).val) = rootItems (r.mgRoot (e pl.d).val vis)) := by
  have hu₀ : UInv Kt letters decs PM st.strip := OState.uinv_strip inv hsup hp
  have huc : UInv Kt letters decs PM (st.strip.canonU Kt) := uinv_canonU hu₀ hp
  have hdisk : [pl.d, facePerm st.S pl.d] ∈ st.whites.map (·.ds) ++ facePieces st.pieces := by
    refine List.mem_append_left _ ?_
    rw [dat.whites]; exact List.mem_cons_self
  have hdw : st.C.faceColour pl.d = false := (inv.white_face hdisk).2 _ List.mem_cons_self
  have hnd := dat.darts_nodup inv
  have hkd : st.mgKz pl ≠ pl.d := by
    intro h
    have h' := (List.nodup_append.mp hnd).1
    simp only [List.nodup_cons, List.mem_cons, not_or] at h'
    exact h'.1.2.1 h.symm
  have hkφ : st.mgKz pl ≠ facePerm st.S pl.d := fun h =>
    dat.xy_apart inv (z := st.mgKz pl) (by simp) (by rw [h]; exact List.mem_cons_self)
  have hφd : facePerm st.S pl.d ≠ pl.d := fun h =>
    dat.xy_apart inv (z := pl.d) List.mem_cons_self (by rw [h]; exact List.mem_cons_self)
  have hX : ∃ w ∈ r.vertexTrees, w.1 = (e pl.d).val := by
    have hm : cleanV (st.mgX pl) ∈ (st.strip.canonU Kt).verts := by
      rw [canonU_strip_verts, dat.verts]; exact List.mem_cons_self
    obtain ⟨w, hw, hw1⟩ := List.mem_map.mp (mg_root_mem hD hm)
    exact ⟨w, hw, hw1⟩
  have hch := merge_chain_state inv dat hD hshape.root
  obtain ⟨hent₁, hent₂⟩ := merge_canon_entries (Kt := Kt) inv dat
  exact merge_shape_core hD huc hS pl.d vis (dat.black_kz inv) hdw (dat.phi_phi inv) hφd hkd hkφ hshape
    hshape.root hX hent₁ hent₂ (fun w hw hw1 body Ar rest hw2 hbody hAr => by
      rcases hch w hw hw1 body Ar rest hw2 hbody hAr with ⟨κ, p, inv', hA, h, -⟩ | ⟨hA, h, -⟩
      · exact Or.inl ⟨κ, p, inv', hA, h⟩
      · exact Or.inr ⟨hA, h⟩)

end Shapes

end SymPlGH.Paper.Section14Record
