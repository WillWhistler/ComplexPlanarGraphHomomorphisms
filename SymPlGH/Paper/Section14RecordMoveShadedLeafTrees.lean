module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafExtends
public import SymPlGH.Paper.Section14RecordMoveShadedTrees
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesKeep

/-!
# The tree of the hub after the shaded doubled leaf matches the state (proof of Lemma 14.23)

The naming after the move (`slNaming`) is the naming of the trees before their normal forms, read through the steps
of the normal forms of the shaded doubled leaf. Away from the final digon the hub keeps a vertex: its new tree is the
tree of an end of the bigon whose corner leaf in the bigon receives the graft, exactly as in the shaded bigon, but in
normal form after (or before) the closed tree of the leaf. It matches every state tree that cleans like the library's
new tree of that end without dead strips (`sl_x_matches`, `sl_y_matches`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The naming after the shaded doubled leaf**: that of the trees before the normal forms, read through their
steps. -/
def slNaming (r : Record) (d : ℕ) (nm : Naming) (zpx zpy zLx zLy : List ℕ) : Naming :=
  normNaming (r.slParts d).steps (sbNaming₀ r d nm zpx zpy zLx zLy)

theorem Record.slTx_of_open (r : Record) (d : ℕ) (hc : r.graph.slClosedX d = false) :
    r.slTx d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2 := by
  simp [Record.slTx, hc]

theorem Record.slTy_of_open (r : Record) (d : ℕ) (hc : r.graph.slClosedY d = false) :
    r.slTy d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2 := by
  simp [Record.slTy, hc]

theorem Record.slParts_nx_of_open (r : Record) (d : ℕ) (hc : r.graph.slClosedX d = false) :
    (r.slParts d).nx = (r.sbParts d).nx := by
  rw [Record.slParts_nx, Record.slTx_of_open r d hc]
  rfl

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {d : ℕ} {nm : Naming} {zpx zpy zLx zLy : List ℕ}

/-- **The new tree of the hub at `x` matches the state**, away from the final digon. -/
theorem sl_x_matches (hI : RunInv K r) (hc : r.graph.slClosedX d = false) {FJ FI : List (Bool × CTree)}
    (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) (X₀ : CTree)
    (hX : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm) X₀.clean)
    (hdis : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hroot : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 ≠ r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) ∈
        (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames)
    (Tx : CTree)
    (hTx : Tx.stripMarks.clean = (sbAx r.graph X₀ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).clean)
    (hm₁ : r.graph.sbCname (r.graph.sbP d) ≠ markOne) (hm₂ : r.graph.sbCname (r.graph.sbP d) ≠ markTwo)
    (hg₁ : markOne ∉ (sbXg Kt FJ FI zpx zLx).leaves) (hg₂ : markTwo ∉ (sbXg Kt FJ FI zpx zLx).leaves)
    (T : CTree) (hT : T.clean =
      (CTree.clearDead ((Tx.substAt (r.graph.sbCname (r.graph.sbP d)) (sbXg Kt FJ FI zpx zLx)).stripMarks)).clean)
    (s : Bool) :
    CTree.Matches Kt s T ((r.slParts d).nx.1.toCTree (r.slParts d).ny.2.1.1 (slNaming r d nm zpx zpy zLx zLy)) := by
  obtain ⟨Sx, hSc, hm⟩ := sb_x_merged₀ hI H X₀ hX hdis hroot
  refine matches_of_merged_clean Kt s ?_
  have hpre := Record.sl_pre_x hI d
  rw [Record.slTx_of_open r d hc] at hpre
  obtain ⟨-, hb', hk', -, -⟩ := RTree.norm_spec Kt false
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
    (Record.sb_sLL_spec hI d).2.1 hpre.1 hpre.2.1 hpre.2.2
  have hok := Record.sl_norm_y hI d Kt false
  have hnx := Record.slParts_nx_of_open r d hc
  have e : (r.slParts d).nx.1.toCTree (r.slParts d).ny.2.1.1 (slNaming r d nm zpx zpy zLx zLy) =
      (r.sbParts d).nx.1.toCTree (r.sbParts d).nx.2.1.1
        (normNaming (r.sbParts d).nx.2.2 (sbNaming₀ r d nm zpx zpy zLx zLy)) := by
    unfold slNaming SBParts.steps
    rw [normNaming_append]
    have hok' := hok
    rw [hnx] at hok' ⊢
    exact hok'.toCTree (Record.sb_norm_x hI d Kt false).backward hb' hk' _
  rw [e, hT, CTree.clean_clearDead_congr (U := (sbAx r.graph X₀ (r.vertexTrees.getD (r.sbParts d).ix
    (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).substAt
      (r.graph.sbCname (r.graph.sbP d)) Sx) ?_]
  · exact hm
  · rw [CTree.stripMarks_substAt _ _ _ hm₁ hm₂ hg₁ hg₂]
    exact CTree.clean_substAt_congr₂ _ hTx hSc.symm

/-- **The new tree of the hub at `y` has the structure of the state tree cleaned without dead strips**, away from
the final digon. -/
theorem sl_y_merged₀ (hI : RunInv K r) (hc : r.graph.slClosedY d = false) {FJ FI : List (Bool × CTree)}
    (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) (Y₀ : CTree)
    (hY : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm) Y₀.clean)
    (hdis : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hroot : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠ r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames) :
    ∃ Sy, Sy.clean = (sbYg Kt FJ FI zpy zLy).clean ∧
      CTree.Merged ((r.slParts d).ny.1.toCTree (r.slParts d).ny.2.1.1 (slNaming r d nm zpx zpy zLx zLy))
        (CTree.clearDead ((sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
          (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).substAt (r.graph.sbCname (r.graph.sbQ d)) Sy)).clean := by
  obtain ⟨Sy, hSm, hSc, hSs⟩ := H.yg_merged
  obtain ⟨more, e₀⟩ := sbProgram_grow₀ r d H.backward H.hang
  have hA := sb_pre_merged (d := d) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy) H.backward more
    (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))
    (Record.fine_vertex hI _) Y₀ hY hdis hroot
  rw [← e₀] at hA
  refine ⟨Sy, hSc, ?_⟩
  have hU₀ : CTree.Merged ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2).toCTree (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy))
      ((sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).substAt (r.graph.sbCname (r.graph.sbQ d)) Sy) := by
    rw [RTree.toCTree_sbSubstCorner]
    exact CTree.Merged.substAtS _ hSm hA
  have hf₀ := sb_pre_y_fine₀ (d := d) hI
  have hokx := Record.sl_norm_x hI d Kt false
  have hU : CTree.Merged ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2).toCTree (r.slParts d).nx.2.1.1
        (normNaming (r.slParts d).nx.2.2 (sbNaming₀ r d nm zpx zpy zLx zLy)))
      ((sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).substAt (r.graph.sbCname (r.graph.sbQ d)) Sy) := by
    rw [hokx.toCTree (Record.sb_sLL_spec hI d).2.1 hf₀.1 hf₀.2.1]
    exact hU₀
  have hpre := Record.sl_pre_y hI d
  rw [Record.slTy_of_open r d hc] at hpre
  have q := RTree.norm_merged Kt
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2)
    (r.slParts d).nx.2.1 hokx.backward hpre.1 hpre.2.1 hpre.2.2 _ _ hU
    (CTree.stripsFull_substAt _ hSs _ (stripsFull_sbAx _ _ _ _))
  have hny : (r.slParts d).ny = (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2).norm (r.slParts d).nx.2.1 := by
    rw [Record.slParts_ny, Record.slTy_of_open r d hc]
  unfold slNaming SBParts.steps
  rw [normNaming_append, hny]
  exact q

/-- **The new tree of the hub at `y` matches the state**, away from the final digon. -/
theorem sl_y_matches (hI : RunInv K r) (hc : r.graph.slClosedY d = false) {FJ FI : List (Bool × CTree)}
    (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) (Y₀ : CTree)
    (hY : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm) Y₀.clean)
    (hdis : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hroot : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠ r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames)
    (Ty : CTree)
    (hTy : Ty.stripMarks.clean = (sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).clean)
    (hm₁ : r.graph.sbCname (r.graph.sbQ d) ≠ markOne) (hm₂ : r.graph.sbCname (r.graph.sbQ d) ≠ markTwo)
    (hg₁ : markOne ∉ (sbYg Kt FJ FI zpy zLy).leaves) (hg₂ : markTwo ∉ (sbYg Kt FJ FI zpy zLy).leaves)
    (T : CTree) (hT : T.clean =
      (CTree.clearDead ((Ty.substAt (r.graph.sbCname (r.graph.sbQ d)) (sbYg Kt FJ FI zpy zLy)).stripMarks)).clean)
    (s : Bool) :
    CTree.Matches Kt s T ((r.slParts d).ny.1.toCTree (r.slParts d).ny.2.1.1 (slNaming r d nm zpx zpy zLx zLy)) := by
  obtain ⟨Sy, hSc, hm⟩ := sl_y_merged₀ hI hc H Y₀ hY hdis hroot
  refine matches_of_merged_clean Kt s ?_
  rw [hT, CTree.clean_clearDead_congr (U := (sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy
    (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).substAt
      (r.graph.sbCname (r.graph.sbQ d)) Sy) ?_]
  · exact hm
  · rw [CTree.stripMarks_substAt _ _ _ hm₁ hm₂ hg₁ hg₂]
    exact CTree.clean_substAt_congr₂ _ hTy hSc.symm

section Keep

variable (hI : RunInv K r) (d) (nm) (zpx zpy zLx zLy)
include hI

/-- The naming after the shaded doubled leaf below the fresh key is the naming before the normal forms. -/
theorem sl_naming_low_keep {κ : ℕ} (hκ : κ < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) :
    slNaming r d nm zpx zpy zLx zLy κ = sbNaming₀ r d nm zpx zpy zLx zLy κ := by
  have hx := Record.sl_norm_x hI d shadedKit₀ false
  have hy := Record.sl_norm_y hI d shadedKit₀ false
  unfold slNaming
  rw [SBParts.steps, normNaming_append, hy.naming _ κ (.inl (by have := hx.keys; omega)),
    hx.naming _ κ (.inl hκ)]

/-- **A tree that the move does not touch stands for the same tree of the diagram after the move**, on any extension
of the program: the naming changes only at fresh keys and at the legs of the hanging trees of the bigon. -/
theorem sl_toCTree_keep (more : WordProgram) {t : RTree} (ht : t ∈ r.trees)
    (hfix : ∀ n ∈ (t.toCTree r.program nm).legs, n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) :
    t.toCTree (r.program ++ more) (slNaming r d nm zpx zpy zLx zLy) = t.toCTree r.program nm := by
  have hk := Record.keys_lt_sbKeyBound r t ht
  rw [RTree.toCTree_append r.program more hI.backward (renameNaming (sbσ r d nm zpy zLx) nm)
    (slNaming r d nm zpx zpy zLx zLy) t (hI.treesBelow t ht) fun κ hκ s i => by
      rw [sl_naming_low_keep (hI := hI) (d := d) (nm := nm) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy)
        (by have := hk κ hκ; omega),
        sbNaming₀_lt_b r d nm zpx zpy zLx zLy (hk κ hκ)]]
  rw [RTree.toCTree_rename]
  exact CTree.mapLegs_of_fix _ _ fun n hn => sbσ_fix d nm zpy zLx (hfix n hn)

end Keep

end SymPlGH.Paper.Section14Record
