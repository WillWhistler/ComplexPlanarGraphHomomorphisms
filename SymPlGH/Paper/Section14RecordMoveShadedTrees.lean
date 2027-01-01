module

public import SymPlGH.Paper.Section14RecordMoveShadedTreesYg
public import SymPlGH.Paper.Section14RecordMoveShadedTreesGhosts
public import SymPlGH.Paper.Section14RecordMoveShadedExtends
public import SymPlGH.Paper.Section14RecordMoveWBBareMerged
public import SymPlGH.Paper.Section14RecordNormReroot

/-!
# The trees of the shaded bigon on records match the trees of the state (Lemma 14.9, proof of Lemma 14.23)

After the shaded bigon the new trees of the left vertex `x` and the right vertex `y` of the record are the normal
forms of the re-rooted old trees with the grafts in place of the corner leaves of `P_x` and `Q_y`. The state after the
move has as trees of `x` and `y` the library's re-rooted lifted trees with the grafts `xgTree`, `ygTree` in place of
the same corner leaves, the marks made trivial. Cleaned, with the strips on legs that end nowhere removed, these are
the trees that the new trees of the record have the structure of (`sb_x_merged`, `sb_y_merged`), so every tree of the
state that cleans like them matches the new trees of the record under the naming `sbNaming` of the record after the
move (`sb_x_matches`, `sb_y_matches`), live or not.

The re-rooted old tree of the state, cleaned, is `sbAx`: the old tree cleaned, re-rooted at the corner of `r'` when
the root moves (`sb_pre_merged`, `liftRoot_stripMarks_clean`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Tools -/

/-- **A record tree with the structure of the cleaned state tree matches it.** -/
theorem matches_of_merged_clean (Kt : OpenKit) (s : Bool) {T t : CTree} (h : CTree.Merged t T.clean) :
    CTree.Matches Kt s T t := by
  refine ⟨CTree.Agrees.trans ?_ (h.agrees Kt s), h⟩
  exact ⟨(CTree.items_clean T).symm, (CTree.word_clean (Kt.strand s) T).symm,
    fun p hp κ ℓ => (CTree.val_clean (Kt.strand s) T p hp κ ℓ).symm⟩

mutual
/-- Two trees put in place of two leaves, in either order. -/
theorem CTree.substAt_comm (k m : ℕ) (S R : CTree) (hkm : k ≠ m) (hS : m ∉ S.leaves) (hR : k ∉ R.leaves) :
    ∀ t : CTree, (t.substAt k S).substAt m R = (t.substAt m R).substAt k S
  | .copy cs => by simp only [CTree.substAt, CForest.substAt_comm k m S R hkm hS hR cs]
  | .strip W a b c => by simp only [CTree.substAt, CTree.substAt_comm k m S R hkm hS hR c]
  | .decoder _ _ => rfl
  | .leaf j => by
    by_cases h₁ : j = k
    · subst h₁
      simp only [CTree.substAt, if_pos rfl, if_neg hkm]
      exact CTree.substAt_of_not_mem m R S hS
    · by_cases h₂ : j = m
      · subst h₂
        simp only [CTree.substAt, if_neg h₁, if_pos rfl]
        exact (CTree.substAt_of_not_mem k S R hR).symm
      · simp [CTree.substAt, h₁, h₂]

theorem CForest.substAt_comm (k m : ℕ) (S R : CTree) (hkm : k ≠ m) (hS : m ∉ S.leaves) (hR : k ∉ R.leaves) :
    ∀ cs : CForest, (cs.substAt k S).substAt m R = (cs.substAt m R).substAt k S
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.substAt, CTree.substAt_comm k m S R hkm hS hR t, CForest.substAt_comm k m S R hkm hS hR rest]
end

/-- **Making the marks trivial commutes with a graft without marks** at a leaf that is not a mark. -/
theorem CTree.stripMarks_substAt (t S : CTree) (k : ℕ) (h₁ : k ≠ markOne) (h₂ : k ≠ markTwo)
    (hS₁ : markOne ∉ S.leaves) (hS₂ : markTwo ∉ S.leaves) :
    (t.substAt k S).stripMarks = t.stripMarks.substAt k S := by
  unfold CTree.stripMarks
  have hc : ∀ j, j ∉ (CTree.copy .nil).leaves := fun j => by simp [CTree.leaves, CForest.leaves]
  rw [CTree.substAt_comm k markOne S _ h₁ hS₁ (hc k), CTree.substAt_comm k markTwo S _ h₂ hS₂ (hc k)]

/-- **The lifted re-rooted tree, its marks made trivial, cleans like the old tree cleaned and re-rooted.** -/
theorem liftRoot_stripMarks_clean (Xl X₀ : CTree) (k k₀ : ℕ) (hX : Xl.stripMarks.clean = X₀.clean)
    (hk : k ∈ Xl.leaves) (h₁ : markOne ≠ k) (h₂ : markTwo ≠ k) (h₁' : k₀ ≠ markOne) (h₂' : k₀ ≠ markTwo) :
    (Xl.rerootIn k (.leaf k₀)).stripMarks.clean = (X₀.clean.rerootIn k (.leaf k₀)).clean := by
  have hk' : k ∈ Xl.stripMarks.leaves := by
    unfold CTree.stripMarks
    rw [CTree.mem_leaves_substAt _ _ _ h₂, CTree.mem_leaves_substAt _ _ _ h₁]
    exact Or.inl (Or.inl hk)
  have hL : (CTree.leaf k₀).stripMarks = .leaf k₀ := by
    simp [CTree.stripMarks, CTree.substAt, h₁', h₂']
  rw [CTree.stripMarks_rerootIn k h₁ h₂ Xl _ hk, hL, CTree.clean_rerootIn k _ _ hk', hX]
  have hk₀ : k ∈ X₀.clean.leaves := by
    rw [← hX, CTree.leaves_clean]; exact hk'
  rw [CTree.clean_rerootIn k _ _ hk₀, CTree.clean_clean]
  rfl

/-! ## The re-rooted old trees -/

/-- **The old tree of the state, cleaned and re-rooted** as the record re-roots the tree `v` at `r'`. -/
def sbAx (c : DartCode) (X₀ : CTree) (v : ℕ × RTree) (r' : ℕ) : CTree :=
  if v.1 = r' then X₀.clean else X₀.clean.rerootIn (c.sbCname r') (.leaf (c.sbCname v.1))

theorem stripsFull_sbAx (c : DartCode) (X₀ : CTree) (v : ℕ × RTree) (r' : ℕ) : CTree.StripsFull (sbAx c X₀ v r') := by
  unfold sbAx
  split
  · exact CTree.stripsFull_clean_norm _
  · exact CTree.stripsFull_rerootIn _ _ _ (CTree.stripsFull_clean_norm _) trivial

variable {K : RecordKit} {Kt : OpenKit} {r : Record} {d : ℕ} {nm : Naming} {zpx zpy zLx zLy : List ℕ}

/-- **The re-rooted old tree of the record has the structure of the re-rooted cleaned old tree of the state**, under
the naming before the normal form, when the old trees match and the old tree has no leg of a hanging tree of the
bigon. -/
theorem sb_pre_merged (hB : Backward r.program) (more : WordProgram) (v : ℕ × RTree) (r' : ℕ)
    (hv : v.2.Fine r.program r.sbKeyBound) (X₀ : CTree) (hX : CTree.Merged (v.2.toCTree r.program nm) X₀.clean)
    (hdis : ∀ x ∈ (v.2.toCTree r.program nm).legs, x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hroot : v.1 ≠ r' → r.graph.sbCname r' ∈ v.2.cornerNames) :
    CTree.Merged ((sbRerootAt r.graph r.sbKeyBound v r').1.2.toCTree (r.program ++ more)
      (sbNaming₀ r d nm zpx zpy zLx zLy)) (sbAx r.graph X₀ v r') := by
  have hF := rerootAt_fine r.graph v r' hv
  rw [RTree.toCTree_append r.program more hB (rerootNaming (renameNaming (sbσ r d nm zpy zLx) nm) r.sbKeyBound) _
    _ hF.1 fun κ hκ s i => by rw [sbNaming₀_lt r d nm zpx zpy zLx zLy (by have := hF.2.1 κ hκ; omega)]]
  have hfix : (v.2.toCTree r.program (renameNaming (sbσ r d nm zpy zLx) nm)) = v.2.toCTree r.program nm := by
    rw [RTree.toCTree_rename]
    refine CTree.mapLegs_of_fix _ _ fun x hx => ?_
    have h₀ := hdis x hx
    have h₁ : x ∉ stretchLegs r.program nm (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1) := by
      intro hm
      unfold stretchLegs at hm h₀
      obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hm
      exact h₀ (List.mem_flatMap.mpr ⟨g, (List.mem_filter.mp hg).1, hxg⟩)
    have h₂ : x ∉ stretchLegs r.program nm (r.sbParts d).I := by
      intro hm
      rw [stretchLegs_append] at h₀
      exact h₀ (List.mem_append_right _ hm)
    simp only [sbσ, sbRename, h₁, ite_false]
    exact renameTo_not_mem_sb h₂
  unfold sbRerootAt sbAx
  by_cases h : v.1 = r'
  · simp only [h, ite_true]
    rw [RTree.toCTree_congr r.program (renameNaming (sbσ r d nm zpy zLx) nm) _ v.2 fun κ hκ =>
      rerootNaming_lt _ (hv.2.1 κ hκ), hfix]
    exact hX
  · simp only [h, ite_false]
    refine RTree.merged_rerootIn r.program _ r.sbKeyBound _ v.2 _ X₀.clean _ hv.2.1 (hroot h) ?_ (.leaf _)
    rw [hfix]; exact hX

/-! ## The new tree at `x` -/

/-- The library's graft at `P_x` from the hanging trees `FJ`, `FI` and the new legs. -/
abbrev sbXg (Kt : OpenKit) (FJ FI : List (Bool × CTree)) (zpx zLx : List ℕ) : CTree :=
  xgTree (fringeWord (FI.map (toFringe Kt))) (intervalLegs FI) zpx (FJ ++ FI) (renameTo (lLegs (FJ ++ FI)) zLx)

/-- The library's graft at `Q_y`. -/
abbrev sbYg (Kt : OpenKit) (FJ FI : List (Bool × CTree)) (zpy zLy : List ℕ) : CTree :=
  ygTree Kt (FJ ++ FI) (intervalLegs FJ ++ zpy) zLy

/-- **The new tree of `x` of the record has the structure of the state tree cleaned without dead strips**, before
the normal form at `y`. -/
theorem sb_x_merged₀ (hI : RunInv K r) {FJ FI : List (Bool × CTree)} (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI)
    (X₀ : CTree)
    (hX : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm) X₀.clean)
    (hdis : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hroot : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 ≠ r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) ∈
        (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames) :
    ∃ Sx, Sx.clean = (sbXg Kt FJ FI zpx zLx).clean ∧
      CTree.Merged ((r.sbParts d).nx.1.toCTree (r.sbParts d).nx.2.1.1
        (normNaming (r.sbParts d).nx.2.2 (sbNaming₀ r d nm zpx zpy zLx zLy)))
        (CTree.clearDead ((sbAx r.graph X₀ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
          (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).substAt (r.graph.sbCname (r.graph.sbP d)) Sx)).clean := by
  obtain ⟨Sx, hSm, hSc, hSs⟩ := H.xg_merged
  obtain ⟨more, e₀⟩ := sbProgram_grow₀ r d H.backward H.hang
  have hA := sb_pre_merged (d := d) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy) H.backward more
    (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))
    (Record.fine_vertex hI _) X₀ hX hdis hroot
  rw [← e₀] at hA
  refine ⟨Sx, hSc, ?_⟩
  have hU : CTree.Merged ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
      (r.sbParts d).vx.1.2).toCTree (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy))
      ((sbAx r.graph X₀ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).substAt (r.graph.sbCname (r.graph.sbP d)) Sx) := by
    rw [RTree.toCTree_sbSubstCorner]
    exact CTree.Merged.substAtS _ hSm hA
  have hpre := Record.sb_pre_x hI d
  exact RTree.norm_merged Kt _ ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
    (Record.sb_sLL_spec hI d).2.1 hpre.1 hpre.2.1 hpre.2.2 _ _ hU
    (CTree.stripsFull_substAt _ hSs _ (stripsFull_sbAx _ _ _ _))

/-- **The new tree of `x` of the record matches every state tree that cleans like the library's new tree of `x`
without dead strips**, under the program and the naming after the shaded bigon. -/
theorem sb_x_matches (hI : RunInv K r) {FJ FI : List (Bool × CTree)} (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI)
    (X₀ : CTree)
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
    CTree.Matches Kt s T ((r.sbParts d).nx.1.toCTree (r.sbParts d).ny.2.1.1 (sbNaming r d nm zpx zpy zLx zLy)) := by
  obtain ⟨Sx, hSc, hm⟩ := sb_x_merged₀ hI H X₀ hX hdis hroot
  refine matches_of_merged_clean Kt s ?_
  have hpre := Record.sb_pre_x hI d
  obtain ⟨-, hb', hk', -, -⟩ := RTree.norm_spec Kt false
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
    (Record.sb_sLL_spec hI d).2.1 hpre.1 hpre.2.1 hpre.2.2
  have hok := Record.sb_norm_y hI d Kt false
  have e : (r.sbParts d).nx.1.toCTree (r.sbParts d).ny.2.1.1 (sbNaming r d nm zpx zpy zLx zLy) =
      (r.sbParts d).nx.1.toCTree (r.sbParts d).nx.2.1.1
        (normNaming (r.sbParts d).nx.2.2 (sbNaming₀ r d nm zpx zpy zLx zLy)) := by
    unfold sbNaming SBParts.steps
    rw [normNaming_append]
    exact hok.toCTree (Record.sb_norm_x hI d Kt false).backward hb' hk' _
  rw [e, hT, CTree.clean_clearDead_congr (U := (sbAx r.graph X₀ (r.vertexTrees.getD (r.sbParts d).ix
    (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).substAt
      (r.graph.sbCname (r.graph.sbP d)) Sx) ?_]
  · exact hm
  · rw [CTree.stripMarks_substAt _ _ _ hm₁ hm₂ hg₁ hg₂]
    exact CTree.clean_substAt_congr₂ _ hTx hSc.symm

/-! ## The new tree at `y` -/

theorem sb_pre_y_fine₀ (hI : RunInv K r) :
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).Fine
      (r.sbParts d).sLL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
  obtain ⟨hextP, hBLL, -, hextL⟩ := Record.sb_sLL_spec hI d
  obtain ⟨⟨m₁, e₁⟩, -, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨⟨m₂, e₂⟩, hBL, hLn⟩ := Record.sb_sL_spec hI d
  have hv : (r.sbParts d).vy.1.2.Fine r.program (r.sbKeyBound + r.sbKeyBound) :=
    rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)
  have hy : (r.sbParts d).yg.Fine (r.sbParts d).sL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
    refine ygR_fine (by omega) _ _ _ ?_ hLn fun f hf => ?_
    · intro κ hκ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hκ
      have : i < (r.sbParts d).sL.1.length := List.mem_range.mp hi
      omega
    · exact (Record.sb_JI_fine hI d f hf).mono' hI.backward ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩
        (by omega)
  exact RTree.fine_substCorner _ _ (hy.mono' hBL hextL (le_refl _)) _ (hv.mono' hI.backward hextP (by omega))

/-- **The new tree of `y` of the record has the structure of the state tree cleaned without dead strips.** -/
theorem sb_y_merged₀ (hI : RunInv K r) {FJ FI : List (Bool × CTree)} (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI)
    (Y₀ : CTree)
    (hY : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm) Y₀.clean)
    (hdis : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hroot : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠ r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames) :
    ∃ Sy, Sy.clean = (sbYg Kt FJ FI zpy zLy).clean ∧
      CTree.Merged ((r.sbParts d).ny.1.toCTree (r.sbParts d).ny.2.1.1 (sbNaming r d nm zpx zpy zLx zLy))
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
  have hokx := Record.sb_norm_x hI d Kt false
  have hU : CTree.Merged ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2).toCTree (r.sbParts d).nx.2.1.1
        (normNaming (r.sbParts d).nx.2.2 (sbNaming₀ r d nm zpx zpy zLx zLy)))
      ((sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).substAt (r.graph.sbCname (r.graph.sbQ d)) Sy) := by
    rw [hokx.toCTree (Record.sb_sLL_spec hI d).2.1 hf₀.1 hf₀.2.1]
    exact hU₀
  have hpre := Record.sb_pre_y hI d
  have q := RTree.norm_merged Kt
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2)
    (r.sbParts d).nx.2.1 hokx.backward hpre.1 hpre.2.1 hpre.2.2 _ _ hU
    (CTree.stripsFull_substAt _ hSs _ (stripsFull_sbAx _ _ _ _))
  unfold sbNaming SBParts.steps
  rw [normNaming_append]
  exact q

/-- **The new tree of `y` of the record matches every state tree that cleans like the library's new tree of `y`
without dead strips**, under the program and the naming after the shaded bigon. -/
theorem sb_y_matches (hI : RunInv K r) {FJ FI : List (Bool × CTree)} (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI)
    (Y₀ : CTree)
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
    CTree.Matches Kt s T ((r.sbParts d).ny.1.toCTree (r.sbParts d).ny.2.1.1 (sbNaming r d nm zpx zpy zLx zLy)) := by
  obtain ⟨Sy, hSc, hm⟩ := sb_y_merged₀ hI H Y₀ hY hdis hroot
  refine matches_of_merged_clean Kt s ?_
  rw [hT, CTree.clean_clearDead_congr (U := (sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy
    (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).substAt
      (r.graph.sbCname (r.graph.sbQ d)) Sy) ?_]
  · exact hm
  · rw [CTree.stripMarks_substAt _ _ _ hm₁ hm₂ hg₁ hg₂]
    exact CTree.clean_substAt_congr₂ _ hTy hSc.symm

end SymPlGH.Paper.Section14Record
