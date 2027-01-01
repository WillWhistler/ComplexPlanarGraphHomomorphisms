module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesRemoved
public import SymPlGH.Paper.Section14RecordNormRecLive

/-!
# The dead strips of a state tree with the structure of a record tree (proof of Lemma 14.23)

A tree of the diagram with the structure of a state tree has, up to order, the names and atoms of the dead strips of
the state tree on the sides of its own dead strips (`CTree.Merged.deadPairs_perm`). The dead strips with a name on a
side are those of the cleaned tree (`CTree.deadPairs_clean`). So the removed crossings of the shaded bigon have, up to
order, the names and atoms of the dead strips of the stripped trees of `x` and `y` after the black bigon
(`SBCase.dead_pairs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

theorem deadPairs_stackOn : ∀ (P : StripStack) (C : CTree),
    ((stackOn P C).deadPairs).Perm (C.deadPairs ++ (if CTree.live C then [] else P.map fun x => x.2))
  | [], C => by simp [stackOn]
  | (W, a, b) :: P, C => by
    have ih := deadPairs_stackOn P C
    simp only [stackOn, CTree.deadPairs, live_stackOn]
    by_cases hC : CTree.live C = true
    · simpa [hC] using ih
    · simp only [hC, Bool.false_eq_true, ite_false, List.map_cons]
      simp only [hC, Bool.false_eq_true, ite_false] at ih
      refine (ih.append_right _).trans ?_
      rw [List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_comm (l₁ := P.map fun x => x.2) (l₂ := [(a, b)]))

theorem deadPairs_forestApp : ∀ a b : CForest,
    CForest.deadPairs (forestApp a b) = CForest.deadPairs a ++ CForest.deadPairs b
  | .nil, _ => rfl
  | .cons t rest, b => by
    simp only [forestApp, CForest.deadPairs, deadPairs_forestApp rest b, List.append_assoc]

theorem atomsOf_perm {ps qs : List (List ℕ × List ℕ)} (h : ps.Perm qs) : (atomsOf ps).Perm (atomsOf qs) :=
  h.flatMap_right _

theorem pairSides_perm {ps qs : List (List ℕ × List ℕ)} (h : ps.Perm qs) : (pairSides ps).Perm (pairSides qs) :=
  h.flatMap_right _

mutual
/-- **A tree of the diagram with the structure of a state tree has the dead strips of the state tree**, up to order,
names and atoms. -/
theorem CTree.Merged.deadPairs_perm : ∀ {x Y : CTree}, CTree.Merged x Y →
    (atomsOf x.deadPairs).Perm (atomsOf Y.deadPairs) ∧ (pairSides x.deadPairs).Perm (pairSides Y.deadPairs)
  | _, _, .leaf _ => ⟨by simp [CTree.deadPairs], by simp [CTree.deadPairs]⟩
  | _, _, .decoder _ _ => ⟨by simp [CTree.deadPairs], by simp [CTree.deadPairs]⟩
  | _, _, .strip P c C _ hs hm => by
    obtain ⟨ha, hsd⟩ := CTree.Merged.deadPairs_perm hm
    have hlen : ∀ x ∈ P, x.2.1.length = x.2.2.length := fun x hx => by rw [(hs x hx).1, (hs x hx).2]
    have hst := deadPairs_stackOn P C
    have hl : CTree.live c = CTree.live C := hm.live_eq
    simp only [CTree.deadPairs, hl]
    by_cases hC : CTree.live C = true
    · simp only [hC, ite_true, List.append_nil] at hst ⊢
      exact ⟨ha.trans (atomsOf_perm hst.symm), hsd.trans (pairSides_perm hst.symm)⟩
    · simp only [hC, Bool.false_eq_true, ite_false] at hst ⊢
      refine ⟨?_, ?_⟩
      · refine List.Perm.trans ?_ (atomsOf_perm hst.symm)
        rw [atomsOf_append, atomsOf_append]
        exact ha.append (by simpa [atomsOf] using pairAtoms_stack P hlen)
      · refine List.Perm.trans ?_ (pairSides_perm hst.symm)
        rw [pairSides_append, pairSides_append]
        exact hsd.append (by simpa [pairSides] using pairSides_stack P)
  | _, _, .copy _ _ hF => CForest.MergedF.deadPairs_perm hF

theorem CForest.MergedF.deadPairs_perm : ∀ {cs CS : CForest}, CForest.MergedF cs CS →
    (atomsOf (CForest.deadPairs cs)).Perm (atomsOf (CForest.deadPairs CS)) ∧
      (pairSides (CForest.deadPairs cs)).Perm (pairSides (CForest.deadPairs CS))
  | _, _, .nil => ⟨by simp [CForest.deadPairs], by simp [CForest.deadPairs]⟩
  | _, _, .cons _ _ _ _ hm hr => by
    obtain ⟨a₁, s₁⟩ := CTree.Merged.deadPairs_perm hm
    obtain ⟨a₂, s₂⟩ := CForest.MergedF.deadPairs_perm hr
    simp only [CForest.deadPairs, atomsOf_append, pairSides_append]
    exact ⟨a₁.append a₂, s₁.append s₂⟩
  | _, _, .splice _ inner rest _ hr => by
    obtain ⟨a, s⟩ := CForest.MergedF.deadPairs_perm hr
    rw [deadPairs_forestApp] at a s
    simpa [CForest.deadPairs, CTree.deadPairs] using And.intro a s
end

theorem deadPairs_collapse (cs : CForest) : cs.collapse.deadPairs = CForest.deadPairs cs := by
  match cs with
  | .cons t .nil => simp [CForest.collapse, CForest.deadPairs]
  | .nil => rfl
  | .cons _ (.cons _ _) => rfl

mutual
/-- **The dead strips with a name on a side are those of the cleaned tree.** -/
theorem CTree.deadPairs_clean : ∀ T : CTree, (T.clean.deadPairs).filter pairNe = T.deadPairs.filter pairNe
  | .copy cs => by
    rw [CTree.clean_copy, deadPairs_collapse]
    exact CForest.deadPairs_clean cs
  | .strip W a b c => by
    have ih := CTree.deadPairs_clean c
    simp only [CTree.clean]
    split
    · next he =>
      obtain ⟨-, rfl, rfl⟩ := he
      simp only [CTree.deadPairs, List.filter_append, ih]
      split <;> simp [pairNe]
    · simp only [CTree.deadPairs, List.filter_append, ih, CTree.live_clean_norm]
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.deadPairs_clean : ∀ cs : CForest,
    (CForest.deadPairs cs.clean).filter pairNe = (CForest.deadPairs cs).filter pairNe
  | .nil => rfl
  | .cons t rest => by
    have ih₁ := CTree.deadPairs_clean t
    have ih₂ := CForest.deadPairs_clean rest
    simp only [CForest.clean]
    split
    · next he =>
      rw [CTree.eq_of_isEmptyCopy he] at ih₁
      simp only [CForest.deadPairs, List.filter_append, ih₂, ← ih₁]
      simp [CTree.deadPairs, CForest.deadPairs]
    · simp only [CForest.deadPairs, List.filter_append, ih₁, ih₂]
end

/-- Two trees that clean alike have dead strips with the same names and atoms. -/
theorem deadPairs_of_clean {T U : CTree} (h : T.clean = U.clean) :
    atomsOf T.deadPairs = atomsOf U.deadPairs ∧ pairSides T.deadPairs = pairSides U.deadPairs := by
  have e : T.deadPairs.filter pairNe = U.deadPairs.filter pairNe := by
    rw [← CTree.deadPairs_clean T, h, CTree.deadPairs_clean]
  refine ⟨?_, ?_⟩
  · rw [← atomsOf_filter_ne T.deadPairs, e, atomsOf_filter_ne]
  · rw [← pairSides_filter_ne T.deadPairs, e, pairSides_filter_ne]

/-- **One grafted tree against the dead strips of the state tree**: the removed crossings of a grafted tree with the
structure of `A` with `S` in place of the leaf `c` have, up to order, the names and atoms of the dead strips of the
stripped tree `T` with `S'` in place of `c`, when `T` stripped cleans like `A` and `S` like `S'`. -/
theorem dead_pairs_graft {ws : WordProgram} {nm₀ : Naming} {t : RTree} {A S T S' : CTree} {c : ℕ}
    (hm : CTree.Merged (t.toCTree ws nm₀) (A.substAt c S)) (hA : T.stripMarks.clean = A.clean)
    (hS : S.clean = S'.clean) (hc₁ : c ≠ markOne) (hc₂ : c ≠ markTwo) (hS₁ : markOne ∉ S'.leaves)
    (hS₂ : markTwo ∉ S'.leaves) :
    (atomsOf (closePairs ws nm₀ t.deadCross)).Perm (atomsOf ((T.substAt c S').stripMarks.deadPairs)) ∧
      (closeNames ws nm₀ t.deadCross).Perm (pairSides ((T.substAt c S').stripMarks.deadPairs)) := by
  have hcl : ((T.substAt c S').stripMarks).clean = (A.substAt c S).clean := by
    rw [CTree.stripMarks_substAt _ _ _ hc₁ hc₂ hS₁ hS₂]
    exact CTree.clean_substAt_congr₂ _ hA hS.symm
  obtain ⟨e₁, e₂⟩ := deadPairs_of_clean hcl
  obtain ⟨ha, hs⟩ := hm.deadPairs_perm
  rw [RTree.deadPairs_toCTree, ← e₁] at ha
  rw [RTree.deadPairs_toCTree, ← e₂] at hs
  refine ⟨?_, ?_⟩
  · rw [closePairs_eq_reverse]
    exact ((List.reverse_perm _).flatMap_right _).trans ha
  · rw [closeNames_eq, closePairs_eq_reverse]
    exact ((List.reverse_perm _).flatMap_right _).trans hs

variable {K : RecordKit} {Kt : OpenKit} {r : Record} {d : ℕ} {nm : Naming}

/-- **The removed crossings of the shaded bigon are the dead strips of the state** (proof of Lemma 14.23): read on the
program and under the naming after the move, their pairs of sides have, up to order, the names and the atoms of the
dead strips of the stripped trees of `x` and `y` after the black bigon, the first two records of the stripped state. -/
theorem SBCase.dead_pairs {D : Type} [Fintype D] [DecidableEq D] (hI : RunInv K r) (k : SBCase D)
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
    ∃ v₁ v₂ rest, (k.next Kt).strip.verts = v₁ :: v₂ :: rest ∧
      rest = (k.pl.restV.filterMap (VRec.pullTo (k.move₁.cut k.S₀.C).flag)).map
        (fun v => ⟨v.root, v.ds, CTree.stripMarks v.tree⟩) ∧
      (atomsOf (closePairs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (NormStep.stubs (r.sbParts d).steps))).Perm (atomsOf (v₁.tree.deadPairs ++ v₂.tree.deadPairs)) ∧
      (closeNames (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (NormStep.stubs (r.sbParts d).steps)).Perm (pairSides (v₁.tree.deadPairs ++ v₂.tree.deadPairs)) := by
  have hv : (k.next Kt).verts = a :: b :: k.pl.restV.filterMap (VRec.pullTo (k.move₁.cut k.S₀.C).flag) := by
    show (k.S₀.bbX' k.pl Kt :: k.S₀.bbY' k.pl Kt :: k.pl.restV).filterMap _ = _
    rw [List.filterMap_cons_some hpx, List.filterMap_cons_some hpy]
  have hs : (k.next Kt).strip.verts = ⟨a.root, a.ds, a.tree.stripMarks⟩ :: ⟨b.root, b.ds, b.tree.stripMarks⟩ ::
      (k.pl.restV.filterMap (VRec.pullTo (k.move₁.cut k.S₀.C).flag)).map
        fun v => ⟨v.root, v.ds, CTree.stripMarks v.tree⟩ := by
    show (k.next Kt).verts.map _ = _
    rw [hv]; rfl
  have ha : a.tree = k.pl.Tx.substAt (k.S₀.cname (k.S₀.bbRe₂ k.pl)) (k.S₀.bbXg k.pl Kt) := VRec.pullTo_tree hpx
  have hb : b.tree = k.pl.Ty.substAt (k.S₀.cname (k.S₀.bbRe₁ k.pl)) (k.S₀.bbYg k.pl Kt) := VRec.pullTo_tree hpy
  obtain ⟨Sx, hSx, hmx⟩ := sb_x_pre_merged hI H X₀ hX hdisX hrootX
  obtain ⟨Sy, hSy, hmy⟩ := sb_y_pre_merged hI H Y₀ hY hdisY hrootY
  rw [← hcP] at hmx hmP
  rw [← hcQ] at hmy hmQ
  obtain ⟨hax, hsx⟩ := dead_pairs_graft hmx hTx hSx hmP.1 hmP.2 hgX.1 hgX.2
  obtain ⟨hay, hsy⟩ := dead_pairs_graft hmy hTy hSy hmQ.1 hmQ.2 hgY.1 hgY.2
  obtain ⟨ex₁, ex₂⟩ := sb_closePairs_pre (d := d) (nm := nm) (zpx := k.pl.zpx) (zpy := k.pl.zpy) (zLx := k.pl.zLx)
    (zLy := k.pl.zLy) hI (Record.sb_pre_x hI d)
  obtain ⟨ey₁, ey₂⟩ := sb_closePairs_pre (d := d) (nm := nm) (zpx := k.pl.zpx) (zpy := k.pl.zpy) (zLx := k.pl.zLx)
    (zLy := k.pl.zLy) hI (sb_pre_y_fine₀ (d := d) hI)
  refine ⟨_, _, _, hs, rfl, ?_, ?_⟩
  · show (atomsOf _).Perm (atomsOf (a.tree.stripMarks.deadPairs ++ b.tree.stripMarks.deadPairs))
    rw [ha, hb, Record.sb_stubs, closePairs_append, ey₁, ex₁, atomsOf_append, atomsOf_append]
    exact List.perm_append_comm.trans (hax.append hay)
  · show (closeNames _ _ _).Perm (pairSides (a.tree.stripMarks.deadPairs ++ b.tree.stripMarks.deadPairs))
    rw [ha, hb, Record.sb_stubs, closeNames_eq, closePairs_append, pairSides_append, ← closeNames_eq,
      ← closeNames_eq, ey₂, ex₂, pairSides_append]
    exact List.perm_append_comm.trans (hsx.append hsy)

end SymPlGH.Paper.Section14Record