module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesStubs
public import SymPlGH.Paper.Section14RecordMoveShadedTreesFinal

/-!
# The removed crossings of the shaded bigon are strips of the state (proof of Lemma 14.23)

The pairs of sides of the crossings that the shaded bigon removes, read on the program and under the naming after the
move, have, up to order, the names and the atoms of strip pairs of the stripped state after the black bigon: strips
of the trees of `x` and `y` with the grafts in place (`SBCase.dead_strips`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

variable {K : RecordKit} {Kt : OpenKit} {r : Record} {d : ℕ} {nm : Naming}

theorem closePairs_append (ws : WordProgram) (nm : Naming) (l₁ l₂ : List (ℕ × ℕ × Bool)) :
    closePairs ws nm (l₁ ++ l₂) = closePairs ws nm l₂ ++ closePairs ws nm l₁ := by
  rw [closePairs_eq_reverse, closePairs_eq_reverse, closePairs_eq_reverse, List.map_append, List.reverse_append]

theorem pairSides_filter_ne : ∀ qs : List (List ℕ × List ℕ), pairSides (qs.filter pairNe) = pairSides qs
  | [] => rfl
  | q :: qs => by
    have ih := pairSides_filter_ne qs
    by_cases h : pairNe q = true
    · rw [List.filter_cons_of_pos h]
      simp only [pairSides, List.flatMap_cons] at ih ⊢
      rw [ih]
    · rw [List.filter_cons_of_neg h]
      have h' : q.1 ++ q.2 = [] := by simpa [pairNe] using h
      simp only [pairSides, List.flatMap_cons] at ih ⊢
      rw [ih, h', List.nil_append]

theorem atomsOf_append (a b : List (List ℕ × List ℕ)) : atomsOf (a ++ b) = atomsOf a ++ atomsOf b :=
  List.flatMap_append

/-- **One grafted tree against the state**: the removed crossings of a grafted tree with the structure of `A` with
`S` in place of the leaf `c` have the names and atoms of strip pairs of the stripped tree `T` with `S'` in place of `c`,
when `T` stripped cleans like `A` and `S` like `S'`. -/
theorem dead_strips_graft {ws : WordProgram} {nm₀ : Naming} {t : RTree} {A S T S' : CTree} {c : ℕ}
    (hm : CTree.Merged (t.toCTree ws nm₀) (A.substAt c S)) (hA : T.stripMarks.clean = A.clean)
    (hS : S.clean = S'.clean) (hc : c ∈ T.leaves) :
    ∃ qs : List (List ℕ × List ℕ), (∀ q ∈ qs, q ∈ ((T.substAt c S').stripMarks).stripPairs) ∧
      (atomsOf (closePairs ws nm₀ t.deadCross)).Perm (atomsOf qs) ∧
      (closeNames ws nm₀ t.deadCross).Perm (pairSides qs) := by
  obtain ⟨qs, hq, ha, hs⟩ := RTree.dead_strips hm
  refine ⟨qs.filter pairNe, fun q h => ?_, by rw [atomsOf_filter_ne]; exact ha, by rw [pairSides_filter_ne]; exact hs⟩
  obtain ⟨h₁, h₂⟩ := List.mem_filter.mp h
  exact mem_stripPairs_graft hA hS hc h₂ (hq q h₁)

/-- **The removed crossings of the shaded bigon are strips of the state**: read on the program and under the naming
after the move, their pairs of sides have, up to order, the names and the atoms of strip pairs of the stripped state
after the black bigon. -/
theorem SBCase.dead_strips {D : Type} [Fintype D] [DecidableEq D] (hI : RunInv K r) (k : SBCase D)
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
    (hlx : k.S₀.cname (k.S₀.bbRe₂ k.pl) ∈ k.pl.Tx.leaves) (hly : k.S₀.cname (k.S₀.bbRe₁ k.pl) ∈ k.pl.Ty.leaves)
    {a b : VRec k.Dart} (hpx : (k.S₀.bbX' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some a)
    (hpy : (k.S₀.bbY' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some b) :
    ∃ qs : List (List ℕ × List ℕ), (∀ q ∈ qs, (k.next Kt).strip.HasStrip q) ∧
      (atomsOf (closePairs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (NormStep.stubs (r.sbParts d).steps))).Perm (atomsOf qs) ∧
      (closeNames (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (NormStep.stubs (r.sbParts d).steps)).Perm (pairSides qs) := by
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
  rw [← hcP] at hmx
  rw [← hcQ] at hmy
  obtain ⟨qx, hqx, hax, hsx⟩ := dead_strips_graft hmx hTx hSx hlx
  obtain ⟨qy, hqy, hay, hsy⟩ := dead_strips_graft hmy hTy hSy hly
  obtain ⟨ex₁, ex₂⟩ := sb_closePairs_pre (d := d) (nm := nm) (zpx := k.pl.zpx) (zpy := k.pl.zpy) (zLx := k.pl.zLx)
    (zLy := k.pl.zLy) hI (Record.sb_pre_x hI d)
  obtain ⟨ey₁, ey₂⟩ := sb_closePairs_pre (d := d) (nm := nm) (zpx := k.pl.zpx) (zpy := k.pl.zpy) (zLx := k.pl.zLx)
    (zLy := k.pl.zLy) hI (sb_pre_y_fine₀ (d := d) hI)
  refine ⟨qy ++ qx, fun q h => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl ⟨_, by rw [hs]; exact List.mem_cons_of_mem _ List.mem_cons_self, by
        show q ∈ b.tree.stripMarks.stripPairs
        rw [hb]; exact hqy q h⟩
    · exact Or.inl ⟨_, by rw [hs]; exact List.mem_cons_self, by
        show q ∈ a.tree.stripMarks.stripPairs
        rw [ha]; exact hqx q h⟩
  · rw [Record.sb_stubs, closePairs_append, ey₁, ex₁, atomsOf_append, atomsOf_append]
    exact hay.append hax
  · rw [Record.sb_stubs, closeNames_eq, closePairs_append, pairSides_append, ← closeNames_eq, ← closeNames_eq, ey₂,
      ex₂, pairSides_append]
    exact hsy.append hsx

end SymPlGH.Paper.Section14Record
