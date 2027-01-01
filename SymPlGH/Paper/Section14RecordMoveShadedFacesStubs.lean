module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesStrips
public import SymPlGH.Paper.Section14RecordMoveShadedTrees
public import SymPlGH.Paper.Section14RecordMoveShadedFacesParts
public import SymPlGH.Paper.Section14RecordMoveShadedFacesItems

/-!
# The removed crossings of the shaded bigon against strips of the state (proof of Lemma 14.23)

The normal forms of the shaded bigon remove the crossings over subtrees without leaves of the two grafted trees, those
of `x` first (`Record.sb_stubs`). The grafted tree of `x` before its normal form has the structure of the re-rooted old
state tree with a tree in place of the corner leaf of `P_x` that cleans like the library's graft (`sb_x_pre_merged`),
and so the pairs of sides of its removed crossings, named after the move, have the names and the atoms of strip
pairs of that tree (`sb_x_dead`); the same at `y` (`sb_y_pre_merged`, `sb_y_dead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## The crossings over subtrees without leaves -/

mutual
theorem RTree.mem_deadCross : ∀ {t : RTree} {x : ℕ × ℕ × Bool}, x ∈ t.deadCross →
    x.1 ∈ t.keys ∧ ∀ b, t.NodesBelow b → x.2.1 < b
  | .equality cs, x, h => RForest.mem_deadCross (cs := cs) h
  | .crossing key p inv c, x, h => by
    simp only [RTree.deadCross, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h₁, h₂⟩ := RTree.mem_deadCross h
      exact ⟨by simp [RTree.keys, h₁], fun b hb => h₂ b hb.2⟩
    · split at h
      · simp only [List.mem_singleton] at h
        subst h
        exact ⟨by simp [RTree.keys], fun b hb => hb.1⟩
      · simp at h
  | .readout _ _ _ _, _, h => by simp [RTree.deadCross] at h
  | .corner _, _, h => by simp [RTree.deadCross] at h

theorem RForest.mem_deadCross : ∀ {cs : RForest} {x : ℕ × ℕ × Bool}, x ∈ cs.deadCross →
    x.1 ∈ cs.keys ∧ ∀ b, cs.NodesBelow b → x.2.1 < b
  | .nil, _, h => by simp [RForest.deadCross] at h
  | .cons t rest, x, h => by
    simp only [RForest.deadCross, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h₁, h₂⟩ := RTree.mem_deadCross h
      exact ⟨by simp [RForest.keys, h₁], fun b hb => h₂ b hb.1⟩
    · obtain ⟨h₁, h₂⟩ := RForest.mem_deadCross h
      exact ⟨by simp [RForest.keys, h₁], fun b hb => h₂ b hb.2⟩
end

theorem crossPair_congr {ws ws' : WordProgram} {nm nm' : Naming} {x : ℕ × ℕ × Bool}
    (hw : (ws.word x.2.1).length = (ws'.word x.2.1).length) (hn : ∀ s i, nm x.1 s i = nm' x.1 s i) :
    crossPair ws nm x = crossPair ws' nm' x := by
  simp only [crossPair, names, hw, hn]

theorem closePairs_congr {ws ws' : WordProgram} {nm nm' : Naming} {l : List (ℕ × ℕ × Bool)}
    (h : ∀ x ∈ l, (ws.word x.2.1).length = (ws'.word x.2.1).length ∧ ∀ s i, nm x.1 s i = nm' x.1 s i) :
    closePairs ws nm l = closePairs ws' nm' l := by
  rw [closePairs_eq_reverse, closePairs_eq_reverse]
  congr 1
  exact List.map_congr_left fun x hx => crossPair_congr (h x hx).1 (h x hx).2

theorem closeNames_congr {ws ws' : WordProgram} {nm nm' : Naming} {l : List (ℕ × ℕ × Bool)}
    (h : ∀ x ∈ l, (ws.word x.2.1).length = (ws'.word x.2.1).length ∧ ∀ s i, nm x.1 s i = nm' x.1 s i) :
    closeNames ws nm l = closeNames ws' nm' l := by
  rw [closeNames_eq, closeNames_eq, closePairs_congr h]

/-! ## The removed crossings of the shaded bigon -/

namespace Record

variable (r : Record) (d : ℕ)

/-- The grafted tree of `x` before its normal form. -/
abbrev sbTx₀ : RTree := RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2

/-- The grafted tree of `y` before its normal form. -/
abbrev sbTy₀ : RTree := RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2

/-- **The crossings that the shaded bigon removes** are those over subtrees without leaves of the grafted tree of
`x`, then those of the grafted tree of `y`. -/
theorem sb_stubs : NormStep.stubs (r.sbParts d).steps = (r.sbTx₀ d).deadCross ++ (r.sbTy₀ d).deadCross := by
  unfold SBParts.steps
  rw [stubs_append]
  exact congrArg₂ (· ++ ·) (RTree.stubs_norm _ _) (RTree.stubs_norm _ _)

end Record

variable {K : RecordKit} {Kt : OpenKit} {r : Record} {d : ℕ} {nm : Naming} {zpx zpy zLx zLy : List ℕ}

/-- **The grafted tree of `x` before its normal form has the structure of the re-rooted old state tree with a tree
in place of the corner leaf of `P_x`** that cleans like the library's graft at `P_x`. -/
theorem sb_x_pre_merged (hI : RunInv K r) {FJ FI : List (Bool × CTree)}
    (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) (X₀ : CTree)
    (hX : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm) X₀.clean)
    (hdis : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hroot : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 ≠ r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) ∈
        (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames) :
    ∃ Sx, Sx.clean = (sbXg Kt FJ FI zpx zLx).clean ∧
      CTree.Merged ((r.sbTx₀ d).toCTree (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy))
        ((sbAx r.graph X₀ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
          (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).substAt (r.graph.sbCname (r.graph.sbP d)) Sx) := by
  obtain ⟨Sx, hSm, hSc, -⟩ := H.xg_merged
  obtain ⟨more, e₀⟩ := sbProgram_grow₀ r d H.backward H.hang
  have hA := sb_pre_merged (d := d) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy) H.backward more
    (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))
    (Record.fine_vertex hI _) X₀ hX hdis hroot
  rw [← e₀] at hA
  refine ⟨Sx, hSc, ?_⟩
  rw [RTree.toCTree_sbSubstCorner]
  exact CTree.Merged.substAtS _ hSm hA

/-- **The grafted tree of `y` before its normal form has the structure of the re-rooted old state tree with a tree
in place of the corner leaf of `Q_y`** that cleans like the library's graft at `Q_y`. -/
theorem sb_y_pre_merged (hI : RunInv K r) {FJ FI : List (Bool × CTree)}
    (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) (Y₀ : CTree)
    (hY : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm) Y₀.clean)
    (hdis : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hroot : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠ r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames) :
    ∃ Sy, Sy.clean = (sbYg Kt FJ FI zpy zLy).clean ∧
      CTree.Merged ((r.sbTy₀ d).toCTree (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy))
        ((sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
          (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).substAt (r.graph.sbCname (r.graph.sbQ d)) Sy) := by
  obtain ⟨Sy, hSm, hSc, -⟩ := H.yg_merged
  obtain ⟨more, e₀⟩ := sbProgram_grow₀ r d H.backward H.hang
  have hA := sb_pre_merged (d := d) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy) H.backward more
    (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))
    (Record.fine_vertex hI _) Y₀ hY hdis hroot
  rw [← e₀] at hA
  refine ⟨Sy, hSc, ?_⟩
  rw [RTree.toCTree_sbSubstCorner]
  exact CTree.Merged.substAtS _ hSm hA

/-- The program after the move extends the program of the grafted trees. -/
theorem sb_program_ext (hI : RunInv K r) : ∃ more, (r.sb d).program = (r.sbParts d).sLL.2 ++ more := by
  obtain ⟨a, ea⟩ := (Record.sb_norm_x hI d shadedKit₀ false).grow
  obtain ⟨b, eb⟩ := (Record.sb_norm_y hI d shadedKit₀ false).grow
  exact ⟨a ++ b, by rw [Record.sb_program, eb, ea, List.append_assoc]⟩

/-- **The removed crossings of a grafted tree named after the move**: their pairs of sides, read on the program and
under the naming after the move, are those read before the normal forms. -/
theorem sb_closePairs_pre (hI : RunInv K r) {t : RTree}
    (ht : t.Fine (r.sbParts d).sLL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) :
    closePairs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) t.deadCross =
        closePairs (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy) t.deadCross ∧
      closeNames (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) t.deadCross =
        closeNames (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy) t.deadCross := by
  obtain ⟨more, e⟩ := sb_program_ext (d := d) hI
  have h : ∀ x ∈ t.deadCross, ((r.sb d).program.word x.2.1).length = ((r.sbParts d).sLL.2.word x.2.1).length ∧
      ∀ s i, sbNaming r d nm zpx zpy zLx zLy x.1 s i = sbNaming₀ r d nm zpx zpy zLx zLy x.1 s i := by
    intro x hx
    obtain ⟨hk, hp⟩ := RTree.mem_deadCross hx
    refine ⟨by rw [e, WordProgram.word_append _ _ (hp _ ht.1)], fun s i => ?_⟩
    rw [Record.sbNaming_low hI d nm zpx zpy zLx zLy (ht.2.1 _ hk)]
  exact ⟨closePairs_congr h, closeNames_congr h⟩

end SymPlGH.Paper.Section14Record
