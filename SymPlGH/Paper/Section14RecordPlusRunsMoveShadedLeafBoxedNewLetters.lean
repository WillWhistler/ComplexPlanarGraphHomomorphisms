module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedCodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedTreeStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacMergeFree
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeAbsentPrefix
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf

/-!
# The runs of the shaded doubled leaf: no node after the box occurs along the box (proof of Lemma 14.23)

A node of the program written after the box with its cups (`Record.slCoarse`) occurs in the closed tree of the leaf
put into the box (`Record.slTreeBoxed`) nowhere (`Record.slTreeBoxed_newLetters_late`): the old contents, the rotated
content of `W` and the box are nodes of the box with its cups, which refer below its program, the cups of `W` place
strings of pieces below that program (`vacFree_nest`), and the crossings and readout leaves of the record, and the
items of the closed tree, lie on the program of the normal forms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

mutual
/-- The items of a tree whose nodes lie below `b` have their nodes below `b`. -/
theorem ritems_node_lt_of_below {b : ℕ} : ∀ t : RTree, t.NodesBelow b → ∀ it ∈ t.ritems, it.node < b
  | .equality cs, h => ritemsF_node_lt_of_below cs h
  | .crossing _ p _ c, h => by
    intro it hit
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact h.1
    · exact ritems_node_lt_of_below c h.2 it hit
    · exact h.1
  | .readout _ _ p _, h => by
    intro it hit
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit; exact h
  | .corner _, _ => by intro it hit; simp [RTree.ritems] at hit

theorem ritemsF_node_lt_of_below {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b →
    ∀ it ∈ (RTree.equality cs).ritems, it.node < b
  | .nil, _ => by intro it hit; simp [RTree.ritems, RForest.ritems] at hit
  | .cons t rest, h => by
    intro it hit
    simp only [RTree.ritems, RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact ritems_node_lt_of_below t h.1 it hit
    · exact ritemsF_node_lt_of_below rest h.2 it (by simpa [RTree.ritems] using hit)
end

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **The cups of the pieces of a string keep a content that avoids `q`**, when the pieces do not reach `q`. -/
theorem vacFree_nest {T : Record} {q : ℕ} (hB : Backward T.program) (hFR : Cat.FlatReach) (hq : q < T.program.length)
    (ws : WordProgram) : ∀ (ps : List ℕ) (n c pos : ℕ),
      (∀ k (hk : k < (slNestCups ws ps n c pos).length), T.exprs[n + k]? = some ((slNestCups ws ps n c pos)[k])) →
      c < n → (T.VacNodeFree Cat K q c ∧ T.VacLegsFree K q c) → (∀ p ∈ ps, VacGood T.program q p) →
      T.VacNodeFree Cat K q (if ps = [] then c else n + ps.length - 1) ∧
        T.VacLegsFree K q (if ps = [] then c else n + ps.length - 1)
  | [], _, c, _, _, _, hc, _ => by simpa using hc
  | p :: ps, n, c, pos, he, hcn, hc, hp => by
    have h0 : T.exprs[n]? = some (.placeCup p c pos) := by
      have := he 0 (by simp [slNestCups])
      simpa [slNestCups] using this
    have hn : T.VacNodeFree Cat K q n ∧ T.VacLegsFree K q n :=
      T.vacFree_plain' hB hFR hq h0 ⟨hp p List.mem_cons_self, hcn, hc⟩
    have ih := vacFree_nest hB hFR hq ws ps (n + 1) n (pos + (ws.word p).length)
      (fun k hk => by
        have := he (k + 1) (by simp only [slNestCups, List.length_cons, length_slNestCups] at hk ⊢; omega)
        rw [show n + (k + 1) = n + 1 + k by omega] at this
        simpa [slNestCups] using this)
      (by omega) hn (fun p' hp' => hp p' (List.mem_cons_of_mem _ hp'))
    have e : (if ps = [] then n else n + 1 + ps.length - 1) = n + (p :: ps).length - 1 := by
      rcases ps with _ | ⟨p', ps'⟩
      · simp
      · simp only [reduceCtorEq, if_false, List.length_cons]; omega
    rw [e] at ih
    simpa using ih

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **No node of the program written after the box with its cups occurs in the closed tree of the leaf put into the
box.** -/
theorem slTreeBoxed_newLetters_late (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) {r R : Record} {d N : ℕ} (hI : RunInv K r) (hWE : SLWEnds r d)
    (hR : (r.slBoxR ops scale d N).1.Extends R) (hEB : R.ExprsBackward) (hcov : Record.Covered Cat K R)
    (hRL : ∃ more, R.program = (r.sbParts d).sL.2 ++ more) (hB : Backward R.program)
    (hidx : (r.sbRrTrees d)[r.slTuIdx d]? =
      some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2)) :
    ∀ q, (r.slCoarse ops scale d N).1.program.length ≤ q → q < R.program.length →
      ∀ p x, ¬ Record.WOcc Cat K (r.slTreeBoxed ops scale R d N) q p x := by
  intro q hqS hq'
  set T := r.slTreeRec ops R d with hTd
  set S := (r.slCoarse ops scale d N).1 with hSd
  have hext : S.Extends T := ext_cupRec ops scale (slCoarse_ext_boxR ops scale r d N) hR rfl rfl
  have hg : WlpGood S := (slCoarse_good ops scale hI d N).1
  have hc2 : (r.slRf₂ ops d).2.node < R.exprs.length :=
    lt_of_lt_of_le (slRf₂_node_lt ops hI hWE) (slExt_trans (slBoxR_ext_rf₂ ops scale r d N) hR).length_le
  have hback : T.ExprsBackward := fun i h c hc => slCupExprs_backward ops hEB hc2 i h c hc
  have hcovT : Record.Covered Cat K T := slCupExprs_covered ops hI hcov hRL
  have hBT : Backward T.program := hB
  -- the nodes of the prefix avoid `q`
  have hnodeS : ∀ c < S.exprs.length, T.VacNodeFree Cat K q c := by
    intro c hc x hx
    have hA := (Record.absent_of_prefix hCat hNew hK hg hext hback hcovT hc hqS hq').1
    rw [← nodeTagged_eq_of_plusAt hx]
    intro e he bp hbp
    by_contra hne
    obtain ⟨kd, hkd⟩ := List.exists_mem_of_ne_nil _ hne
    exact hA ⟨e.1, bp.1, kd.1, kd.2⟩ ⟨e, he, rfl, bp, hbp, rfl, hkd⟩
  have hlegsS : ∀ c < S.exprs.length, T.VacLegsFree K q c := by
    intro c hc x hx i b hi
    rw [exprLegs_extend hK hext hg.1 hg.2 (Record.exprLegs_on_wlpGood hK hg) c hc] at hx
    have hin := Record.exprLegs_on_wlpGood hK hg c x hx _ hi
    simp only [Item.InProgram] at hin
    refine ⟨by
      have := hext.programLength_le; show i < R.program.length; omega, fun hr => ?_⟩
    have := progReach_le hB hr (by have := hext.programLength_le; show i < R.program.length; omega)
    omega
  have hfreeS : ∀ c < S.exprs.length, T.VacNodeFree Cat K q c ∧ T.VacLegsFree K q c :=
    fun c hc => ⟨hnodeS c hc, hlegsS c hc⟩
  -- the programs
  have hSp : (r.slProgram d).length ≤ S.program.length := by
    obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
    obtain ⟨m, hm⟩ := (slCoarse_good ops scale hI d N).2
    rw [hSd, hm, hm₂]; simp
  have hLS : (r.sbParts d).sL.2.length ≤ S.program.length := by
    obtain ⟨-, -, -, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
    have e := congrArg List.length hmL
    have := Record.sl_sLL_le hI d
    simp only [List.length_append] at e; omega
  have hle2 := (slCoarse_ext_rf₂ ops scale r d N).length_le
  -- the content of `W`, through the cups
  have hpc : ∀ p ∈ r.sbIPieces d ++ r.sbLeftPieces d, VacGood T.program q p := by
    intro p hp
    have := slPieces_lt hI d p hp
    refine ⟨by show p < R.program.length; omega, fun hr => ?_⟩
    have := progReach_le hB hr (by show p < R.program.length; omega)
    omega
  set es₁ := R.exprs ++ slNestCups R.program (r.sbIPieces d) R.exprs.length (r.slRf₂ ops d).2.node (r.slPosI R d)
    with hes₁
  set c₁ := (slCupWrite R.program (r.sbIPieces d) (r.slPosI R d) (R.exprs, (r.slRf₂ ops d).2.node)).2 with hc₁
  have hTe2 : T.exprs = es₁ ++ slNestCups R.program (r.sbLeftPieces d) es₁.length c₁ (r.slPosL R d) := rfl
  have hW1 : T.VacNodeFree Cat K q c₁ ∧ T.VacLegsFree K q c₁ := by
    have h := vacFree_nest (T := T) (Cat := Cat) (K := K) hBT hFR hq' R.program (r.sbIPieces d) R.exprs.length
      (r.slRf₂ ops d).2.node (r.slPosI R d)
      (fun k hk => by
        rw [hTe2, List.getElem?_append_left (by simp only [hes₁, List.length_append] at hk ⊢; omega), hes₁,
          List.getElem?_append_right (by omega)]
        simp)
      hc2 (hfreeS _ (lt_of_lt_of_le (slRf₂_node_lt ops hI hWE) hle2))
      (fun p hp => hpc p (List.mem_append_left _ hp))
    simpa [hc₁, slCupWrite] using h
  have hc₁lt : c₁ < es₁.length := by
    simp only [hc₁, slCupWrite, hes₁, List.length_append, length_slNestCups]
    split
    · omega
    · rename_i hne; have := List.length_pos_of_ne_nil hne; omega
  have hW2 : T.VacNodeFree Cat K q (r.slCupExprs ops R d).2 ∧ T.VacLegsFree K q (r.slCupExprs ops R d).2 := by
    have h := vacFree_nest (T := T) (Cat := Cat) (K := K) hBT hFR hq' R.program (r.sbLeftPieces d) es₁.length c₁
      (r.slPosL R d)
      (fun k hk => by rw [hTe2, List.getElem?_append_right (by omega)]; simp)
      hc₁lt hW1 (fun p hp => hpc p (List.mem_append_right _ hp))
    have e : (r.slCupExprs ops R d).2 = if r.sbLeftPieces d = [] then c₁ else es₁.length + (r.sbLeftPieces d).length - 1 := by
      rfl
    rw [e]; exact h
  -- the contents of the faces
  have hcontT : ∀ f, f < T.faces.length → T.VacNodeFree Cat K q (Record.faceContent T f) := by
    intro f hf
    have hfl : f < r.faces.length := by
      have : T.faces.length = r.faces.length := slPreBox_faces_length ops r R d
      omega
    by_cases hfW : f = Section14Record.faceOf r (r.graph.L d)
    · subst hfW
      rw [show Record.faceContent T (Section14Record.faceOf r (r.graph.L d)) = (r.slCupExprs ops R d).2 from
        slPreBox_content_W ops r R d hWE.W_lt]
      exact hW2.1
    · have hcf : Record.faceContent T f = Record.faceContent r f := by
        unfold Record.faceContent
        rw [show T.faces.getD f ([], [], 0) = (r.slPreBox ops R d).faces.getD f ([], [], 0) from rfl,
          slPreBox_getD_O ops r R d hfW]
        exact Record.slRrE_faceContent f
      rw [hcf]
      exact hnodeS _ (lt_of_lt_of_le (faceContent_r_lt ops hI d hfl) hle2)
  -- the tree at its place
  have hlt : r.slTuIdx d < (r.sbRrTrees d).length := (List.getElem?_eq_some_iff.mp hidx).1
  have hi : T.vertexTrees[r.slTuIdx d]? = some (r.slTuRoot d, r.slTu₀ d) := by
    show ((r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, r.slTu₀ d) ++ r.slMidTrees d)[r.slTuIdx d]? = _
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_set_self hlt]
  have htT : r.slTu₀ d ∈ T.trees := by
    unfold Record.trees
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? hi, rfl⟩)
  have hbelow := slTreeRec_below ops hI d R
  have hflat : ∀ p', p' < S.program.length → Cat.flatAddr R.program p' < Cat.flatAddr R.program q := fun p' hp' =>
    (hFC R.program hB p' (by omega) q hq').2.2 (by omega)
  -- assemble
  set U := r.slTreeBoxed ops scale R d N with hU
  have hUd : U = T.treeBoxed (r.slTuIdx d) (r.slTu₀ d) (r.slBoxKf ops R d) (r.slCoarse ops scale d N).2.node := rfl
  have hUp : U.program = R.program := rfl
  have hn : ∀ j, Record.nodeTagged Cat K U j = Record.nodeTagged Cat K T j := fun j => rfl
  have hports : ∀ f < U.faces.length,
      VacLeavesFree Cat U.program q (Record.nodeTagged Cat K U (Record.faceContent U f)) := by
    intro f hf
    rw [hn, hUp]
    rw [hUd, Record.treeBoxed_faces_length] at hf
    rcases Nat.lt_or_ge f T.faces.length with h1 | h1
    · have hfc : Record.faceContent U f = Record.faceContent T f := by
        rw [hUd]; unfold Record.faceContent; rw [Record.treeBoxed_getD_old h1]
      rw [hfc]
      exact (hcontT f h1).tagged hq'
    · have hfe : f = T.faces.length := by omega
      subst hfe
      have hbc : Record.faceContent U T.faces.length = (r.slCoarse ops scale d N).2.node := by
        rw [hUd]; unfold Record.faceContent; rw [Record.treeBoxed_getD_box]
      rw [hbc]
      exact (hnodeS _ (slCoarse_node_lt ops scale r d N)).tagged hq'
  have hcrossT : ∀ x ∈ Record.crossingItems T, x.2 < (r.slProgram d).length := by
    intro x hx
    unfold Record.crossingItems at hx
    obtain ⟨t', ht', hx'⟩ := List.mem_flatMap.mp hx
    exact RTree.crossKN_below t' (hbelow t' ht') x hx'
  have hreadT : ∀ x ∈ Record.readoutItems T, x.2.1 < (r.slProgram d).length := by
    intro x hx
    unfold Record.readoutItems at hx
    obtain ⟨t', ht', hx'⟩ := List.mem_flatMap.mp hx
    exact RTree.readKND_below t' (hbelow t' ht') x hx'
  refine (Record.absent_of_ports hports (fun x hx => ?_) (fun x hx => ?_)).1
  · obtain ⟨κ, p'⟩ := x
    rw [hUd] at hx
    rw [hUp]
    rcases Record.treeBoxed_cross hi hx with h | ⟨j, hj, rfl⟩
    · exact hflat _ (by have := hcrossT _ h; omega)
    · have := ritems_node_lt_of_below _ (hbelow _ htT) _ (tItem_mem hj)
      exact hflat _ (by omega)
  · obtain ⟨κ, p', d'⟩ := x
    rw [hUd] at hx
    rw [hUp]
    have h := Record.treeBoxed_read_items hi hx
    exact hflat _ (by have := hreadT _ h; omega)

end Record

end SymPlGH.Paper.Section14Record
