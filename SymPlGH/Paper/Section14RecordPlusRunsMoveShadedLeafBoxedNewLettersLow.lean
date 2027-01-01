module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLowNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentRetire
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentBox

/-!
# The runs of the shaded doubled leaf: no letter after the normal forms occurs along the box (proof of Lemma 14.23)

A node `q` of the program occurs nowhere in the closed tree of the leaf put into the box when the contents of the
record and the box avoid it and it lies past a prefix of the record with the closed tree of the leaf as one tree
(`Record.slTreeBoxed_noWOcc_of`). The letter of the box lies past the rotated content of `W`, and the box avoids it:
its fixed tensor reads leaves of letters, its detached tree reads nodes of the closed tree of the leaf, and the
regrouping and the cups read nodes of the contour (`Record.slCoarse_free_pw`). So no letter written after the program
handed to the normal forms occurs along the box (`Record.slTreeBoxed_newLetters`), the only such letter below the
program of the box being its own (`Record.slCoarse_letter_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **A node past a prefix occurs nowhere in the closed tree of the leaf put into the box**, when the box avoids it. -/
theorem slTreeBoxed_noWOcc_of (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) {r R : Record} {d N : ℕ} (hI : RunInv K r) (hWE : SLWEnds r d)
    (hR : (r.slBoxR ops scale d N).1.Extends R) (hEB : R.ExprsBackward) (hcov : Record.Covered Cat K R)
    (hRL : ∃ more, R.program = (r.sbParts d).sL.2 ++ more) (hB : Backward R.program)
    (hidx : (r.sbRrTrees d)[r.slTuIdx d]? =
      some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2))
    {S : Record} (hg : WlpGood S) (hext : S.Extends (r.slTreeRec ops R d))
    (h2 : (r.slRf₂ ops d).1.exprs.length ≤ S.exprs.length) (hSp : (r.slProgram d).length ≤ S.program.length)
    {q : ℕ} (hqS : S.program.length ≤ q) (hq' : q < R.program.length)
    (hbox : (r.slTreeRec ops R d).VacNodeFree Cat K q (r.slCoarse ops scale d N).2.node) :
    ∀ p x, ¬ Record.WOcc Cat K (r.slTreeBoxed ops scale R d N) q p x := by
  set T := r.slTreeRec ops R d with hTd
  have hc2 : (r.slRf₂ ops d).2.node < R.exprs.length :=
    lt_of_lt_of_le (slRf₂_node_lt ops hI hWE) (slExt_trans (slBoxR_ext_rf₂ ops scale r d N) hR).length_le
  have hback : T.ExprsBackward := fun i h c hc => slCupExprs_backward ops hEB hc2 i h c hc
  have hcovT : Record.Covered Cat K T := slCupExprs_covered ops hI hcov hRL
  have hBT : Backward T.program := hB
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
  have hLS : (r.sbParts d).sL.2.length ≤ S.program.length := by
    obtain ⟨-, -, -, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
    have e := congrArg List.length hmL
    have := Record.sl_sLL_le hI d
    simp only [List.length_append] at e; omega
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
      hc2 (hfreeS _ (lt_of_lt_of_le (slRf₂_node_lt ops hI hWE) h2))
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
    have e : (r.slCupExprs ops R d).2 =
        if r.sbLeftPieces d = [] then c₁ else es₁.length + (r.sbLeftPieces d).length - 1 := rfl
    rw [e]; exact h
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
      exact hnodeS _ (lt_of_lt_of_le (faceContent_r_lt ops hI d hfl) h2)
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
      exact hbox.tagged hq'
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

/-- **The box of the leaf with its cups avoids its own letter**, the node after the rotated content of `W`, in a
well-typed record that extends it whose nodes have expansions. -/
theorem slCoarse_free_pw (hFR : Cat.FlatReach) {r R : Record} {d N : ℕ} (hI : RunInv K r)
    (hext : (r.slCoarse ops scale d N).1.Extends R) (hB : Backward R.program) (hT : R.WellTyped K)
    (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (he : (r.slLeafTree d).isEmptyEquality = false)
    (hnodes : ∀ x ∈ (r.slTu₀ d).contour, x.1 < (r.slRf₂ ops d).1.program.length)
    (hcl : ∀ x ∈ (r.slTu₀ d).clearStubs.contour, x.1 < (r.slRf₂ ops d).1.program.length)
    (hk : (r.slTu₀ d).keys.Nodup)
    (hmine : (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTu₀ d).keys)) = (r.slTu₀ d).deadCross) :
    R.VacNodeFree Cat K (r.slRf₂ ops d).1.program.length (r.slCoarse ops scale d N).2.node := by
  set r₀ := (r.slRf₂ ops d).1 with hr₀
  set pw := r₀.program.length with hpwd
  set n := r₀.exprs.length with hn
  set rb := slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N r₀ with hrb
  set cs := (r.slTu₀ d).clearStubs.contour.reverse with hcs
  have hC : r.slCoarse ops scale d N = slCupChain r₀.program (slStubCups r₀.program (r.slTu₀ d) (r.slStubs d))
      (slRegroup cs rb) := slCoarse_eq ops scale r d N he
  rw [hC] at hext ⊢
  have hextG : (slRegroup cs rb).1.Extends R := slExt_trans (slCupChain_ext _ _ _) hext
  have hextB : rb.1.Extends R := slExt_trans (slRegroup_ext _ _) hextG
  have hpwR : pw < R.program.length := by
    have := hextB.programLength_le
    have e : rb.1.program.length = pw + 1 := by
      simp [hrb, slBoxStep, Record.pushExprs_program, hpwd]
    omega
  -- the four nodes of the box
  set r₁ : Record := { r₀ with program := r₀.program ++ [.letter (K.wire N).1 (K.wire N).2] } with hr₁
  set L : List ENode := [.fixed (ops.baseTag N) [] [pw], .detached (r.slLeafTree d) N,
    .scalar (scale N) (n + 1), .apply (n + 2) n] with hL
  have hl₁ : r₁.exprs.length = n := rfl
  have g : ∀ i (e : ENode), L[i]? = some e → R.exprs[n + i]? = some e := fun i e h => by
    have := pushExprs_getElem? r₁ L i e h
    rw [hl₁] at this
    exact hextB.getElem?_mg this
  have hR0 : R.exprs[n]? = some (.fixed (ops.baseTag N) [] [pw]) := g 0 _ rfl
  have hR1 : R.exprs[n + 1]? = some (.detached (r.slLeafTree d) N) := g 1 _ rfl
  have hR2 : R.exprs[n + 2]? = some (.scalar (scale N) (n + 1)) := g 2 _ rfl
  have hR3 : R.exprs[n + 3]? = some (.apply (n + 2) n) := g 3 _ rfl
  obtain ⟨hn0, he0⟩ := exprs_get_of_getElem? hR0
  obtain ⟨hn1, he1⟩ := exprs_get_of_getElem? hR1
  obtain ⟨X0, hX0⟩ := hsome n hn0
  obtain ⟨X1, hX1⟩ := hsome (n + 1) hn1
  -- the detached tree avoids the letter
  have hleaf := slLeafTree_below hI d
  have hSp : (r.slProgram d).length ≤ pw := by
    obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
    rw [hpwd, hr₀, hm₂]; simp
  have hok : (r.slLeafTree d).NodesOK (VacGood R.program pw) :=
    RTree.nodesOK_of_below (fun p hp => slGood_lt hB hpwR (by omega)) _ hleaf
  have f₁ := Record.vacFree_detached (K := K) hB hFR hpwR hR1 hok
  -- the applied box
  have hl0 : R.exprLegs K n = some ([], [Item.node pw false]) := by
    rw [exprLegs_eq K R n hn0, he0]; rfl
  obtain ⟨src1, tgt1, hlg1, -⟩ := hT (n + 1) hn1
  obtain ⟨hl2, hp2⟩ := plusAt_scalar_sl Cat K hR2 (by omega)
  have hX2 : Record.plusAt Cat (Cat.legTag R.program) K R (n + 2) = some X1 := by rw [hp2]; exact hX1
  have hlg2 : R.exprLegs K (n + 2) = some (src1, tgt1) := by rw [hl2]; exact hlg1
  obtain ⟨hl3, hp3⟩ := plusAt_apply_sl Cat K hT hR3 (by omega) (by omega) hX0 hX2 hl0 hlg2
  have hbox : SlFree Cat K R pw rb := by
    refine ⟨by simp [hrb, slBoxStep, Record.pushExprs_program, hpwd], by
      simp [hrb, slBoxStep, Record.pushExprs_exprs, hn], ?_, ?_⟩
    · show R.VacNodeFree Cat K pw (n + 3)
      intro x hx
      rw [hp3] at hx
      cases hx
      obtain ⟨k, -, rfl⟩ := plusAt_fixed_shape (Cat := Cat) (K := K) hR0 hX0
      exact (vf_wrapOcc (Cat := Cat) hpwR n 0 k _ _ (boxApply_flatW_listed _) (boxApply_flatW_listed _)).comp
        (f₁.1 X1 hX1)
    · show R.VacLegsFree K pw (n + 3)
      intro x hx i b hi
      rw [hl3] at hx
      cases hx
      exact f₁.2 _ hlg1 i b (List.mem_append_right _ (by simpa using hi))
  have hG : SlFree Cat K R pw (slRegroup cs rb) :=
    slFree_regroup (Cat := Cat) (K := K) hB hFR hpwR cs rb hextG hbox (fun x hx => slGood_lt hB hpwR
      (hcl x (List.mem_reverse.mp hx)))
  have hCC : SlFree Cat K R pw (slCupChain r₀.program (slStubCups r₀.program (r.slTu₀ d) (r.slStubs d))
      (slRegroup cs rb)) :=
    slFree_cupChain (Cat := Cat) (K := K) hB hFR hpwR _ _ _ hext hG (fun c hc => by
      obtain ⟨b, hb⟩ := slStubCups_nodes r₀.program (r.slTu₀ d) (r.slStubs d) hk hmine c hc
      exact slGood_lt hB hpwR (hnodes (c.2.2.1, b) hb))
  exact hCC.2.2.1

/-- **No letter written after the program handed to the normal forms occurs in the closed tree of the leaf put into
the box** (the hypothesis `newLetters` of `Record.slTreeBoxed_links` at the cutoff `n₀` of that program, and at every
later cutoff), given the facts of the box that `coarseBox_treeBoxed_inputs` asks. -/
theorem slTreeBoxed_newLetters (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) {r R : Record} {d N : ℕ} (hI : RunInv K r) (hWE : SLWEnds r d)
    (hR : (r.slBoxR ops scale d N).1.Extends R) (hEB : R.ExprsBackward) (hcov : Record.Covered Cat K R)
    (hRL : ∃ more, R.program = (r.sbParts d).sL.2 ++ more) (hB : Backward R.program)
    (hidx : (r.sbRrTrees d)[r.slTuIdx d]? =
      some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2))
    (hT : (r.slTreeRec ops R d).WellTyped K)
    (hsome : ∀ j, j < (r.slTreeRec ops R d).exprs.length →
      ∃ x, Record.plusAt Cat (Cat.legTag (r.slTreeRec ops R d).program) K (r.slTreeRec ops R d) j = some x)
    (hnodes : ∀ x ∈ (r.slTu₀ d).contour, x.1 < (r.slRf₂ ops d).1.program.length)
    (hcl : ∀ x ∈ (r.slTu₀ d).clearStubs.contour, x.1 < (r.slRf₂ ops d).1.program.length)
    (hk : (r.slTu₀ d).keys.Nodup)
    (hmine : (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTu₀ d).keys)) = (r.slTu₀ d).deadCross)
    {n₀ : ℕ} (hn₀ : (r.sbParts d).sLL.2.length ≤ n₀) :
    ∀ q, n₀ ≤ q → (∃ c o, R.program.getD q .empty = .letter c o) →
      ∀ p x, ¬ Record.WOcc Cat K (r.slTreeBoxed ops scale R d N) q p x := by
  intro q hq hl
  have hq' : q < R.program.length := by
    obtain ⟨c, o, h⟩ := hl
    by_contra hc
    rw [List.getD_eq_default _ _ (by omega)] at h
    cases h
  have hextC : (r.slCoarse ops scale d N).1.Extends (r.slTreeRec ops R d) :=
    ext_cupRec ops scale (slCoarse_ext_boxR ops scale r d N) hR rfl rfl
  by_cases hlate : (r.slCoarse ops scale d N).1.program.length ≤ q
  · exact slTreeBoxed_newLetters_late ops scale hCat hNew hK hFC hFR hI hWE hR hEB hcov hRL hB hidx q hlate hq'
  -- a letter of the box with its cups
  have hlC : ∃ c o, (r.slCoarse ops scale d N).1.program.getD q .empty = .letter c o := by
    obtain ⟨m, hm⟩ := hextC.program
    obtain ⟨c, o, h⟩ := hl
    refine ⟨c, o, ?_⟩
    have hm' : R.program = (r.slCoarse ops scale d N).1.program ++ m := hm
    rw [hm', List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)] at h
    rw [List.getD_eq_getElem?_getD]; exact h
  obtain ⟨rfl, he⟩ := slCoarse_letter_eq ops scale r d N (by omega) hlC
  have hSp : (r.slProgram d).length ≤ (r.slRf₂ ops d).1.program.length := by
    obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
    rw [hm₂]; simp
  exact slTreeBoxed_noWOcc_of ops scale hCat hNew hK hFC hFR hI hWE hR hEB hcov hRL hB hidx
    (slRf₂_good ops hI d) (slExt_trans (slCoarse_ext_rf₂ ops scale r d N) hextC) le_rfl hSp le_rfl hq'
    (slCoarse_free_pw ops scale hFR hI hextC hB hT hsome he hnodes hcl hk hmine)

end Record

end SymPlGH.Paper.Section14Record
