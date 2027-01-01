module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedFields
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedDrop
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRenode
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsHead

/-!
# The runs of the shaded doubled leaf: what the steps of the box read of the record (proof of Lemma 14.23)

The program of the record after the move extends the program of the nodes of the block of the regrouped box
(`Record.slNV_prog`); the crossings and readout leaves of the record with the closed tree of the leaf as one tree lie on
the program of the normal forms, and so below the program of the regrouped box (`Record.slTreeRec_low`); the contents
of the faces of the record after the box are nodes of the expressions of the record after the move
(`Record.slBoxRec_contents`); the box with its cups is one of its expressions (`Record.slCoarse_node_lt`), and the
regrouped box extends the record with the cups of `W` absorbed (`Record.slBoxR_ext_uncupped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- The regrouped box of the leaf extends the rotated content of `W`. -/
theorem slBoxR_ext_rf₂ (r : Record) (d N : ℕ) : (r.slRf₂ ops d).1.Extends (r.slBoxR ops scale d N).1 :=
  slRetBox_ext ops scale _ _ _ _ _ _ _ _

/-- **The record after the move extends the content of `W` after the retirement of the closed tree of the leaf**, in
the final digon and away from it. -/
theorem slRf₃_extends_out (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    (r.slRf₃ ops scale d N).1.Extends r' := by
  cases hf : r.graph.slFinal d
  · obtain ⟨N₁, hN₁, hp, he, -, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop hf
    rw [hN] at hN₁
    cases hN₁
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := slExt_trans (slRotItems_extends ops ((r.slSegR d).map r.slItemFlag)
      (r.slRf₃ ops scale d N)) (slStubCloses_ext (r.slStubsH d) (r.slReading₀ d) (r.slRf₄ ops scale d N))
    exact ⟨⟨m, by rw [hp]; exact hm⟩, ⟨n, by rw [he]; exact hn⟩⟩
  · exact slRf₃_extends_final ops scale test hop hf hN

/-- The record after the move extends the regrouped box of the leaf. -/
theorem slBoxR_ext_out (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    (r.slBoxR ops scale d N).1.Extends r' :=
  slExt_trans (slRetBox_ext_retire ops scale _ _ _ _ _ _ _ _ (r.slRf₂ ops d)).1
    (slRf₃_extends_out ops scale test hop hN)

/-- **The program of the record after the move extends the program of the nodes of the block of the regrouped box.** -/
theorem slNV_prog (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    ∃ more, r'.program = (r.slNV ops scale d N).2 ++ more := by
  obtain ⟨m₁, hm₁⟩ := (slRetBox_ext_retire ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
    (r.slV d) (r.slNX d) (some (r.slCfine d)) (r.slRf₂ ops d)).2
  obtain ⟨⟨m₂, hm₂⟩, -⟩ := slRf₃_extends_out ops scale test hop hN
  refine ⟨m₁ ++ m₂, ?_⟩
  rw [hm₂]
  show (slRetire ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d) (r.slNX d)
    (some (r.slCfine d)) (r.slRf₂ ops d)).1.program ++ m₂ = _
  rw [hm₁, List.append_assoc]; rfl

/-- The program of the regrouped box extends the program of the normal forms. -/
theorem slBoxR_prog_ge (r : Record) (d N : ℕ) : (r.slProgram d).length ≤ (r.slBoxR ops scale d N).1.program.length := by
  obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
  obtain ⟨⟨m, hm⟩, -⟩ := slBoxR_ext_rf₂ ops scale r d N
  rw [hm, hm₂]; simp

/-- **The trees of the record with the closed tree of the leaf as one tree lie on the program of the normal forms.** -/
theorem slTreeRec_below {r : Record} (hI : RunInv K r) (d : ℕ) (R : Record) :
    ∀ t ∈ (r.slTreeRec ops R d).trees, t.NodesBelow (r.slProgram d).length := by
  have hprog := Record.sl_program_le hI d
  have hold : ∀ t ∈ r.trees, t.NodesBelow (r.slProgram d).length := fun t ht =>
    RTree.nodesBelow_le hprog _ (hI.treesBelow t ht)
  have hvx : (r.sbParts d).vx.1.2.NodesBelow (r.slProgram d).length :=
    RTree.nodesBelow_le hprog _ (rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)).1
  have hvy : (r.sbParts d).vy.1.2.NodesBelow (r.slProgram d).length :=
    RTree.nodesBelow_le hprog _ (rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)).1
  have htu : (r.slTu₀ d).NodesBelow (r.slProgram d).length := by
    cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]; exact Record.sl_slTx_below hI d
    · rw [Record.slTu₀_side_true r d hs]; exact Record.sl_slTy_below hI d
  have hB := slBlock_nodes hI d
  have hsI : ∀ p, (r.sbParts d).sI.1 = some p → p < (r.slProgram d).length := fun p hp => by
    have := hB ⟨2 * r.sbKeyBound, some false, p⟩ (by
      simp only [List.mem_append]; left; left; left; left; left; right
      unfold Record.sbSide2b; rw [hp]; simp)
    exact this
  have hsL : ∀ p, some p ∈ (r.sbParts d).sL.1 → p < (r.slProgram d).length := fun p hp => by
    obtain ⟨-, -, ⟨mI, hmI⟩, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
    have := (Record.sb_sL_spec hI d).2.2 p hp
    have e := congrArg List.length hmL
    have := Record.sl_sLL_le hI d
    simp only [List.length_append] at e; omega
  have hcross : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (ns : List (Option ℕ)),
      (∀ p, some p ∈ ns → p < (r.slProgram d).length) →
      ∀ v ∈ sbStretchCross fs keys ns, v.2.NodesBelow (r.slProgram d).length := by
    intro fs
    induction fs with
    | nil => intro _ _ _ v hv; simp [sbStretchCross] at hv
    | cons f fs ih =>
      intro keys ns hns v hv
      rw [sbStretchCross.eq_2] at hv
      split at hv
      · exact ih keys ns hns v hv
      · split at hv
        · rename_i p hp
          rcases List.mem_cons.mp hv with rfl | hv
          · refine ⟨hns p ?_, trivial⟩
            cases ns with
            | nil => simp at hp
            | cons a t => simp at hp; subst hp; exact List.mem_cons_self
          · exact ih keys.tail ns.tail (fun p hp => hns p (List.mem_of_mem_tail hp)) v hv
        · exact ih keys.tail ns.tail (fun p hp => hns p (List.mem_of_mem_tail hp)) v hv
  intro t ht
  simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨v, hv, rfl⟩ | ⟨s, hs, g, hg, rfl⟩
  · show v.2.NodesBelow _
    change v ∈ (r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, r.slTu₀ d) ++ r.slMidTrees d at hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · unfold sbRrTrees at hv
        rcases List.mem_or_eq_of_mem_set hv with hv | rfl
        · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
          · exact hold v.2 (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
          · exact hvx
        · exact hvy
      · exact htu
    · unfold slMidTrees at hv
      split at hv
      · unfold crossTreeOf at hv
        cases hp : (r.sbParts d).sI.1 with
        | none => rw [hp] at hv; simp at hv
        | some p =>
          rw [hp] at hv
          simp only [List.mem_singleton] at hv
          subst hv; exact ⟨hsI p hp, trivial⟩
      · exact hcross _ _ _ hsL v hv
  · change s ∈ r.slBoxStretches d at hs
    unfold slBoxStretches at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    apply hold
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨s₀, hs₀, List.mem_map.mpr ⟨g, ?_, rfl⟩⟩)
    split at hg
    · exact (List.mem_filter.mp hg).1
    · exact hg

/-- **The crossings and readout leaves of the record with the closed tree of the leaf as one tree lie below the program
of the regrouped box.** -/
theorem slTreeRec_low {r : Record} (hI : RunInv K r) (d N : ℕ) (R : Record) :
    ∀ t ∈ (r.slTreeRec ops R d).trees, (∀ x ∈ t.crossingsKN, x.2 < (r.slBoxR ops scale d N).1.program.length) ∧
      ∀ x ∈ t.readoutsKND, x.2.1 < (r.slBoxR ops scale d N).1.program.length := by
  intro t ht
  have hb := RTree.nodesBelow_le (slBoxR_prog_ge ops scale r d N) _ (slTreeRec_below ops hI d R t ht)
  exact ⟨RTree.crossKN_below t hb, RTree.readKND_below t hb⟩

/-- **The box with its cups is one of its expressions.** -/
theorem slCoarse_node_lt (r : Record) (d N : ℕ) :
    (r.slCoarse ops scale d N).2.node < (r.slCoarse ops scale d N).1.exprs.length :=
  slCupChain_node_lt_ex _ _ _ (slRegroup_node_lt_ex _ (slBoxOf_node_lt_ex ops _ _ _ _ _))

/-- **The regrouped box extends the record with the cups of `W` absorbed**, when the record after the move extends it. -/
theorem slBoxR_ext_uncupped {r R : Record} {d N : ℕ} (h : (r.slBoxR ops scale d N).1.Extends R) :
    (r.slBoxR ops scale d N).1.Extends (r.slUncupped ops scale R d N) := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := h
  obtain ⟨es, hes⟩ := slCupExprs_prefix ops r R d
  refine ⟨⟨m, hm⟩, ⟨n ++ es, ?_⟩⟩
  show (r.slCupExprs ops R d).1 = _
  rw [hes, hn, List.append_assoc]

/-- **The contents of the faces of the record after the box are nodes of the expressions of the record after the
move.** -/
theorem slBoxRec_contents (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ}
    (hI : RunInv K r) (hWE : SLWEnds r d)
    (hop : shadedLeafOpAt ops test scale r d = some r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    ∀ f, Record.faceContent (r.slBoxRec ops scale r' d N) f < r'.exprs.length := by
  have hW := hWE.W_lt
  have h₂ := Record.slRf₂_extends_out ops test scale hop
  have hWc : (r.slRf₂ ops d).2.node < r'.exprs.length :=
    lt_of_lt_of_le (slRf₂_node_lt ops hI hWE) h₂.length_le
  have hBc : (r.slBoxR ops scale d N).2.node < r'.exprs.length :=
    lt_of_lt_of_le (slRetBox_node_lt ops scale _ _ _ _ _ _ _ _) (slBoxR_ext_out ops scale test hop hN).length_le
  have hr : r.exprs.length ≤ r'.exprs.length := by
    have e : (r.slRf₀ d).1.exprs = r.exprs := rfl
    have := (slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _) :
      (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1).length_le
    rw [e] at this; exact this.trans h₂.length_le
  intro f
  by_cases hfl : f < r.faces.length
  · by_cases hfW : f = Section14Record.faceOf r (r.graph.L d)
    · subst hfW; rw [slBoxRec_content_W ops scale r r' d N hW]; exact hWc
    · have e : Record.faceContent (r.slBoxRec ops scale r' d N) f = Record.faceContent r f := by
        unfold Record.faceContent
        rw [slBoxRec_getD_O ops scale r r' d N hfW hfl, slPreBox_getD_O ops r r' d hfW]
        exact Record.slRrE_faceContent f
      rw [e]
      obtain ⟨its, hl, -⟩ := hI.contentItems _ (List.getElem_mem hfl)
      have : Record.faceContent r f = r.faces[f].2.2 := by
        unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hfl]
      rw [this]
      exact lt_of_lt_of_le (Record.exprLegs_lt hl) hr
  · by_cases hfb : f = r.faces.length
    · subst hfb; rw [slBoxRec_content_box]; exact hBc
    · have e : Record.faceContent (r.slBoxRec ops scale r' d N) f = 0 := by
        unfold Record.faceContent
        rw [List.getD_eq_default _ _ (by rw [slBoxRec_faces_length]; omega)]
      rw [e]; omega

end Record

end SymPlGH.Paper.Section14Record
