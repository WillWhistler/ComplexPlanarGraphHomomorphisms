module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedGood
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeAbsentPrefix
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBareBox

/-!
# The runs of the shaded doubled leaf: no late node occurs in the contents along the box (proof of Lemma 14.23)

The records of the row after the closed tree of the leaf is put into the box (`Record.slUncupped`,
`Record.slRegrouped`) have the program of the record `R` after the move and its expressions with the cups of `W`
(`Record.slCupExprs`), which refer backwards (`Record.slCupExprs_backward`) and are covered when `R` is
(`Record.slCupExprs_covered`). Their contents are old contents, the rotated content of `W` and the box with its cups
(or the regrouped box), all nodes of the box with its cups (or of the regrouped box), which refers below its program.
So a node of the program written after the box occurs in no content (`Record.slUncupped_absent`,
`Record.slRegrouped_absent`). The trees with the fresh crossings of `V` lie on the program of the normal forms
(`Record.slUncupped_low`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The expressions of the cups -/

theorem slNestCups_refs (ws : WordProgram) : ∀ (ps : List ℕ) (n c pos : ℕ), c < n →
    ∀ (j : ℕ) (h : j < (slNestCups ws ps n c pos).length), ∀ c' ∈ ((slNestCups ws ps n c pos)[j]).refs, c' < n + j
  | [], _, _, _, _, j, h => by simp [slNestCups] at h
  | p :: ps, n, c, pos, hc, 0, _ => by
    intro c' hc'; simp [slNestCups, ENode.refs] at hc'; omega
  | p :: ps, n, c, pos, hc, j + 1, h => by
    intro c' hc'
    simp only [slNestCups, List.getElem_cons_succ] at hc'
    have := slNestCups_refs ws ps (n + 1) n (pos + (ws.word p).length) (by omega) j
      (by simpa [slNestCups] using h) c' hc'
    omega

theorem backward_append_nest {es : List ENode} (hB : ∀ (i : ℕ) (h : i < es.length), ∀ c ∈ (es[i]).refs, c < i)
    (ws : WordProgram) (ps : List ℕ) (c pos : ℕ) (hc : c < es.length) :
    ∀ (i : ℕ) (h : i < (es ++ slNestCups ws ps es.length c pos).length),
      ∀ c' ∈ ((es ++ slNestCups ws ps es.length c pos)[i]).refs, c' < i := by
  intro i h c' hc'
  by_cases hi : i < es.length
  · rw [List.getElem_append_left hi] at hc'; exact hB i hi c' hc'
  · rw [List.getElem_append_right (by omega)] at hc'
    have := slNestCups_refs ws ps es.length c pos hc (i - es.length)
      (by simp [length_slNestCups] at h ⊢; omega) c' hc'
    omega

theorem slNestCups_shape (ws : WordProgram) : ∀ (ps : List ℕ) (n c pos : ℕ), ∀ e ∈ slNestCups ws ps n c pos,
    ∃ p ∈ ps, ∃ a i, e = .placeCup p a i
  | [], _, _, _, e, he => by simp [slNestCups] at he
  | q :: ps, n, c, pos, e, he => by
    simp only [slNestCups, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨q, List.mem_cons_self, _, _, rfl⟩
    · obtain ⟨p, hp, a, i, rfl⟩ := slNestCups_shape ws ps (n + 1) n _ e he
      exact ⟨p, List.mem_cons_of_mem _ hp, a, i, rfl⟩

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The expressions of the cups refer backwards**, when those of `R` do and the content of `W` is one of them. -/
theorem slCupExprs_backward {r R : Record} {d : ℕ} (hB : R.ExprsBackward)
    (hc : (r.slRf₂ ops d).2.node < R.exprs.length) :
    ∀ (i : ℕ) (h : i < (r.slCupExprs ops R d).1.length), ∀ c ∈ ((r.slCupExprs ops R d).1[i]).refs, c < i := by
  have h₁ := backward_append_nest hB R.program (r.sbIPieces d) _ (r.slPosI R d) hc
  have hc₂ : (slCupWrite R.program (r.sbIPieces d) (r.slPosI R d) (R.exprs, (r.slRf₂ ops d).2.node)).2 <
      (R.exprs ++ slNestCups R.program (r.sbIPieces d) R.exprs.length (r.slRf₂ ops d).2.node (r.slPosI R d)).length := by
    simp only [slCupWrite, List.length_append, length_slNestCups]
    split
    · omega
    · rename_i hne
      have := List.length_pos_of_ne_nil hne; omega
  exact backward_append_nest h₁ R.program (r.sbLeftPieces d) _ (r.slPosL R d) hc₂

/-- The pieces of the strings of `I` and of the trees of the left side lie on the program after those strings. -/
theorem slPieces_lt {r : Record} (hI : RunInv K r) (d : ℕ) :
    ∀ p ∈ r.sbIPieces d ++ r.sbLeftPieces d, p < (r.sbParts d).sL.2.length := by
  obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨⟨m₂, hm₂⟩, -, -⟩ := Record.sb_sL_spec hI d
  have hIL : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sL.2.length := by rw [hm₂]; simp
  have hPI : r.program.length ≤ (r.sbParts d).sI.2.length := by rw [hmI]; simp
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨x, hx, hpx⟩ := pushAllPieces_src r.program _ p hp
    rcases hpx with rfl | ⟨hlt, -⟩
    · obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
      have := RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx; omega
    · have : p < (r.sbParts d).sI.2.length := hlt
      omega
  · obtain ⟨f, hf, -, x, hx, hpx⟩ := leftPieces_src _ _ p hp
    rcases hpx with rfl | ⟨hlt, -⟩
    · have := RTree.contour_below f.2 (Record.sb_JI_fine hI d f hf).1 x hx; omega
    · exact hlt

/-- **The expressions of the cups are covered**, when those of `R` are and `R` extends the strings of the trees of the
left side. -/
theorem slCupExprs_covered {Pd : PlusData} {Cat : PlusCatalogue Pd} {r R : Record} {d : ℕ} (hI : RunInv K r)
    (hcov : Record.Covered Cat K R) (hR : ∃ more, R.program = (r.sbParts d).sL.2 ++ more) :
    ∀ e ∈ (r.slCupExprs ops R d).1, Cat.NodeCovered R.program K e := by
  obtain ⟨m, hm⟩ := hR
  have hp := slPieces_lt hI d
  have hlt : ∀ p ∈ r.sbIPieces d ++ r.sbLeftPieces d, p < R.program.length := fun p h => by
    have := hp p h; rw [hm, List.length_append]; omega
  intro e he
  simp only [slCupExprs, slCupWrite, List.mem_append] at he
  rcases he with (he | he) | he
  · exact hcov e he
  · obtain ⟨p, hpm, a, i, rfl⟩ := slNestCups_shape _ _ _ _ _ e he
    exact hlt p (List.mem_append_left _ hpm)
  · obtain ⟨p, hpm, a, i, rfl⟩ := slNestCups_shape _ _ _ _ _ e he
    exact hlt p (List.mem_append_right _ hpm)

/-! ## The contents along the box -/

/-- The contents of a record whose faces are those before the box with the face `W` replaced and a box face
appended. -/
theorem faceContent_boxShape {r R T : Record} {d : ℕ} {a : List ℕ} {b : List (List RItem)} {cW : ℕ}
    {x : List ℕ} {y : List (List RItem)} {cB : ℕ}
    (hT : T.faces = (r.slPreBox ops R d).faces.set (Section14Record.faceOf r (r.graph.L d)) (a, b, cW) ++
      [(x, y, cB)]) (hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) (f : ℕ) :
    Record.faceContent T f = cW ∨ Record.faceContent T f = cB ∨
      (f < r.faces.length ∧ Record.faceContent T f = Record.faceContent r f) ∨ Record.faceContent T f = 0 := by
  have hl : (r.slPreBox ops R d).faces.length = r.faces.length := slPreBox_faces_length ops r R d
  unfold Record.faceContent
  rw [hT, List.getD_eq_getElem?_getD]
  by_cases hf : f < r.faces.length
  · rw [List.getElem?_append_left (by simp [hl, hf])]
    by_cases hfW : f = Section14Record.faceOf r (r.graph.L d)
    · subst hfW; left; rw [List.getElem?_set_self (by rw [hl]; exact hW)]; rfl
    · right; right; left
      refine ⟨hf, ?_⟩
      rw [List.getElem?_set_ne (Ne.symm hfW), ← List.getD_eq_getElem?_getD, slPreBox_getD_O ops r R d hfW]
      exact Record.slRrE_faceContent f
  · by_cases hfb : f = r.faces.length
    · subst hfb; right; left
      rw [List.getElem?_append_right (by simp [hl])]; simp [hl]
    · right; right; right
      rw [List.getElem?_eq_none (by simp [hl]; omega)]; rfl

/-- The contents of the faces of the record are nodes of the expressions of the rotated content of `W`. -/
theorem faceContent_r_lt {r : Record} (hI : RunInv K r) (d : ℕ) {f : ℕ} (hf : f < r.faces.length) :
    Record.faceContent r f < (r.slRf₂ ops d).1.exprs.length := by
  have hr : r.exprs.length ≤ (r.slRf₂ ops d).1.exprs.length := by
    have e : (r.slRf₀ d).1.exprs = r.exprs := rfl
    have := (slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _) :
      (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1).length_le
    rw [e] at this; exact this
  obtain ⟨its, hl, -⟩ := hI.contentItems _ (List.getElem_mem hf)
  have : Record.faceContent r f = r.faces[f].2.2 := by
    unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hf]
  rw [this]
  exact lt_of_lt_of_le (Record.exprLegs_lt hl) hr

/-- The box with its cups extends the rotated content of `W`. -/
theorem slCoarse_ext_rf₂ (r : Record) (d N : ℕ) : (r.slRf₂ ops d).1.Extends (r.slCoarse ops scale d N).1 :=
  slExt_trans (slBoxOf_ext ops scale _ _ _ _) (slExt_trans (slRegroup_ext _ _) (slCupChain_ext _ _ _))

theorem slCoarse_ext_boxR (r : Record) (d N : ℕ) : (r.slCoarse ops scale d N).1.Extends (r.slBoxR ops scale d N).1 := by
  rw [slBoxR_eq]; exact slRegroupOut_ext _ _ _

/-- A record with the program of `R` and the expressions of the cups extends a record that the box extends. -/
theorem ext_cupRec {r R S T : Record} {d N : ℕ} (hS : S.Extends (r.slBoxR ops scale d N).1)
    (hR : (r.slBoxR ops scale d N).1.Extends R) (hp : T.program = R.program)
    (he : T.exprs = (r.slCupExprs ops R d).1) : S.Extends T := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := slExt_trans hS hR
  obtain ⟨es, hes⟩ := slCupExprs_prefix ops r R d
  exact ⟨⟨m, by rw [hp, hm]⟩, ⟨n ++ es, by rw [he, hes, hn, List.append_assoc]⟩⟩

section Absent

variable {Pd : PlusData} {Cat : PlusCatalogue Pd}

/-- **No node written after the box with its cups occurs in a content of the record with the cups of `W`
absorbed.** -/
theorem slUncupped_absent (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    {r R : Record} {d N : ℕ} (hI : RunInv K r) (hWE : SLWEnds r d)
    (hR : (r.slBoxR ops scale d N).1.Extends R) (hEB : R.ExprsBackward) (hcov : Record.Covered Cat K R)
    (hRL : ∃ more, R.program = (r.sbParts d).sL.2 ++ more) :
    ∀ q, (r.slCoarse ops scale d N).1.program.length ≤ q → q < R.program.length →
      ∀ f < (r.slUncupped ops scale R d N).faces.length, ∀ B, ¬ OccAt (Cat.plusProgram R.program)
        (Record.tagF Cat K (r.slUncupped ops scale R d N) f) (Cat.flatAddr R.program q) B := by
  intro q hq hq' f _ B
  set T := r.slUncupped ops scale R d N with hTdef
  have hext : (r.slCoarse ops scale d N).1.Extends T :=
    ext_cupRec ops scale (slCoarse_ext_boxR ops scale r d N) hR rfl rfl
  have hc2 : (r.slRf₂ ops d).2.node < R.exprs.length :=
    lt_of_lt_of_le (slRf₂_node_lt ops hI hWE) (slExt_trans (slBoxR_ext_rf₂ ops scale r d N) hR).length_le
  have hback : T.ExprsBackward := fun i h c hc => slCupExprs_backward ops hEB hc2 i h c hc
  have hcovT : Record.Covered Cat K T := slCupExprs_covered ops hI hcov hRL
  have hcont : Record.faceContent T f < (r.slCoarse ops scale d N).1.exprs.length := by
    have hle := (slCoarse_ext_rf₂ ops scale r d N).length_le
    rcases faceContent_boxShape ops (T := T) rfl hWE.W_lt f with h | h | ⟨hf, h⟩ | h <;> rw [h]
    · exact lt_of_lt_of_le (slRf₂_node_lt ops hI hWE) hle
    · exact slCoarse_node_lt ops scale r d N
    · exact lt_of_lt_of_le (faceContent_r_lt ops hI d hf) hle
    · exact lt_of_le_of_lt (Nat.zero_le _) (slCoarse_node_lt ops scale r d N)
  exact (Record.absent_of_prefix hCat hNew hK (slCoarse_good ops scale hI d N).1 hext hback hcovT hcont hq hq').1 B

/-- **No node written after the regrouped box occurs in a content of the record with the box regrouped.** -/
theorem slRegrouped_absent (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    {r R : Record} {d N : ℕ} (hI : RunInv K r) (hWE : SLWEnds r d)
    (hR : (r.slBoxR ops scale d N).1.Extends R) (hEB : R.ExprsBackward) (hcov : Record.Covered Cat K R)
    (hRL : ∃ more, R.program = (r.sbParts d).sL.2 ++ more) :
    ∀ q, (r.slBoxR ops scale d N).1.program.length ≤ q → q < R.program.length →
      ∀ f < (r.slRegrouped ops scale R d N).faces.length, ∀ X, ¬ OccAt (Cat.plusProgram R.program)
        (Record.nodeTagged Cat K (r.slRegrouped ops scale R d N) (Record.faceContent (r.slRegrouped ops scale R d N) f))
        (Cat.flatAddr R.program q) X := by
  intro q hq hq' f _ X
  set T := r.slRegrouped ops scale R d N with hTdef
  have hext : (r.slBoxR ops scale d N).1.Extends T := ext_cupRec ops scale (Record.Extends.refl' _) hR rfl rfl
  have hc2 : (r.slRf₂ ops d).2.node < R.exprs.length :=
    lt_of_lt_of_le (slRf₂_node_lt ops hI hWE) (slExt_trans (slBoxR_ext_rf₂ ops scale r d N) hR).length_le
  have hback : T.ExprsBackward := fun i h c hc => slCupExprs_backward ops hEB hc2 i h c hc
  have hcovT : Record.Covered Cat K T := slCupExprs_covered ops hI hcov hRL
  have hcont : Record.faceContent T f < (r.slBoxR ops scale d N).1.exprs.length := by
    have hle := (slBoxR_ext_rf₂ ops scale r d N).length_le
    rcases faceContent_boxShape ops (T := T) rfl hWE.W_lt f with h | h | ⟨hf, h⟩ | h <;> rw [h]
    · exact lt_of_lt_of_le (slRf₂_node_lt ops hI hWE) hle
    · exact slRetBox_node_lt ops scale _ _ _ _ _ _ _ _
    · exact lt_of_lt_of_le (faceContent_r_lt ops hI d hf) hle
    · exact lt_of_le_of_lt (Nat.zero_le _) (slRetBox_node_lt ops scale _ _ _ _ _ _ _ _)
  exact (Record.absent_of_prefix hCat hNew hK (slBoxR_good ops scale hI d N) hext hback hcovT hcont hq hq').1 X

end Absent

/-- **The crossings and readout leaves of the record with the cups of `W` absorbed lie on the program of the normal
forms.** -/
theorem slUncupped_below {r : Record} (hI : RunInv K r) (d N : ℕ) (R : Record) :
    ∀ t ∈ (r.slUncupped ops scale R d N).trees, t.NodesBelow (r.slProgram d).length := by
  have hTR := slTreeRec_below ops hI d R
  have htu : (r.slTu₀ d).NodesBelow (r.slProgram d).length := by
    cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]; exact Record.sl_slTx_below hI d
    · rw [Record.slTu₀_side_true r d hs]; exact Record.sl_slTy_below hI d
  intro t ht
  simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨v, hv, rfl⟩ | ⟨s, hs, g, hg, rfl⟩
  · change v ∈ (r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, .equality .nil) ++ r.slMidTrees d ++
      (r.slTreeRec ops R d).freshTrees (r.slTu₀ d) (r.slBoxKf ops R d) (r.slNV₀ d) at hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
        · have hprog := Record.sl_program_le hI d
          unfold sbRrTrees at hv
          rcases List.mem_or_eq_of_mem_set hv with hv | rfl
          · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
            · exact RTree.nodesBelow_le hprog _ (hI.treesBelow v.2 (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)))
            · exact RTree.nodesBelow_le hprog _ (rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)).1
          · exact RTree.nodesBelow_le hprog _ (rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)).1
        · exact trivial
      · exact hTR _ (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_append_right _ hv, rfl⟩))
    · unfold freshTrees at hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      have hj' : j < (r.slTu₀ d).ritems.length := lt_of_lt_of_le (List.mem_range.mp hj) (slNV₀_le r d)
      refine ⟨?_, trivial⟩
      have hm : tItem (r.slTu₀ d) j ∈ (r.slTu₀ d).ritems := by
        unfold tItem; rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
      exact (RTree.mem_ritems _ htu _ hm).2
  · apply hTR
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨g, hg, rfl⟩⟩)

/-- **The crossings and readout leaves of the record with the cups of `W` absorbed lie below the program of the box
with its cups.** -/
theorem slUncupped_low {r : Record} (hI : RunInv K r) (d N : ℕ) (R : Record) :
    (∀ x ∈ Record.crossingItems (r.slUncupped ops scale R d N), x.2 < (r.slCoarse ops scale d N).1.program.length) ∧
      ∀ x ∈ Record.readoutItems (r.slUncupped ops scale R d N), x.2.1 < (r.slCoarse ops scale d N).1.program.length := by
  obtain ⟨-, ⟨mc, hmc⟩⟩ := slCoarse_good ops scale hI d N
  obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
  have hle : (r.slProgram d).length ≤ (r.slCoarse ops scale d N).1.program.length := by rw [hmc, hm₂]; simp
  have hb := fun t ht => RTree.nodesBelow_le hle _ (slUncupped_below ops scale hI d N R t ht)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · unfold Record.crossingItems at hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.crossKN_below t (hb t ht) x hx
  · unfold Record.readoutItems at hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.readKND_below t (hb t ht) x hx

end Record

end SymPlGH.Paper.Section14Record
