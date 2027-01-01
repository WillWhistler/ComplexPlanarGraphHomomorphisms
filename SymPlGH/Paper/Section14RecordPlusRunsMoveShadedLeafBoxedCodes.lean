module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxCodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedAbsent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxNames
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedSteps

/-!
# The runs of the shaded doubled leaf: the codes of the markers along the box (proof of Lemma 14.23)

In the record with the closed tree of the leaf as one tree (`Record.slTreeRec`), the nodes below the contents of the
faces are nodes written before the box or the cups of `W` (`Record.slTreeRec_below_sep`): the old contents and the
rotated content of `W` lie before the box, and the cups refer to each other and to the rotated content. So the fixed
tensor and the detached tree of the box lie below no content, and the closed tree of the leaf put into the box keeps
markers of distinct codes (`Record.slTreeBoxed_codes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The nodes below a node of a set closed under the references of the expressions are in the set.** -/
theorem below_closed_of (r : Record) (G : ℕ → Prop) (hG : ∀ x, G x → ∀ y ∈ (r.exprs.getD x (.cup 0)).refs, G y) :
    ∀ (f w : ℕ), G w → ∀ j ∈ r.below f w, G j
  | 0, _, _, j, hj => by simp [Record.below] at hj
  | f + 1, w, hw, j, hj => by
      have hb : r.below (f + 1) w = w :: ((r.exprs.getD w (.cup 0)).refs).flatMap (r.below f) := rfl
      rw [hb, List.mem_cons, List.mem_flatMap] at hj
      rcases hj with rfl | ⟨k, hk, hjk⟩
      · exact hw
      · exact below_closed_of r G hG f k (hG w hw k hk) j hjk

/-- **The cups of the pieces of a string refer to the content or to the cups before them.** -/
theorem slNestCups_refs_mem (ws : WordProgram) : ∀ (ps : List ℕ) (n c pos : ℕ) (j : ℕ)
    (h : j < (slNestCups ws ps n c pos).length), ∀ c' ∈ ((slNestCups ws ps n c pos)[j]).refs,
      c' = c ∨ (n ≤ c' ∧ c' < n + j)
  | [], _, _, _, j, h => by simp [slNestCups] at h
  | p :: ps, n, c, pos, 0, _ => by
    intro c' hc'; simp [slNestCups, ENode.refs] at hc'; exact .inl hc'
  | p :: ps, n, c, pos, j + 1, h => by
    intro c' hc'
    simp only [slNestCups, List.getElem_cons_succ] at hc'
    rcases slNestCups_refs_mem ws ps (n + 1) n (pos + (ws.word p).length) j
      (by simpa [slNestCups] using h) c' hc' with h' | h'
    · exact .inr ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩

/-- The expressions after a list with the cups of pieces refer to the content or to the cups. -/
theorem refs_append_nest (es : List ENode) (ws : WordProgram) (ps : List ℕ) (c pos : ℕ) (x : ℕ)
    (hx : es.length ≤ x) : ∀ y ∈ ((es ++ slNestCups ws ps es.length c pos).getD x (.cup 0)).refs,
      y = c ∨ es.length ≤ y := by
  intro y hy
  by_cases hl : x < (es ++ slNestCups ws ps es.length c pos).length
  · rw [List.getD_eq_getElem _ _ hl, List.getElem_append_right (by omega)] at hy
    rcases slNestCups_refs_mem ws ps es.length c pos (x - es.length)
      (by simp [length_slNestCups] at hl ⊢; omega) y hy with h | h
    · exact .inl h
    · exact .inr h.1
  · rw [List.getD_eq_default _ _ (by omega)] at hy
    simp [ENode.refs] at hy

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The expressions of the cups after `R` refer to the rotated content of `W` or to cups.** -/
theorem slCupExprs_refs_late (r R : Record) (d : ℕ) (x : ℕ) (hx : R.exprs.length ≤ x) :
    ∀ y ∈ ((r.slCupExprs ops R d).1.getD x (.cup 0)).refs, y = (r.slRf₂ ops d).2.node ∨ R.exprs.length ≤ y := by
  intro y hy
  set es₁ := R.exprs ++ slNestCups R.program (r.sbIPieces d) R.exprs.length (r.slRf₂ ops d).2.node (r.slPosI R d)
    with hes₁
  set c₁ := (slCupWrite R.program (r.sbIPieces d) (r.slPosI R d) (R.exprs, (r.slRf₂ ops d).2.node)).2 with hc₁
  have hc₁' : c₁ = (r.slRf₂ ops d).2.node ∨ R.exprs.length ≤ c₁ := by
    simp only [hc₁, slCupWrite]
    split
    · exact .inl rfl
    · rename_i hne
      have := List.length_pos_of_ne_nil hne; exact .inr (by omega)
  have he : (r.slCupExprs ops R d).1 = es₁ ++ slNestCups R.program (r.sbLeftPieces d) es₁.length c₁ (r.slPosL R d) := rfl
  rw [he] at hy
  by_cases h1 : es₁.length ≤ x
  · rcases refs_append_nest es₁ R.program _ c₁ _ x h1 y hy with h | h
    · rw [h]; exact hc₁'
    · exact .inr (le_trans (by simp [hes₁]) h)
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)] at hy
    have hy' : y ∈ (es₁.getD x (.cup 0)).refs := by rw [List.getD_eq_getElem _ _ (by omega)]; exact hy
    rcases refs_append_nest R.exprs R.program _ _ _ x hx y hy' with h | h
    · exact .inl h
    · exact .inr h

/-- **The nodes below the contents of the faces of the record with the closed tree of the leaf as one tree are nodes
written before the box or cups of `W`.** -/
theorem slTreeRec_below_sep {r R : Record} {d N : ℕ} (hI : RunInv K r) (hWE : SLWEnds r d)
    (hR : (r.slBoxR ops scale d N).1.Extends R) (hEB : R.ExprsBackward) :
    ∀ f, f < (r.slTreeRec ops R d).faces.length → ∀ j ∈ (r.slTreeRec ops R d).below
      ((r.slTreeRec ops R d).exprs.length + 1) (Record.faceContent (r.slTreeRec ops R d) f),
      j < (r.slRf₂ ops d).1.exprs.length ∨ R.exprs.length ≤ j := by
  set T := r.slTreeRec ops R d with hT
  set n := (r.slRf₂ ops d).1.exprs.length with hn
  have hc2 : (r.slRf₂ ops d).2.node < R.exprs.length :=
    lt_of_lt_of_le (slRf₂_node_lt ops hI hWE) (slExt_trans (slBoxR_ext_rf₂ ops scale r d N) hR).length_le
  have hback : T.ExprsBackward := fun i h c hc => slCupExprs_backward ops hEB hc2 i h c hc
  have hTe : T.exprs = (r.slCupExprs ops R d).1 := rfl
  have hc2n : (r.slRf₂ ops d).2.node < n := slRf₂_node_lt ops hI hWE
  have hG : ∀ x, (x < n ∨ R.exprs.length ≤ x) → ∀ y ∈ (T.exprs.getD x (.cup 0)).refs,
      y < n ∨ R.exprs.length ≤ y := by
    intro x hx y hy
    rcases hx with hx | hx
    · by_cases hxl : x < T.exprs.length
      · have := hback x hxl y (by rw [List.getD_eq_getElem _ _ hxl] at hy; exact hy)
        exact .inl (by omega)
      · rw [List.getD_eq_default _ _ (by omega)] at hy; simp [ENode.refs] at hy
    · rw [hTe] at hy
      rcases slCupExprs_refs_late ops r R d x hx y hy with h | h
      · exact .inl (by rw [h]; exact hc2n)
      · exact .inr h
  intro f hf j hj
  refine below_closed_of T (fun j => j < n ∨ R.exprs.length ≤ j) hG _ _ ?_ j hj
  have hfl : f < r.faces.length := by
    have : T.faces.length = r.faces.length := slPreBox_faces_length ops r R d
    omega
  by_cases hfW : f = Section14Record.faceOf r (r.graph.L d)
  · subst hfW
    have hcw : Record.faceContent T (Section14Record.faceOf r (r.graph.L d)) = (r.slCupExprs ops R d).2 :=
      slPreBox_content_W ops r R d hWE.W_lt
    rw [hcw]
    simp only [slCupExprs, slCupWrite]
    split
    · split
      · exact .inl hc2n
      · rename_i hne
        have := List.length_pos_of_ne_nil hne; exact .inr (by first | omega | (simp; omega))
    · rename_i hne
      have := List.length_pos_of_ne_nil hne; exact .inr (by first | omega | (simp [length_slNestCups]; omega))
  · have hcf : Record.faceContent T f = Record.faceContent r f := by
      unfold Record.faceContent
      rw [show T.faces.getD f ([], [], 0) = (r.slPreBox ops R d).faces.getD f ([], [], 0) from rfl,
        slPreBox_getD_O ops r R d hfW]
      exact Record.slRrE_faceContent f
    rw [hcf]
    exact .inl (faceContent_r_lt ops hI d hfl)

/-- **The box of the leaf writes four expressions after the rotated content of `W`**, kept by `R`. -/
theorem slCoarse_four_le {r R : Record} {d N : ℕ} (hR : (r.slBoxR ops scale d N).1.Extends R) :
    (r.slRf₂ ops d).1.exprs.length + 4 ≤ R.exprs.length := by
  have hb : (slBoxOf ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1).1.exprs.length =
      (r.slRf₂ ops d).1.exprs.length + 4 := by
    unfold slBoxOf
    split <;> simp [slUnitBox, slBoxStep, Record.pushExprs]
  have hext : (slBoxOf ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1).1.Extends R :=
    slExt_trans (slExt_trans (slRegroup_ext _ _) (slCupChain_ext _ _ _))
      (slExt_trans (slCoarse_ext_boxR ops scale r d N) hR)
  have := hext.length_le
  omega

variable {Pd : PlusData} {Cat : PlusCatalogue Pd}

/-- **The closed tree of the leaf put into the box keeps markers of distinct codes** (the hypothesis `codes` of
`Record.slTreeBoxed_links`), given the facts of the box that `coarseBox_treeBoxed_inputs` asks at the record with the
closed tree of the leaf as one tree. -/
theorem slTreeBoxed_codes (htr : Cat.TransColour) {r R : Record} {d N : ℕ} (hI : RunInv K r) (hWE : SLWEnds r d)
    (hR : (r.slBoxR ops scale d N).1.Extends R) (hEB : R.ExprsBackward) (hcov : Record.Covered Cat K R)
    (hRL : ∃ more, R.program = (r.sbParts d).sL.2 ++ more)
    (hnodes : ∀ x ∈ (r.slTu₀ d).contour, x.1 < (r.slRf₂ ops d).1.program.length)
    (hk : (r.slTu₀ d).keys.Nodup)
    (hmine : (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTu₀ d).keys)) = (r.slTu₀ d).deadCross)
    (hT : (r.slTreeRec ops R d).WellTyped K)
    (hsome : ∀ j, j < (r.slTreeRec ops R d).exprs.length →
      ∃ x, Record.plusAt Cat (Cat.legTag (r.slTreeRec ops R d).program) K (r.slTreeRec ops R d) j = some x)
    (hbox : (r.slLeafTree d).isEmptyEquality = false →
      (r.slTu₀ d).clearStubs.contour ≠ [] ∧
      (∀ c, Cat.colourLetter (Cat.side (K.wire N)) c ∈ Cat.letters) ∧
      TreeOK Cat (r.slTreeRec ops R d).program (Cat.side (K.wire N)) (r.slLeafTree d) ∧
      WidthOK Cat (r.slTreeRec ops R d).program (r.slLeafTree d)) :
    PlusRunInvW Cat K (r.slTreeRec ops R d) → ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K
        (r.slTreeBoxed ops scale R d N) (Record.faceContent (r.slTreeBoxed ops scale R d N) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (r.slTreeBoxed ops scale R d N)
        (Record.faceContent (r.slTreeBoxed ops scale R d N) f')) →
      f < (r.slTreeBoxed ops scale R d N).faces.length → f' < (r.slTreeBoxed ops scale R d N).faces.length →
      e.2.1 = e'.2.1 → f = f' ∧ e = e' := by
  intro hW
  set T := r.slTreeRec ops R d with hTd
  set n := (r.slRf₂ ops d).1.exprs.length with hn
  have hext : (r.slCoarse ops scale d N).1.Extends T :=
    ext_cupRec ops scale (slCoarse_ext_boxR ops scale r d N) hR rfl rfl
  have hcovT : Record.Covered Cat K T := slCupExprs_covered ops hI hcov hRL
  have h4 := slCoarse_four_le ops scale hR
  have hTl : T.exprs.length = (r.slCupExprs ops R d).1.length := rfl
  obtain ⟨es, hes⟩ := slCupExprs_prefix ops r R d
  have hRT : R.exprs.length ≤ T.exprs.length := by rw [hTl, hes]; simp
  have hsep := slTreeRec_below_sep ops scale hI hWE hR hEB
  -- the codes of the box
  have hcodes : (codesAt (Record.nodeTagged Cat K T (r.slCoarse ops scale d N).2.node) 0).Nodup ∧
      ∀ x ∈ codesAt (Record.nodeTagged Cat K T (r.slCoarse ops scale d N).2.node) 0,
        (legOfCode x).1 = n ∨ (legOfCode x).1 = n + 1 := by
    cases hl : (r.slLeafTree d).isEmptyEquality
    · obtain ⟨hne, hcol, hok, hw⟩ := hbox hl
      have hext' := hext
      rw [slCoarse_eq ops scale r d N hl] at hext' ⊢
      exact coarseBox_codes ops scale _ _ _ N _ _ hne hnodes hk hmine hext' hT hsome hcol hok hw
    · have hext' := hext
      rw [slCoarse_eq_unit ops scale r d N hl] at hext' ⊢
      rw [unitCoarse_codes ops _ _ _ hnodes hk hmine hext' hT hsome]
      exact ⟨List.nodup_nil, fun x hx => by simp at hx⟩
  show ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (T.treeBoxed (r.slTuIdx d) (r.slTu₀ d) (r.slBoxKf ops R d)
        (r.slCoarse ops scale d N).2.node) (Record.faceContent (T.treeBoxed (r.slTuIdx d) (r.slTu₀ d)
          (r.slBoxKf ops R d) (r.slCoarse ops scale d N).2.node) f)) → _
  refine Record.treeBoxed_codes_of_nodes htr hcovT hW (fun j => j = n ∨ j = n + 1) hcodes.1 hcodes.2 ?_
  rintro f hf j (rfl | rfl) hj
  · rcases hsep f hf _ hj with h | h <;> omega
  · rcases hsep f hf _ hj with h | h <;> omega

end Record

end SymPlGH.Paper.Section14Record
