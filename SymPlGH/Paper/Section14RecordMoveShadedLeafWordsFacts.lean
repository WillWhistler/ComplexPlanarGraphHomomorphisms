module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsCloses
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWFacts

/-!
# The strings of `W` through the shaded doubled leaf, as the pipeline uses them (proof of Lemma 14.23, `Boxes`)

The block `S_u B` of `W` merges to the entries `V` of the closed tree of the leaf (`sl_blockCoarse`); the output list of
the box of the leaf reads the dual of the string of the rest of the contour of the closed tree of the leaf
(`Record.sl_cfineString`); and in the final digon the content left by the leaf merges to the entries of the hub's
closed tree (`sl_digonCoarse`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

theorem slCfine_eq (r : Record) (d : ℕ) : r.slCfine d =
    if r.graph.slSide d then
      stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1) ++
        dualList (stretchContour (r.slParts d).I)
    else stretchContour (r.slParts d).I ++
      dualList (stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1)) := rfl

/-- **The output list of the box of the leaf reads the dual of the string of the contour of the closed tree of the
leaf after the block `V`**, on nodes of the program of the normal forms. -/
theorem sl_cfineString {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) : r.SLCfineString d := by
  have hb : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ x ∈ f.2.contour, x.1 < (r.slProgram d).length := by
    intro f hf x hx
    obtain ⟨m, hm⟩ := sl_program_ext hI d
    have := sl_JI_contour_below hI d f hf x hx
    rw [hm]; simp; omega
  have hsc : ∀ fs : List (Bool × RTree), (∀ f ∈ fs, f ∈ (r.sbParts d).J ++ (r.sbParts d).I) →
      ∀ x ∈ stretchContour fs, x.1 < (r.slProgram d).length := by
    intro fs hfs x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact hb f (hfs f hf) x hx
  have hdl : ∀ l : List (ℕ × Bool), (∀ x ∈ l, x.1 < (r.slProgram d).length) →
      ∀ x ∈ dualList l, x.1 < (r.slProgram d).length := by
    intro l hl x hx
    unfold dualList at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hl y (List.mem_reverse.mp hy)
  have hL : ∀ f ∈ ((r.sbParts d).J ++ (r.sbParts d).I).filter (fun f => !f.1),
      f ∈ (r.sbParts d).J ++ (r.sbParts d).I := fun f hf => (List.mem_filter.mp hf).1
  have hIm : ∀ f ∈ (r.sbParts d).I, f ∈ (r.sbParts d).J ++ (r.sbParts d).I := fun f hf => List.mem_append_right _ hf
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [slCfine_eq] at hx
    split at hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hsc _ hL x hx
      · exact hdl _ (hsc _ hIm) x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hsc _ hIm x hx
      · exact hdl _ (hsc _ hL) x hx
  · have h := sl_drop_words hI d
    rw [h, slCfine_eq]
    by_cases hs : r.graph.slSide d = true
    · simp only [hs, ite_true]; rw [itemsString_append_sl, itemsString_dualList_sl]; rfl
    · simp only [hs, Bool.false_eq_true, ite_false]; rw [itemsString_append_sl, itemsString_dualList_sl]; rfl

end Record

section State

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D}

/-- **(S1) The block `S_u B` of `W`, item by item, merges to the entries `V` of the closed tree of the leaf.** -/
theorem sl_blockCoarse (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {c y : D} (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hb : st.C.faceColour y = true) (ha : Applies r .shadedLeaf (e y).val) {k : SLCase D}
    (h : SLCase.Valid Kt st c y k)
    (hK : readingLegs r.program nm (r.slSegU (e y).val) ++ readingLegs r.program nm (r.slBs (e y).val) =
      k.S₀.blK k.pl k.s)
    (hmem : ∀ it ∈ r.slSegU (e y).val, it ∈ r.allItems) : r.SLBlockCoarse (e y).val :=
  sl_block_coarse hd hu hrun hs move hb ha h hK hmem

/-- **(S5) In the final digon there is no rest, and the content left by the leaf merges to the entries of the hub's
closed tree.** -/
theorem sl_digonCoarse (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {c y : D} (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hb : st.C.faceColour y = true) (ha : Applies r .shadedLeaf (e y).val) {k : SLCase D}
    (h : SLCase.Valid Kt st c y k) (hfin : r.graph.slFinal (e y).val = true)
    (hrho : r.slRho (e y).val = [])
    (hK : readingLegs r.program nm (r.slSegR (e y).val) = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)))
    (hmem : ∀ it ∈ r.slSegR (e y).val, it ∈ r.allItems) : r.SLDigonCoarse (e y).val := by
  refine ⟨hrho, ?_⟩
  obtain ⟨hT, hseg⟩ := sl_segR_items hd hu hrun hs hb ha h hfin hK hmem
  obtain ⟨B, h₁, h₂⟩ := Record.sl_digon_coarse_of hrun (e y).val (sl_RL hd move) hT hseg
  refine ⟨B, ?_, h₂.symm⟩
  rw [← h₁, Record.slCfine_eq]

/-- **(S4) A face other than `W`, carried through the move, merges the strings of its reading.** -/
theorem sl_otherWords {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt₂ letters₂ bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)
    {r' : Record} (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    (hop : shadedLeafOpAt ops test scale r d = some r') : r.SLOtherWords r' d :=
  sl_other_words ops test scale hd hu hrun hs ha hfin hop

/-- **(S2, S2′, S3) The merged reading of `W` before the normal forms**, read by the passages of the merged reading on
the program of the normal forms: the content `ρ A C S_h` that the pipeline leaves merges to it, its items lie on the
program, the removed crossings of the hub close in turn on it, and without them it merges to the reading of the
merged face after the move. -/
theorem sl_mergedWords {Kt₁ : OpenKit} {letters₁ : List ℕ} {bank₁ : Bool → ℕ → Prop} {Gen₁ : NVal → Prop}
    (ops₁ : KitFormOps K Kt₁ letters₁ bank₁ Gen₁) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale₁ : ℕ → ℕ) {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank₂ : Bool → ℕ → Prop} {Gen₂ : NVal → Prop}
    (ops : KitFormOps K Kt₂ letters₂ bank₂ Gen₂) (scale : ℕ → ℕ) (N : ℕ) {r' : Record}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    (hop : shadedLeafOpAt ops₁ test scale₁ r d = some r') : r.SLMergedWords r' d ops scale N := by
  have hFS := slFaceShape_of_denotes hd hu hrun ha hfin
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hd
  have hdc : d < r.graph.count := ha.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hFS.RF, (hRR _ (hFc d hdc)).2]
  have hentry : ∀ l ∈ r.slEn d, ∀ x ∈ l, x ∈ r.allItems := by
    intro l hl x hx
    exact List.mem_flatMap.mpr ⟨_, hFS.W_mem, List.mem_flatten.mpr ⟨l, List.mem_rotate.mp hl, hx⟩⟩
  have hall : ∀ it ∈ r.slRho d ++ r.slSegR d, it ∈ r.allItems := by
    have h3 := Record.sl_en_length hrun d hFS
    intro it hit
    rcases List.mem_append.mp hit with h | h
    · unfold Record.slRho at h
      obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp h
      exact hentry l (List.mem_of_mem_take (List.mem_reverse.mp hl)) it hx
    · unfold Record.slSegR at h
      exact hentry _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _) it
        (List.mem_of_mem_drop h)
  refine ⟨r.slVf d, ?_, Record.sl_reading₀_nodes hrun d hFS hall, Record.sl_stubsH_lt hrun d,
    sl_closes_items ops₁ test scale₁ hd hu hrun hs ha hfin hop,
    sl_merged_face_coarse ops₁ test scale₁ ops scale N hd hu hrun hs ha hfin hop⟩
  obtain ⟨B, h₁, h₂⟩ := Record.sl_merged_fine hrun d hRL hFS hall
  refine ⟨B, ?_, h₂.symm⟩
  rw [← h₁, Record.slCfine_eq]

end State

end SymPlGH.Paper.Section14Record
