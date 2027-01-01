module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCovered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafReadouts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafGrowth
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxKeys
public import SymPlGH.Paper.Section14RecordMoveShadedPipeHyps
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxEnds

/-!
# What the pipeline of the shaded doubled leaf reads of the record (Lemma 14.22, proof of Lemma 14.23)

The nodes that the operation of the shaded doubled leaf reads lie on the program of the normal forms: the items of
the face `W` and of the stretches (`Record.sl_W_item_lt`, `Record.sl_stretch_item_lt`), the nodes of the crossings
that the normal forms remove (`Record.sl_stubs_lt`), and the contours of the closed trees of the leaf and of the hub
(`Record.sl_tu₀_contour_lt`, `Record.sl_th₀_contour_lt`). The content of a face with its stored form starts the
pipeline covered (`sl_covOK_start`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem Record.slTh₀_side_false (r : Record) (d : ℕ) (h : r.graph.slSide d = false) (hf : r.graph.slFinal d = true) :
    r.slTh₀ d = r.slTy d := by
  have hc : r.graph.slClosedY d = true := by unfold DartCode.slClosedY; rw [h]; simp [hf]
  simp [Record.slTh₀, Record.slTy, h, hc]; rfl

theorem Record.slTh₀_side_true (r : Record) (d : ℕ) (h : r.graph.slSide d = true) (hf : r.graph.slFinal d = true) :
    r.slTh₀ d = r.slTx d := by
  have hc : r.graph.slClosedX d = true := by unfold DartCode.slClosedX; rw [h]; simp [hf]
  simp [Record.slTh₀, Record.slTx, h, hc]; rfl

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- The program of the normal forms extends the program of the record. -/
theorem Record.sl_program_le : r.program.length ≤ (r.slProgram d).length := by
  obtain ⟨m, hm⟩ := Record.slProgram_extends hI d
  rw [hm, List.length_append]; omega

/-- The program of the normal forms extends the program before the normal form at `x`. -/
theorem Record.sl_sLL_le : (r.sbParts d).sLL.2.length ≤ (r.slProgram d).length := by
  obtain ⟨m, hm⟩ := (Record.sl_norm_x hI d shadedKit₀ false).grow
  obtain ⟨m', hm'⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
  show _ ≤ (r.slParts d).ny.2.1.1.length
  rw [hm', hm]; simp only [List.length_append]; omega

/-- The tree at `x` before its normal form lies below the program of the normal forms. -/
theorem Record.sl_slTx_below : (r.slTx d).NodesBelow (r.slProgram d).length :=
  RTree.nodesBelow_le (Record.sl_sLL_le hI d) _ (Record.sl_pre_x hI d).1

/-- The tree at `y` before its normal form lies below the program of the normal forms. -/
theorem Record.sl_slTy_below : (r.slTy d).NodesBelow (r.slProgram d).length := by
  obtain ⟨m', hm'⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
  refine RTree.nodesBelow_le ?_ _ (Record.sl_pre_y hI d).1
  show _ ≤ (r.slParts d).ny.2.1.1.length
  rw [hm']; simp

/-- **The nodes of the crossings that the normal forms remove lie on the program of the normal forms.** -/
theorem Record.sl_stubs_lt : ∀ x ∈ r.slStubs d, x.2.1 < (r.slProgram d).length := by
  intro x hx
  rw [sl_stubs_eq] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact RTree.deadCross_node _ (Record.sl_slTx_below hI d) x hx
  · exact RTree.deadCross_node _ (Record.sl_slTy_below hI d) x hx

/-- **The contour of the closed tree of the leaf lies on the program of the normal forms.** -/
theorem Record.sl_tu₀_contour_lt : ∀ x ∈ (r.slTu₀ d).contour, x.1 < (r.slProgram d).length := by
  cases hs : r.graph.slSide d
  · rw [Record.slTu₀_side_false r d hs]; exact RTree.contour_below _ (Record.sl_slTx_below hI d)
  · rw [Record.slTu₀_side_true r d hs]; exact RTree.contour_below _ (Record.sl_slTy_below hI d)

/-- **The contour of the closed tree of the hub in the final digon lies on the program of the normal forms.** -/
theorem Record.sl_th₀_contour_lt (hf : r.graph.slFinal d = true) :
    ∀ x ∈ (r.slTh₀ d).contour, x.1 < (r.slProgram d).length := by
  cases hs : r.graph.slSide d
  · rw [Record.slTh₀_side_false r d hs hf]; exact RTree.contour_below _ (Record.sl_slTy_below hI d)
  · rw [Record.slTh₀_side_true r d hs hf]; exact RTree.contour_below _ (Record.sl_slTx_below hI d)

/-- **The items of the face `W` lie on the program.** -/
theorem Record.sl_W_item_lt : ∀ it ∈ (r.slW d).2.1.flatten, it.node < r.program.length := by
  intro it hit
  unfold Record.slW at hit
  by_cases hi : Section14Record.faceOf r (r.graph.L d) < r.faces.length
  · rw [List.getD_eq_getElem _ _ hi] at hit
    exact Record.item_node_lt hI (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, hit⟩)
  · rw [List.getD_eq_default _ _ (by omega)] at hit; simp at hit

/-- **The items of a stretch lie on the program.** -/
theorem Record.sl_stretch_item_lt (e : ℕ) :
    ∀ it ∈ stretchItemsOf ((r.stretches.lookup e).getD []), it.node < r.program.length := by
  intro it hit
  obtain ⟨f, hf, hit⟩ := List.mem_flatMap.mp hit
  have ht := r.mem_trees_of_stretch_sl hf
  exact (RTree.mem_ritems f.2 (hI.treesBelow _ ht) it hit).2

/-- The entries of `W` listed to end at `L d` are those of `W`. -/
theorem Record.sl_En_item_lt : ∀ it ∈ (r.slEn d).flatten, it.node < r.program.length := by
  intro it hit
  apply Record.sl_W_item_lt hI d
  unfold Record.slEn endAt at hit
  exact (List.Perm.flatten (List.rotate_perm _ _)).subset hit

omit hI in
theorem mem_flatten_of_getD_sl {α : Type} {L : List (List α)} {j : ℕ} {x : α} (hx : x ∈ L.getD j []) :
    x ∈ L.flatten := by
  by_cases hlt : j < L.length
  · rw [List.getD_eq_getElem _ _ hlt] at hx
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem hlt, hx⟩
  · rw [List.getD_eq_default _ _ (by omega)] at hx; simp at hx

omit hI in
theorem mem_flatten_of_getLastD_sl {α : Type} {L : List (List α)} {x : α} (hx : x ∈ L.getLastD []) :
    x ∈ L.flatten := by
  rw [List.getLastD_eq_getLast?] at hx
  cases h : L.getLast? with
  | none => rw [h] at hx; simp at hx
  | some l => rw [h] at hx; exact List.mem_flatten.mpr ⟨l, List.mem_of_getLast? h, hx⟩

/-- **The items by which the content is rotated and the blocks of the closings lie on the program.** -/
theorem Record.sl_items_lt :
    ∀ it ∈ r.slY₀ d ++ r.slA d ++ r.slBs d ++ r.slSegU d ++ r.slSegR d ++
      ((r.slEn d).take ((r.slEn d).length - 2)).reverse.flatten, it.node < r.program.length := by
  intro it hit
  simp only [List.mem_append] at hit
  rcases hit with ((((h | h) | h) | h) | h) | h
  · apply Record.sl_W_item_lt hI d
    unfold Record.slY₀ at h
    have : it ∈ ((r.slW d).2.1.drop ((r.slW d).1.idxOf (r.graph.L d) + 1)).flatten := by simpa using h
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp this
    exact List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop hl, hx⟩
  · exact Record.sl_stretch_item_lt hI _ it h
  · exact Record.sl_stretch_item_lt hI _ it h
  · exact Record.sl_En_item_lt hI d it (mem_flatten_of_getLastD_sl (List.mem_of_mem_drop h))
  · exact Record.sl_En_item_lt hI d it (mem_flatten_of_getD_sl (List.mem_of_mem_drop h))
  · apply Record.sl_En_item_lt hI d
    have : it ∈ ((r.slEn d).take ((r.slEn d).length - 2)).flatten := by simpa using h
    rw [← List.take_append_drop ((r.slEn d).length - 2) (r.slEn d), List.flatten_append]
    exact List.mem_append_left _ this

/-- **The contour of the closed tree of the leaf without its removed crossings lies on the program of the normal
forms.** -/
theorem Record.sl_tu₀_clear_contour_lt : ∀ x ∈ (r.slTu₀ d).clearStubs.contour, x.1 < (r.slProgram d).length := by
  cases hs : r.graph.slSide d
  · rw [Record.slTu₀_side_false r d hs]
    exact RTree.contour_below _ (RTree.nodesBelow_clearStubs _ (Record.sl_slTx_below hI d))
  · rw [Record.slTu₀_side_true r d hs]
    exact RTree.contour_below _ (RTree.nodesBelow_clearStubs _ (Record.sl_slTy_below hI d))

/-- **The contour of the closed tree of the hub in the final digon without its removed crossings lies on the program
of the normal forms.** -/
theorem Record.sl_th₀_clear_contour_lt (hf : r.graph.slFinal d = true) :
    ∀ x ∈ (r.slTh₀ d).clearStubs.contour, x.1 < (r.slProgram d).length := by
  cases hs : r.graph.slSide d
  · rw [Record.slTh₀_side_false r d hs hf]
    exact RTree.contour_below _ (RTree.nodesBelow_clearStubs _ (Record.sl_slTy_below hI d))
  · rw [Record.slTh₀_side_true r d hs hf]
    exact RTree.contour_below _ (RTree.nodesBelow_clearStubs _ (Record.sl_slTx_below hI d))

omit hI in
theorem mem_dualList_sl {l : List (ℕ × Bool)} {x : ℕ × Bool} (h : x ∈ dualList l) : ∃ y ∈ l, x.1 = y.1 := by
  unfold dualList at h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  exact ⟨y, List.mem_reverse.mp hy, rfl⟩

end SymPlGH.Paper.Section14Record
