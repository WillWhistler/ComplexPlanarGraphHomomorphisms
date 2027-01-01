module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBarePipe

/-!
# The reading of the bare merged face of the shaded bigon (proof of Lemma 14.23)

The reading of the merged face before the normal forms is, in order: the reading of the second face from the entry
after `P_x`, the items of the graft at `Q_y`, the reading of the first face from the entry of `Q_y` without the items
of `I`, the items of the graft at `P_x`, and the rest of the entry of `P_x` (`Record.sbReading₀_parts`).

When a content is rotated past no item, its part is the whole reading of its face (`Record.sbPart₁_eq`,
`Record.sbPart₂_eq`). A tree of a stretch with no items has no contour, so it writes no string; when the trees of the
left side write no string, the graft at `P_x` has no items (`Record.sb_xg_nil`); when the stretch `J` has no items and
`I` writes no string, the trees of the left side write no string (`Record.sb_sLL_none_bare`), and when moreover `I` has no
items the graft at `Q_y` has none (`Record.sb_yg_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit}

/-! ## Trees without items -/

theorem RTree.contour_nil_of_ritems {t : RTree} (h : t.ritems = []) : t.contour = [] := by
  have := RTree.contour_length t
  rw [h, List.length_nil] at this
  exact List.eq_nil_of_length_eq_zero this

theorem RTree.ritems_nil_of_contour {t : RTree} (h : t.contour = []) : t.ritems = [] := by
  have := RTree.contour_length t
  rw [h, List.length_nil] at this
  exact List.eq_nil_of_length_eq_zero this.symm

theorem pushAll_fst_none {ws : WordProgram} {l : List (ℕ × Bool)} : (pushAll ws l).1 = none ↔ l = [] := by
  cases l with
  | nil => simp [pushAll]
  | cons x xs => simp [pushAll]

/-- The trees of the left side with no contour write no string. -/
theorem leftNodes_none_of_contour : ∀ (fs : List (Bool × RTree)) (ws : WordProgram),
    (∀ f ∈ fs, f.1 = false → f.2.contour = []) → ∀ o ∈ (leftNodes ws fs).1, o = none
  | [], _, _ => by simp [leftNodes]
  | f :: fs, ws, h => by
    unfold leftNodes
    split
    · exact leftNodes_none_of_contour fs ws (fun g hg => h g (List.mem_cons_of_mem _ hg))
    · next h1 =>
      intro o ho
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact pushAll_fst_none.mpr (h f List.mem_cons_self (by simpa using h1))
      · exact leftNodes_none_of_contour fs _ (fun g hg => h g (List.mem_cons_of_mem _ hg)) o ho

/-- The trees of the left side that write no string have no contour. -/
theorem leftNodes_contour : ∀ (fs : List (Bool × RTree)) (ws : WordProgram),
    (∀ o ∈ (leftNodes ws fs).1, o = none) → ∀ f ∈ fs, f.1 = false → f.2.contour = []
  | [], _, _, f, hf, _ => by cases hf
  | g :: fs, ws, h, f, hf, hf1 => by
    unfold leftNodes at h
    split at h
    · next hg1 =>
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [hf1] at hg1; cases hg1
      · exact leftNodes_contour fs ws h f hf hf1
    · next hg1 =>
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pushAll_fst_none.mp (h _ List.mem_cons_self)
      · exact leftNodes_contour fs _ (fun o ho => h o (List.mem_cons_of_mem _ ho)) f hf hf1

theorem filterMap_id_nil {l : List (Option ℕ)} : l.filterMap id = [] ↔ ∀ o ∈ l, o = none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases a with
    | none => simp
    | some p => simp

/-- The graft at `Q_y` has no items when no tree of the stretches has items and no tree writes a string. -/
theorem ygR_ritems_nil : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (∀ f ∈ fs, f.2.ritems = []) → (∀ o ∈ nodes, o = none) → (ygR fs keys nodes).ritems = []
  | [], _, _, _, _ => rfl
  | f :: fs, keys, nodes, hf, hn => by
    unfold ygR
    split
    · simp only [RTree.ritems, RForest.ritems, List.append_nil, hf f List.mem_cons_self, List.nil_append]
      exact ygR_ritems_nil fs keys nodes (fun g hg => hf g (List.mem_cons_of_mem _ hg)) hn
    · have hh : nodes.headD none = none := by
        cases nodes with
        | nil => rfl
        | cons a l => exact hn a List.mem_cons_self
      rw [hh]
      exact ygR_ritems_nil fs keys.tail nodes.tail (fun g hg => hf g (List.mem_cons_of_mem _ hg))
        (fun o ho => hn o (List.mem_of_mem_tail ho))

/-! ## The parts of the reading -/

namespace Record

variable (r : Record) (d : ℕ)

/-- The entries of the first face. -/
abbrev sbE1 : List (List RItem) := (r.sbF₁ d).2.1
/-- The entries of the second face. -/
abbrev sbE2 : List (List RItem) := (r.sbF₂ d).2.1
/-- The place of `Q_y` in the first face. -/
abbrev sbJ1 : ℕ := (r.sbF₁ d).1.idxOf (r.graph.sbQ d)
/-- The place of `P_x` in the second face. -/
abbrev sbJ2 : ℕ := (r.sbF₂ d).1.idxOf (r.graph.sbP d)

/-- **The part of the second face in the merged reading.** -/
def sbPart₂ : List RItem :=
  ((r.sbE2 d).take (r.sbJ2 d)).reverse.flatten ++ ((r.sbE2 d).drop (r.sbJ2 d + 1)).reverse.flatten

/-- **The part of the first face in the merged reading.** -/
def sbPart₁ : List RItem :=
  ((r.sbE1 d).getD (r.sbJ1 d) []).drop (stretchItemsOf (r.sbParts d).I).length ++
    (((r.sbE1 d).take (r.sbJ1 d)).reverse.flatten ++ ((r.sbE1 d).drop (r.sbJ1 d + 1)).reverse.flatten)

variable {r d}

/-- **The merged reading before the normal forms by its parts.** -/
theorem sbReading₀_parts (hI : RunInv K r) (hFS : SBFaceShape r d) :
    r.sbReading₀ d = (r.sbPart₂ d).map (r.sbRR d) ++ ((r.sbParts d).yg.ritems.map (r.sbRR d) ++
      ((r.sbPart₁ d).map (r.sbRR d) ++ ((r.sbParts d).xg.ritems.map (r.sbRR d) ++ (r.sbRest₂ d).map (r.sbRR d)))) := by
  have h₁ : r.sbF₁ d ∈ r.faces := sbF₁_mem hFS
  have h₂ : r.sbF₂ d ∈ r.faces := sbF₂_mem hFS
  set E₁ := (r.sbF₁ d).2.1 with hE₁
  set E₂ := (r.sbF₂ d).2.1 with hE₂
  set i₁ := (r.sbF₁ d).1.idxOf (r.graph.sbQ d) with hi₁
  set i₂ := (r.sbF₂ d).1.idxOf (r.graph.sbP d) with hi₂
  have hl₁ := hI.facesNodup.2.2 _ h₁
  have hl₂ := hI.facesNodup.2.2 _ h₂
  have hlt₁ : i₁ < E₁.length := by rw [hE₁, hl₁]; exact List.idxOf_lt_length_of_mem hFS.q_mem
  have hlt₂ : i₂ < E₂.length := by rw [hE₂, hl₂]; exact List.idxOf_lt_length_of_mem hFS.p_mem
  obtain ⟨P₁, L₁⟩ := rotate_parts E₁ i₁ hlt₁ (by rw [hE₁, hl₁]; exact hFS.len₁)
  obtain ⟨P₂, L₂⟩ := rotate_parts E₂ i₂ hlt₂ (by rw [hE₂, hl₂]; exact hFS.len₂)
  have hG₁ : (r.sbG₁ d).2.1 = E₁.rotate (i₁ + 1) := rfl
  have hG₂ : (r.sbG₂ d).2.1 = E₂.rotate (i₂ + 1) := rfl
  have e₀ : r.sbReading₀ d =
      (((r.sbG₂ d).2.1.drop 1).dropLast.reverse.flatten ++ (r.sbG₂ d).2.1.headD []).map (r.sbRR d) ++
      ((r.sbParts d).yg.ritems.map (r.sbRR d) ++
      ((((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length ++
        (((r.sbG₁ d).2.1.drop 1).dropLast.reverse.flatten ++ (r.sbG₁ d).2.1.headD [])).map (r.sbRR d) ++
      ((r.sbParts d).xg.ritems.map (r.sbRR d) ++
      (((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length).map (r.sbRR d)))) := by
    simp [Record.sbReading₀, Record.faceReading, Record.sbE₁', Record.sbE₂', List.map_reverse, List.reverse_append,
      List.flatten_append, List.map_flatten, List.map_append, List.append_assoc]
  rw [hG₁, hG₂, P₁, P₂, L₁, L₂] at e₀
  rw [e₀]
  rfl

theorem reverse_flatten_getD_split {α : Type} (E : List (List α)) {i : ℕ} (hi : i < E.length) :
    E.reverse.flatten = (E.drop (i + 1)).reverse.flatten ++ (E.getD i [] ++ (E.take i).reverse.flatten) := by
  rw [List.getD_eq_getElem _ _ hi, _root_.SymPlGH.Paper.Section14Record.reverse_flatten_split E i hi,
    List.append_assoc]

/-- **The second content rotated past no item**: its part of the merged reading is the reading of its face. -/
theorem sbPart₂_eq (hI : RunInv K r) (hFS : SBFaceShape r d) (h₂ : r.sbRot₂ d = []) (hr : r.sbRest₂ d = []) :
    r.sbPart₂ d = Record.faceReading (r.sbF₂ d) := by
  have hm := sbF₂_mem hFS
  have hl := hI.facesNodup.2.2 _ hm
  have hlt : r.sbJ2 d < (r.sbE2 d).length := by rw [hl]; exact List.idxOf_lt_length_of_mem hFS.p_mem
  unfold Record.sbRot₂ at h₂
  unfold Record.sbRest₂ at hr
  obtain ⟨hA, hB⟩ := List.append_eq_nil_iff.mp h₂
  have hE : (r.sbE2 d).getD (r.sbJ2 d) [] = [] := by
    rw [← List.take_append_drop (stretchItemsOf (r.sbParts d).J).length ((r.sbE2 d).getD (r.sbJ2 d) [])]
    rw [hB, hr]; rfl
  unfold Record.faceReading Record.sbPart₂
  rw [reverse_flatten_getD_split (r.sbE2 d) hlt]
  rw [hE, hA]
  simp

/-- **The first content rotated past no item**: its part of the merged reading is the reading of its face. -/
theorem sbPart₁_eq (hI : RunInv K r) (hFS : SBFaceShape r d) (h₁ : r.sbRot₁ d = []) :
    r.sbPart₁ d = Record.faceReading (r.sbF₁ d) := by
  have hm := sbF₁_mem hFS
  have hl := hI.facesNodup.2.2 _ hm
  have hlt : r.sbJ1 d < (r.sbE1 d).length := by rw [hl]; exact List.idxOf_lt_length_of_mem hFS.q_mem
  unfold Record.sbRot₁ at h₁
  obtain ⟨hA, hB⟩ := List.append_eq_nil_iff.mp h₁
  have hD : ((r.sbE1 d).getD (r.sbJ1 d) []).drop (stretchItemsOf (r.sbParts d).I).length =
      (r.sbE1 d).getD (r.sbJ1 d) [] := by
    rcases List.take_eq_nil_iff.mp hB with h0 | h0
    · rw [h0]; rfl
    · rw [h0]; simp
  unfold Record.faceReading Record.sbPart₁
  rw [reverse_flatten_getD_split (r.sbE1 d) hlt, hD, hA]
  simp

/-! ## The grafts -/

/-- **When the trees of the left side write no string, the graft at `P_x` has no items.** -/
theorem sb_xg_nil (hsI : (r.sbParts d).sI.1 = none) (hL : (r.sbParts d).sLL.1 = none) :
    (r.sbParts d).xg.ritems = [] := by
  rw [sbParts_xg, hsI]
  have hnone : ∀ o ∈ (r.sbParts d).sL.1, o = none := by
    rw [sbParts_sLL] at hL
    have h := pushAll_fst_none.mp hL
    rw [List.map_eq_nil_iff] at h
    exact filterMap_id_nil.mp h
  have hc := leftNodes_contour _ _ (by rw [← sbParts_sL]; exact hnone)
  simp only [xgR, RTree.ritems, RForest.ritems_ofListS_eq, List.flatMap_eq_nil_iff, List.mem_map, List.mem_filter]
  rintro t ⟨f, ⟨hf, hf1⟩, rfl⟩
  exact RTree.ritems_nil_of_contour (hc f hf (by simpa using hf1))

theorem sb_contour_I_nil (hsI : (r.sbParts d).sI.1 = none) : ∀ f ∈ (r.sbParts d).I, f.2.contour = [] := by
  rw [sbParts_sI] at hsI
  have h := pushAll_fst_none.mp hsI
  unfold stretchContour at h
  intro f hf
  exact List.flatMap_eq_nil_iff.mp h f hf

theorem sb_J_items (hI : RunInv K r) (hFS : SBFaceShape r d) (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    (h₂ : r.sbRot₂ d = []) : stretchItemsOf (r.sbParts d).J = [] := by
  have hp := SymPlGH.Paper.Section14Record.Record.sb_entry_starts hI (sbF₂_mem hFS) hFS.p_mem
  have hp' : stretchItemsOf (r.sbParts d).J <+: (r.sbE2 d).getD (r.sbJ2 d) [] := by
    have e : r.graph.right.getD (r.graph.sbP d) 0 = r.graph.sbE₂ d := hR₂
    rw [e] at hp; exact hp
  unfold Record.sbRot₂ at h₂
  obtain ⟨-, hB⟩ := List.append_eq_nil_iff.mp h₂
  obtain ⟨t, ht⟩ := hp'
  rw [← ht, List.take_left] at hB
  exact hB

theorem sb_I_items (hI : RunInv K r) (hFS : SBFaceShape r d) (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d)
    (h₁ : r.sbRot₁ d = []) : stretchItemsOf (r.sbParts d).I = [] := by
  have hp := SymPlGH.Paper.Section14Record.Record.sb_entry_starts hI (sbF₁_mem hFS) hFS.q_mem
  have hp' : stretchItemsOf (r.sbParts d).I <+: (r.sbE1 d).getD (r.sbJ1 d) [] := by
    have e : r.graph.right.getD (r.graph.sbQ d) 0 = r.graph.sbE₁ d := hR₁
    rw [e] at hp; exact hp
  unfold Record.sbRot₁ at h₁
  obtain ⟨-, hB⟩ := List.append_eq_nil_iff.mp h₁
  obtain ⟨t, ht⟩ := hp'
  rw [← ht, List.take_left] at hB
  exact hB

/-- **When `J` has no items and `I` writes no string, the trees of the left side write no string.** -/
theorem sb_sLL_none_bare (hJ : stretchItemsOf (r.sbParts d).J = []) (hsI : (r.sbParts d).sI.1 = none) :
    (r.sbParts d).sLL.1 = none := by
  have hc : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = false → f.2.contour = [] := by
    intro f hf _
    rcases List.mem_append.mp hf with hf | hf
    · exact RTree.contour_nil_of_ritems (List.flatMap_eq_nil_iff.mp hJ f hf)
    · exact sb_contour_I_nil hsI f hf
  rw [sbParts_sLL]
  refine pushAll_fst_none.mpr ?_
  rw [List.map_eq_nil_iff, filterMap_id_nil]
  rw [sbParts_sL]
  exact leftNodes_none_of_contour _ _ hc

/-- **When `J` and `I` have no items and `I` writes no string, the graft at `Q_y` has no items.** -/
theorem sb_yg_nil (hJ : stretchItemsOf (r.sbParts d).J = []) (hIi : stretchItemsOf (r.sbParts d).I = []) : (r.sbParts d).yg.ritems = [] := by
  have hr : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2.ritems = [] := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact List.flatMap_eq_nil_iff.mp hJ f hf
    · exact List.flatMap_eq_nil_iff.mp hIi f hf
  have hc : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = false → f.2.contour = [] :=
    fun f hf _ => RTree.contour_nil_of_ritems (hr f hf)
  rw [sbParts_yg]
  exact ygR_ritems_nil _ _ _ hr (by rw [sbParts_sL]; exact leftNodes_none_of_contour _ _ hc)

end Record

end SymPlGH.Paper.Section14Record
