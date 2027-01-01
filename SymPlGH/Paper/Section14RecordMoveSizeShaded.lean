module

public import SymPlGH.Paper.Section14RecordMoveSizeShadedTrees
public import SymPlGH.Paper.Section14RecordMoveSizeShadedPipe
public import SymPlGH.Paper.Section14RecordMoveShadedSpec
public import SymPlGH.Paper.Section14RecordProgramOpsM2SizePos

/-!
# The shaded bigon keeps the records small (proof of Lemma 14.23)

The dart code after the shaded bigon (`ubCode`, a restriction of the dart code) has five lists of one entry for each
dart, its entries and names at most those of the record (`restrict_width`, `ubCode_entries_le`). The faces are those
of the record but one (`sb_faces_length_le`), the merged content writes no forms (`sbPipe_grows`), the trees are those
of `sb_trees_payload`, and the contours of the cups and the reading of the merged face have at most `100 (T + I + 1)`
items for `T` nodes of trees and `I` items of the readings (`sb_counts`). So the shaded bigon keeps the records small
(`sbF_size`) with the constant `4000 + 400 (arity + Wb) + Wb`, when `Wb` bounds the wires, the scalars and the
labels of the kit, the listed letters and the bank wires.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The dart code -/

theorem restrict_width (c : DartCode) (keep : ℕ → Bool) (L R : ℕ → ℕ) :
    (c.restrict keep L R).width = 5 * (c.restrict keep L R).count := by
  simp [DartCode.restrict, DartCode.width]
  omega

theorem firstKept_le {L : ℕ → ℕ} {Y : ℕ} (hL : ∀ i, L i ≤ Y) (keep : ℕ → Bool) :
    ∀ fuel i, firstKept keep L fuel i ≤ Y
  | 0, i => hL i
  | fuel + 1, i => by
      simp only [firstKept]
      split
      · exact hL i
      · exact firstKept_le hL keep fuel _

theorem ubCode_entries_le {Y : ℕ} {r : Record} (hY : r.Old Y) (d : ℕ) :
    (ubCode r.graph d).count ≤ Y ∧ (∀ x ∈ (ubCode r.graph d).left, x ≤ Y) ∧
      (∀ x ∈ (ubCode r.graph d).right, x ≤ Y) ∧ ∀ x ∈ (ubCode r.graph d).cornerNames, x ≤ Y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hY.count
    simp only [ubCode, DartCode.restrict]
    exact (List.length_filter_le _ _).trans (by simpa using this)
  · intro x hx
    simp only [ubCode, DartCode.restrict, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact (rankBelow_le _ _).trans (firstKept_le hY.L_le _ _ _)
  · intro x hx
    simp only [ubCode, DartCode.restrict, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact (rankBelow_le _ _).trans (hY.R_le _)
  · intro x hx
    simp only [ubCode, DartCode.restrict, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact hY.name_le _

/-! ## Counts -/

theorem sum_lengths_rotate {α : Type} (l : List (List α)) (k : ℕ) :
    ((l.rotate k).map List.length).sum = (l.map List.length).sum :=
  ((List.rotate_perm l k).map List.length).sum_eq

theorem headD_length_le {α : Type} (l : List (List α)) : (l.headD []).length ≤ (l.map List.length).sum := by
  cases l <;> simp

theorem getLastD_length_le {α : Type} (l : List (List α)) : (l.getLastD []).length ≤ (l.map List.length).sum := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · simp
  · simp

theorem drop_dropLast_sum_le {α : Type} (l : List (List α)) :
    (((l.drop 1).dropLast).map List.length).sum ≤ (l.map List.length).sum := by
  have h₁ : (((l.drop 1).dropLast).map List.length).sum ≤ ((l.drop 1).map List.length).sum :=
    (List.dropLast_sublist _).map _ |>.sum_le_sum (fun _ _ => Nat.zero_le _)
  have h₂ : ((l.drop 1).map List.length).sum ≤ (l.map List.length).sum :=
    (List.drop_sublist _ _).map _ |>.sum_le_sum (fun _ _ => Nat.zero_le _)
  omega

theorem face_flatten_le_items (r : Record) (i : ℕ) :
    ((r.faces.getD i ([], [], 0)).2.1.map List.length).sum ≤ r.items := by
  by_cases h : i < r.faces.length
  · rw [List.getD_eq_getElem _ _ h]
    unfold Record.items
    have := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten.length) (List.getElem_mem h))
    simp only [List.length_flatten] at this ⊢
    exact this
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

theorem endAt_sum (ws : WordProgram) (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) :
    ((endAt ws f i).2.1.map List.length).sum = (f.2.1.map List.length).sum := by
  simp only [endAt]
  exact sum_lengths_rotate _ _

theorem stretchContour_length_le_nodes (fs : List (Bool × RTree)) :
    (stretchContour fs).length ≤ 2 * (fs.map fun f => f.2.nodes).sum := by
  induction fs with
  | nil => simp [stretchContour]
  | cons f fs ih =>
      have h := ritems_length_le f.2
      have e := RTree.contour_length f.2
      have e' := RTree.ritems_length f.2
      simp only [stretchContour, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
      omega

variable {K : RecordKit} {r : Record} {Y : ℕ}

theorem sb_reading_length (d : ℕ) :
    (r.sbReading₀ d).length ≤ 6 * r.items + 16 * r.treeNodes + 6 := by
  have g₁ := endAt_sum r.program (r.sbF₁ d) (r.graph.sbQ d)
  have g₂ := endAt_sum r.program (r.sbF₂ d) (r.graph.sbP d)
  have f₁ := face_flatten_le_items r (faceOf r (r.graph.sbQ d))
  have f₂ := face_flatten_le_items r (faceOf r (r.graph.sbP d))
  have x₁ := ritems_length_le (r.sbParts d).xg
  have y₁ := ritems_length_le (r.sbParts d).yg
  have xn := xgR_nodes_le (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  have yn := ygR_nodes_le ((r.sbParts d).J ++ (r.sbParts d).I)
    ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1
  have hJI := sb_JI_nodes (r := r) d
  have hx : (r.sbParts d).xg.nodes ≤ 2 * r.treeNodes + 2 := by
    show (xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)).nodes ≤ _
    omega
  have hy : (r.sbParts d).yg.nodes ≤ 6 * r.treeNodes + 1 := by
    show (ygR ((r.sbParts d).J ++ (r.sbParts d).I)
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1).nodes ≤ _
    omega
  have hE₁ : (((r.sbG₁ d).2.1).map List.length).sum ≤ r.items := by
    show (((r.sbG₁ d).2.1).map List.length).sum ≤ _
    unfold Record.sbG₁; rw [g₁]; exact f₁
  have hE₂ : (((r.sbG₂ d).2.1).map List.length).sum ≤ r.items := by
    show (((r.sbG₂ d).2.1).map List.length).sum ≤ _
    unfold Record.sbG₂; rw [g₂]; exact f₂
  have h1 := headD_length_le ((r.sbG₁ d).2.1)
  have h2 := headD_length_le ((r.sbG₂ d).2.1)
  have h3 := getLastD_length_le ((r.sbG₁ d).2.1)
  have h4 := getLastD_length_le ((r.sbG₂ d).2.1)
  have h5 := drop_dropLast_sum_le ((r.sbG₁ d).2.1)
  have h6 := drop_dropLast_sum_le ((r.sbG₂ d).2.1)
  have hd₁ : ((((r.sbG₂ d).2.1).getLastD []).drop (stretchItemsOf (r.sbParts d).J).length).length ≤ (((r.sbG₂ d).2.1).getLastD []).length :=
    by simp
  have hd₂ : ((((r.sbG₁ d).2.1).getLastD []).drop (stretchItemsOf (r.sbParts d).I).length).length ≤ (((r.sbG₁ d).2.1).getLastD []).length :=
    by simp
  unfold Record.sbReading₀ Record.faceReading
  simp only [List.length_flatten, List.map_reverse, List.sum_reverse, List.map_map, List.map_append,
    List.map_cons, List.sum_append, List.sum_cons, Function.comp_def, List.length_map]
  unfold Record.sbE₁' Record.sbE₂'
  simp only [List.length_append]
  have e₀ : (fun x : List RItem => x.length) = List.length := rfl
  rw [e₀]
  omega

end SymPlGH.Paper.Section14Record
