module

public import SymPlGH.Paper.Section14RecordNodesShadedLeafProg
public import SymPlGH.Paper.Section14RecordNodesShadedBigon
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxTreeFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRecord
public import SymPlGH.Paper.Section14RecordMoveWLPDenotesHub

/-!
# The items of the shaded doubled leaf that its strings are written for (Lemma 14.39 (b))

In the record before the box (`Record.slPreBox`) the face `W` reads the trees of the left side together, and the sides
of the crossing by the string of `I`; so the contour of every interval of the trees of the left side is consecutive in
a round of that record (`Record.slPreBox_itemsConsecutive_left`), and so is a side of that crossing
(`Record.slPreBox_itemsConsecutive_pI`). A node of an item of the record before the move, the node of the string of
`I` and the node of the string of a tree of the left side are read so that their duals are consecutive in a round of
one of the two records (`Record.slNode_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **A node of an item of a reading of the record before the move, the node of the string of `I`, or the node of the
string of a tree of the left side.** -/
def Record.SlNode (r : Record) (d a : ℕ) : Prop :=
  (∃ f ∈ r.faces, ∃ it ∈ Record.faceReading f, it.node = a) ∨ (r.sbParts d).sI.1 = some a ∨
    some a ∈ (r.sbParts d).sL.1

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- The items of the trees of the left side are not relabelled by the re-rooting (the shaded doubled leaf). -/
theorem slLeftItems_relabel (hI : RunInv K r) (h : SLShape r d) :
    (r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)) = r.sbLeftItems d := by
  refine (List.map_congr_left fun it hit => ?_).trans (List.map_id _)
  obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨hg, hg1⟩ := List.mem_filter.mp hg
  have hκ := RTree.ritems_keys g.2 it hit
  have hL : it.key ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) :=
    List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hg, hg1⟩, hκ⟩
  obtain ⟨hnd, -⟩ := sl_box_key_parts hI h
  have hoff : it.key ∉ sbPath r d := by
    intro hS
    rcases List.mem_append.mp hS with hS | hS
    · exact count_two_false hnd (sl_vx_path_keys h it.key hS) hL (by simp only [List.count_append]; omega)
    · exact count_two_false hnd (sl_vy_path_keys h it.key hS) hL (by simp only [List.count_append]; omega)
  unfold relabel
  split_ifs with hm
  · exact absurd ((Record.sbRrKeys_iff r d it.key).mp hm) hoff
  · rfl

section PreBox

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (R : Record)

theorem slPreBox_W_mem (hW : SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d) < r.faces.length) :
    ((r.faces.getD (SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1, [r.slPreRead d],
      (r.slCupExprs ops R d).2) ∈ (r.slPreBox ops R d).faces := by
  rw [← slPreBox_getD_W ops r R d hW]
  exact getD_mem_face _ _ _ (by rw [slPreBox_faces_length]; exact hW)

theorem slPreBox_W_reading :
    Record.faceReading ((r.faces.getD (SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
      [r.slPreRead d], (r.slCupExprs ops R d).2) = r.slPreRead d := by
  simp [Record.faceReading]

/-- **The trees of the left side are consecutive in the round of `W` before the box**: every interval of their
contour. -/
theorem slPreBox_itemsConsecutive_left (hI : RunInv K r) (h : SLShape r d)
    (hW : SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    {L : List (ℕ × Bool)} (hL : L <:+: stretchContour ((r.sbJI d).filter fun f => !f.1)) :
    (r.slPreBox ops R d).ItemsConsecutive L := by
  have hnd : ((r.slPreBox ops R d).rtrees.flatMap RTree.keys).Nodup := slPreBox_keys_nodup ops R hI h
  have hmap : (r.sbLeftItems d).map (r.slPreBox ops R d).wlpItemPair =
      stretchContour ((r.sbJI d).filter fun f => !f.1) :=
    Record.stretchItemsOf_wlpItemPair hnd fun g hg => by
      obtain ⟨hg, -⟩ := List.mem_filter.mp hg
      rcases List.mem_append.mp hg with hg | hg
      · exact Record.mem_trees_lookup (r.slPreBox ops R d) (r.graph.sbE₂ d) g hg
      · exact Record.mem_trees_lookup (r.slPreBox ops R d) (r.graph.sbE₁ d) g hg
  have hinf : r.sbLeftItems d <:+: r.slPreRead d := by
    rw [slPreRead_blocks]
    have e := slLeftItems_relabel hI h
    by_cases hs : r.graph.slSide d = true
    · have hX : r.slBoxX d = r.sbLeftItems d ++ (r.slFarL d).map (r.slRl d) := by
        unfold slBoxX; rw [if_pos hs, List.map_append, e]
      rw [hX]
      exact ⟨r.slBoxV d ++ r.slBoxL d ++ r.slBoxSg d ++ r.slBoxM d, (r.slFarL d).map (r.slRl d), by
        simp [List.append_assoc]⟩
    · have hL' : r.slBoxL d = r.sbLeftItems d ++ (r.slFarL d).map (r.slRl d) := by
        unfold slBoxL; rw [if_neg hs, List.map_append, e]
      rw [hL']
      exact ⟨r.slBoxV d, (r.slFarL d).map (r.slRl d) ++ r.slBoxSg d ++ r.slBoxM d ++ r.slBoxX d, by
        simp [List.append_assoc]⟩
  exact (Record.ItemsConsecutive.of_face (slPreBox_W_mem ops R hW) (by rw [slPreBox_W_reading]; exact hinf)).infix
    (hmap ▸ hL)

/-- **A side of the crossing by the string of `I` is consecutive in the round of `W` before the box**, read either
way. -/
theorem slPreBox_itemsConsecutive_pI (hW : SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    {p : ℕ} (hp : (r.sbParts d).sI.1 = some p) (c : Bool) : (r.slPreBox ops R d).ItemsConsecutive [(p, c)] := by
  have hmem : ∃ it ∈ r.slPreRead d, it.node = p := by
    rw [slPreRead_blocks]
    by_cases hs : r.graph.slSide d = true
    · refine ⟨relabel r.sbKeyBound (r.sbRrKeys d) ⟨2 * r.sbKeyBound, some true, p⟩, ?_, by
        rw [relabel_node]⟩
      have : relabel r.sbKeyBound (r.sbRrKeys d) ⟨2 * r.sbKeyBound, some true, p⟩ ∈ r.slBoxL d := by
        unfold slBoxL sbSide2b; rw [if_pos hs, hp]; simp
      simp [this]
    · refine ⟨relabel r.sbKeyBound (r.sbRrKeys d) ⟨2 * r.sbKeyBound, some false, p⟩, ?_, by
        rw [relabel_node]⟩
      have : relabel r.sbKeyBound (r.sbRrKeys d) ⟨2 * r.sbKeyBound, some false, p⟩ ∈ r.slBoxV d := by
        unfold slBoxV sbSide2b; rw [if_neg hs, hp]; simp
      simp [this]
  obtain ⟨it, hit, rfl⟩ := hmem
  exact itemsConsecutive_single_of_mem (slPreBox_W_mem ops R hW) (by rw [slPreBox_W_reading]; exact hit) c

/-- **The reading of a node of `SlNode`**: its dual is consecutive in a round of the record before the move or of the
record before the box. -/
theorem slNode_reading (hI : RunInv K r) (h : SLShape r d)
    (hW : SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    {F : WordProgram} (hF : (r.sbParts d).sLL.2 <+: F) {a : ℕ} (ha : r.SlNode d a) :
    ∃ La, WReads F r.program.length a La ∧
      (r.ItemsConsecutive (wlpDualPairs La) ∨ (r.slPreBox ops R d).ItemsConsecutive (wlpDualPairs La)) := by
  have hdual : wlpDualPairs [(a, false)] = [(a, true)] := by simp [wlpDualPairs]
  rcases ha with ⟨f, hf, it, hit, rfl⟩ | ha | ha
  · exact ⟨_, .atom _, .inl (by rw [hdual]; exact itemsConsecutive_single_of_mem hf hit true)⟩
  · exact ⟨_, .atom _, .inr (by rw [hdual]; exact slPreBox_itemsConsecutive_pI ops R hW ha true)⟩
  · obtain ⟨-, -, ⟨m₁, e₁⟩, ⟨m₂, e₂⟩⟩ := Record.sb_sLL_spec hI d
    obtain ⟨⟨k₁, f₁⟩, -, -⟩ := Record.sb_sI_spec hI d
    have hpL : (r.sbParts d).sL.2 <+: F := List.IsPrefix.trans ⟨m₂, e₂.symm⟩ hF
    have l₁ : r.program.length ≤ (r.sbParts d).sI.2.length := by rw [f₁]; simp
    have eL : (r.sbParts d).sL = leftNodes (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
    obtain ⟨hFa, -⟩ := leftNodes_nodes (F := F) (N := r.program.length) (r.sbParts d).sI.2
      ((r.sbParts d).J ++ (r.sbParts d).I) l₁ (by rw [← eL]; exact hpL)
    rw [← eL] at hFa
    obtain ⟨R', hR', ⟨-, hRd⟩⟩ := forall₂_exists_of_mem_left hFa _ ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hR'
    refine ⟨_, hRd a rfl, .inr (Record.ItemsConsecutive.dual ?_)⟩
    refine slPreBox_itemsConsecutive_left ops R hI h hW ?_
    rw [stretchContour_eq_flatten]
    exact List.infix_of_mem_flatten (List.mem_map_of_mem hg)

end PreBox

end Record

end SymPlGH.Paper.Section14Record
