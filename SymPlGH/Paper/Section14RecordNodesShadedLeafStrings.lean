module

public import SymPlGH.Paper.Section14RecordNodesShadedLeafClass
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxW

/-!
# The strings of the shaded doubled leaf are written for consecutive items (Lemma 14.39 (b))

The stretch `I` stands at the head of an entry of the face `W` (`Record.sl_I_entry`), so its contour is consecutive in
a round of the record before the move; the trees of the left side are consecutive in the round of `W` before the box.
So the strings of the shaded doubled leaf, those of `I`, of the trees of the left side and of all of them, are written
for consecutive items (`Record.sl_strings_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **The stretch `I` stands at the head of an entry of `W`.** -/
theorem sl_I_entry (hI : RunInv K r) (hWE : SLWEnds r d) (hRL : r.graph.R (r.graph.L d) = r.graph.F d) :
    ∃ e ∈ (r.slW d).2.1, stretchItemsOf (r.sbParts d).I <+: e := by
  have hfm := hWE.W_mem
  have hlen := hI.facesNodup.2.2 _ hfm
  have entry : ∀ i ∈ (r.slW d).1, ∃ e ∈ (r.slW d).2.1, r.stretchItems (r.graph.right.getD i 0) <+: e := by
    intro i hi
    refine ⟨_, ?_, Record.sb_entry_starts hI hfm hi⟩
    have hj : (r.slW d).1.idxOf i < (r.slW d).2.1.length := by rw [hlen]; exact List.idxOf_lt_length_of_mem hi
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hI' : (r.sbParts d).I = (r.stretches.lookup (r.graph.sbE₁ d)).getD [] := rfl
  rw [hI']
  unfold DartCode.sbE₁
  split
  · obtain ⟨e, he, hp⟩ := entry _ hWE.L_mem
    refine ⟨e, he, ?_⟩
    have e' : r.graph.right.getD (r.graph.L d) 0 = r.graph.F d := hRL
    rw [e'] at hp; exact hp
  · have hRd : r.graph.R d ∈ (r.slW d).1 := by
      obtain ⟨M, hM⟩ := hWE.ends
      have : r.graph.R d ∈ (endAt r.program (r.slW d) (r.graph.L d)).1 := by rw [hM]; simp
      exact List.mem_rotate.mp this
    obtain ⟨e, he, hp⟩ := entry _ hRd
    refine ⟨e, he, ?_⟩
    have e' : r.graph.right.getD (r.graph.R d) 0 = d := hWE.RR
    rw [e'] at hp; exact hp

/-- **The contour of every interval of `I` is consecutive in a round of the record before the move.** -/
theorem sl_itemsConsecutive_I (hI : RunInv K r) (hWE : SLWEnds r d) (hRL : r.graph.R (r.graph.L d) = r.graph.F d)
    {L : List (ℕ × Bool)} (hL : L <:+: stretchContour (r.sbParts d).I) : r.ItemsConsecutive L := by
  obtain ⟨e, he, hp⟩ := sl_I_entry hI hWE hRL
  have hmap : (stretchItemsOf (r.sbParts d).I).map r.wlpItemPair = stretchContour (r.sbParts d).I :=
    Record.stretchItemsOf_wlpItemPair hI.keysNodup fun g hg => r.mem_trees_lookup (r.graph.sbE₁ d) g hg
  exact (Record.ItemsConsecutive.of_face hWE.W_mem (hp.isInfix.trans (infix_faceReading_of_mem he))).infix
    (hmap ▸ hL)

section Strings

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (R : Record)

/-- **The strings of the shaded doubled leaf are written for consecutive items** (Lemma 14.39 (b)): in a round of the
record before the move or of the record before the box. -/
theorem sl_strings_nodes (hI : RunInv K r) (h : SLShape r d) (hWE : SLWEnds r d)
    (hRL : r.graph.R (r.graph.L d) = r.graph.F d) {F : WordProgram} (hF : (r.sbParts d).sLL.2 <+: F) :
    NodesFrom F r.program.length r.program.length (r.sbParts d).sLL.2.length
      (fun L => r.ItemsConsecutive L ∨ (r.slPreBox ops R d).ItemsConsecutive L) := by
  obtain ⟨-, -, ⟨m₁, e₁⟩, ⟨m₂, e₂⟩⟩ := Record.sb_sLL_spec hI d
  have hpI : (r.sbParts d).sI.2 <+: F := List.IsPrefix.trans ⟨m₁, e₁.symm⟩ hF
  have hpL : (r.sbParts d).sL.2 <+: F := List.IsPrefix.trans ⟨m₂, e₂.symm⟩ hF
  obtain ⟨⟨k₁, f₁⟩, -, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨⟨k₂, f₂⟩, -, -⟩ := Record.sb_sL_spec hI d
  have l₁ : r.program.length ≤ (r.sbParts d).sI.2.length := by rw [f₁]; simp
  have l₂ : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sL.2.length := by rw [f₂]; simp
  have l₃ : r.program.length ≤ (r.sbParts d).sL.2.length := le_trans l₁ l₂
  have hW := hWE.W_lt
  -- the string of `I`
  have eI : (r.sbParts d).sI = pushAll r.program (stretchContour (r.sbParts d).I) := rfl
  obtain ⟨-, hW₁⟩ := pushAll_nodes (N := r.program.length) r.program le_rfl (stretchContour (r.sbParts d).I)
  rw [← eI] at hW₁
  have hW₁' := (hW₁.of_prefix hpI le_rfl).mono (P' := fun L => r.ItemsConsecutive L ∨
    (r.slPreBox ops R d).ItemsConsecutive L) fun L hL => .inl (sl_itemsConsecutive_I hI hWE hRL hL)
  -- the strings of the trees of the left side
  have eL : (r.sbParts d).sL = leftNodes (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
  obtain ⟨hFa, hW₂⟩ := leftNodes_nodes (F := F) (N := r.program.length) (r.sbParts d).sI.2
    ((r.sbParts d).J ++ (r.sbParts d).I) l₁ (by rw [← eL]; exact hpL)
  rw [← eL] at hFa hW₂
  have hW₂' := hW₂.mono (P' := fun L => r.ItemsConsecutive L ∨ (r.slPreBox ops R d).ItemsConsecutive L)
    fun L ⟨f, hf, hf1, hL⟩ => .inr (slPreBox_itemsConsecutive_left ops R hI h hW (hL.trans (by
      rw [stretchContour_eq_flatten]
      exact List.infix_of_mem_flatten (List.mem_map_of_mem (List.mem_filter.mpr ⟨hf, by simp [hf1]⟩)))))
  -- their string
  obtain ⟨Rs', hFa', he⟩ := forall₂_filterMap_reads hFa
  have eLL : (r.sbParts d).sLL =
      pushAll (r.sbParts d).sL.2 (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)) := rfl
  obtain ⟨-, hW₃⟩ := pushAll_nodesL (r.sbParts d).sL.2 l₃ hFa' (by rw [← eLL]; exact hF)
  rw [← eLL, he, ← stretchContour_eq_flatten] at hW₃
  have hW₃' := hW₃.mono (P' := fun L => r.ItemsConsecutive L ∨ (r.slPreBox ops R d).ItemsConsecutive L)
    fun L hL => .inr (slPreBox_itemsConsecutive_left ops R hI h hW hL)
  exact hW₁'.append (hW₂'.append hW₃')

end Strings

end Record

end SymPlGH.Paper.Section14Record
