module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsDigon
public import SymPlGH.Paper.Section14RecordMoveShadedFacesReading
public import SymPlGH.Paper.Section14RecordMoveShadedStubWords
public import SymPlGH.Paper.Section14RecordMoveShadedFacesLetters
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBounds

/-!
# The merged reading of `W` before the normal forms (proof of Lemma 14.23, `Boxes`)

Away from the final digon, the merged reading of `W` before the normal forms is the rest `ρ`, the graft at the hub
and the white corner `S_h` of the hub, re-keyed (`Record.sl_reading₀_eq`). Read by the passages of the merged reading
on the program of the normal forms (`Record.slVf`), it spells the strings of `ρ`, the entries of the contour of the
graft at the hub and the strings of `S_h` (`Record.sl_reading₀_words`); so the content `ρ A C S_h` that the pipeline
leaves merges to it (`Record.sl_merged_fine`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

mutual
/-- **The items of a tree whose crossings have the passages `f` read the entries of its contour.** -/
theorem RTree.passBy_words_sl (ws : WordProgram) (f : ℕ → Bool) :
    ∀ t : RTree, t.PassBy f → t.ritems.map (itemWordBy ws f) = t.contour.map fun x => crossWord ws x.1 x.2
  | .equality cs, h => RForest.passBy_words_sl ws f cs h
  | .crossing k p v c, h => by
    have hk : f k = v := h.1
    have ih := RTree.passBy_words_sl ws f c h.2
    simp only [RTree.ritems, RTree.contour, List.map_cons, List.map_append, List.map_nil, ih]
    simp [itemWordBy, hk, dualWord_crossWord_sl]
  | .readout _ _ _ _, _ => by simp [RTree.ritems, RTree.contour, itemWordBy, crossWord]
  | .corner _, _ => rfl

/-- The items of a forest whose crossings have the passages `f` read the entries of its contour. -/
theorem RForest.passBy_words_sl (ws : WordProgram) (f : ℕ → Bool) :
    ∀ cs : RForest, cs.PassBy f → cs.ritems.map (itemWordBy ws f) = cs.contour.map fun x => crossWord ws x.1 x.2
  | .nil, _ => rfl
  | .cons t cs, h => by
    simp only [RForest.ritems, RForest.contour, List.map_append]
    rw [RTree.passBy_words_sl ws f t h.1, RForest.passBy_words_sl ws f cs h.2]
end

namespace Record

/-- **The strings of the merged reading**: by the passages of the merged reading, on the program of the normal
forms. -/
def slVf (r : Record) (d : ℕ) : RItem → Word := itemWordBy (r.slProgram d) r.sbInv

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- The face `W`, listed to end at `L d`, has at least three entries away from the final digon. -/
theorem sl_en_length (hFS : SLFaceShape r d) : 3 ≤ (r.slEn d).length := by
  obtain ⟨M, hM, hE⟩ := hFS.ends
  have hlen := hI.facesNodup.2.2 _ hFS.W_mem
  have h1 : (endAt r.program (r.slW d) (r.graph.L d)).1.length = (r.slW d).1.length := by simp [endAt]
  have h2 : (r.slEn d).length = (r.slW d).2.1.length := by simp [Record.slEn, endAt]
  rw [hE] at h1
  have : M.length ≥ 1 := List.length_pos_of_ne_nil hM
  simp at h1
  omega

/-- **The merged reading before the normal forms** is the rest, the graft at the hub and the white corner of the hub,
re-keyed. -/
theorem sl_reading₀_eq (hFS : SLFaceShape r d) :
    r.slReading₀ d = (r.slRho d ++ (r.slGh d).ritems ++ r.slSegR d).map (r.slRR d) := by
  have h3 := sl_en_length hI d hFS
  obtain ⟨e0, rest, hen⟩ : ∃ e0 rest, r.slEn d = e0 :: rest := by
    cases h : r.slEn d with
    | nil => rw [h] at h3; simp at h3
    | cons a l => exact ⟨a, l, rfl⟩
  have hlen : (r.slEn d).length - 2 = rest.dropLast.dropLast.length + 1 := by
    rw [hen]; simp; rw [hen] at h3; simp at h3; omega
  have htake : (r.slEn d).take ((r.slEn d).length - 2) = e0 :: rest.dropLast.dropLast := by
    rw [hlen, hen, List.take_succ_cons]
    congr 1
    rw [List.dropLast_eq_take, List.dropLast_eq_take, List.take_take]
    simp only [List.length_take, List.length_dropLast]
    congr 1; omega
  unfold Record.slReading₀ Record.faceReading Record.slMents₀ Record.slE₁ Record.slRho
  rw [htake, hen]
  simp [List.map_flatten, List.map_reverse, List.flatten_reverse]
  congr 3
  exact List.map_congr_left fun e _ => by simp [List.map_reverse]

omit hI in
theorem slRR_eq_sbRR_w : r.slRR d = r.sbRR d := rfl

/-- The graft at the hub is not re-keyed. -/
theorem sl_gh_rr : (r.slGh d).ritems.map (r.slRR d) = (r.slGh d).ritems := by
  rw [slRR_eq_sbRR_w d]
  conv_rhs => rw [← List.map_id (r.slGh d).ritems]
  refine List.map_congr_left fun it hit => ?_
  unfold Record.slGh at hit
  split at hit
  · rcases xgR_items_key _ _ _ it hit with h | ⟨f, hf, hk⟩
    · exact sbRR_of_ge hI d (by rw [h]; omega)
    · exact sbRR_hang hI d hf hk
  · have hlen : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
        ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).length := by
      have h := (leftNodes_length (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I)).2
      have h' : (r.sbParts d).sL.1.length = (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length := h
      rw [List.length_map, List.length_range, h']
    rcases ygR_items_key' _ _ _ hlen it hit with h | ⟨f, hf, hk⟩
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp h
      exact sbRR_of_ge hI d (by omega)
    · exact sbRR_hang hI d hf hk

/-- The crossings of the graft at the hub have the passages of the merged reading. -/
theorem sl_gh_passBy : (r.slGh d).PassBy r.sbInv := by
  unfold Record.slGh
  split
  · exact xgR_passBy _ _ _ (Record.sbInv_of_ge r le_rfl) (passBy_hanging hI d)
  · have hlenL : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
        ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).length := by
      have h := (leftNodes_length (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I)).2
      have h' : (r.sbParts d).sL.1.length = (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length := h
      rw [List.length_map, List.length_range, h']
    refine ygR_passBy _ _ _ hlenL (fun κ hκ => Record.sbInv_of_ge r ?_) (passBy_hanging hI d)
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hκ
    omega

/-- An item of the record, re-keyed, reads by the passages of the merged reading its string. -/
theorem sl_Vf_rr {it : RItem} (hit : it ∈ r.allItems) :
    r.slVf d (r.slRR d it) = crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2 := by
  have hn := Record.item_node_lt hI hit
  rw [sl_flag_word hI d hn, ← Record.sbV_rr hI d hit, slRR_eq_sbRR_w d]
  obtain ⟨m₁, e₁⟩ := sl_program_ext hI d
  obtain ⟨m₂, e₂⟩ := (Record.sb_extends hI d).program
  have hnode : (r.sbRR d it).node = it.node := by
    unfold Record.sbRR RItem.reroot
    split <;> (try split) <;> (try split) <;> (try split) <;> rfl
  refine itemWordBy_congr _ ?_ rfl
  rw [hnode, e₁, e₂, WordProgram.word_append _ _ hn, WordProgram.word_append _ _ hn]

/-- **The merged reading before the normal forms spells the strings of `ρ`, the entries of the contour of the graft
at the hub, and the strings of `S_h`.** -/
theorem sl_reading₀_words (hFS : SLFaceShape r d)
    (hall : ∀ it ∈ r.slRho d ++ r.slSegR d, it ∈ r.allItems) :
    (r.slReading₀ d).map (r.slVf d) =
      (r.slRho d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) ++
        (r.slGh d).contour.map (fun x => crossWord (r.slProgram d) x.1 x.2) ++
        (r.slSegR d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) := by
  rw [sl_reading₀_eq hI d hFS]
  simp only [List.map_append]
  rw [sl_gh_rr hI d, List.map_map, List.map_map]
  have hgh : (r.slGh d).ritems.map (r.slVf d) = (r.slGh d).contour.map fun x => crossWord (r.slProgram d) x.1 x.2 :=
    RTree.passBy_words_sl _ _ _ (sl_gh_passBy hI d)
  have e1 : (r.slRho d).map (r.slVf d ∘ r.slRR d) =
      (r.slRho d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) :=
    List.map_congr_left fun it h => sl_Vf_rr hI d (hall it (List.mem_append_left _ h))
  have e2 : (r.slSegR d).map (r.slVf d ∘ r.slRR d) =
      (r.slSegR d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) :=
    List.map_congr_left fun it h => sl_Vf_rr hI d (hall it (List.mem_append_right _ h))
  rw [hgh, e1, e2]

/-- **The content `ρ A C S_h` that the pipeline leaves merges to the strings of the merged reading before the normal
forms.** -/
theorem sl_merged_fine (hRL : r.graph.R (r.graph.L d) = r.graph.F d) (hFS : SLFaceShape r d)
    (hall : ∀ it ∈ r.slRho d ++ r.slSegR d, it ∈ r.allItems) :
    Coarsens ((((r.slRho d ++ r.slA d).map fun it => crossWord (r.slProgram d) (r.slItemFlag it).1
        (r.slItemFlag it).2) ++
        (if r.graph.slSide d then
          stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1) ++
            dualList (stretchContour (r.slParts d).I)
        else stretchContour (r.slParts d).I ++
          dualList (stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1))).map
          (fun x => crossWord (r.slProgram d) x.1 x.2)) ++
        (r.slSegR d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2))
      ((r.slReading₀ d).map (r.slVf d)) := by
  rw [sl_reading₀_words hI d hFS hall]
  have hgh : r.slGh d = if r.graph.slSide d then (r.slParts d).xg else (r.slParts d).yg := rfl
  rw [hgh, List.map_append, List.append_assoc ((r.slRho d).map _)]
  exact ((Coarsens.refl _).append (sl_gh_coarse hI d hRL)).append (Coarsens.refl _)

/-- The items of the merged reading before the normal forms lie on the program of the normal forms, and read
strings of the lengths of their nodes. -/
theorem sl_reading₀_nodes (hFS : SLFaceShape r d) (hall : ∀ it ∈ r.slRho d ++ r.slSegR d, it ∈ r.allItems) :
    ∀ x ∈ r.slReading₀ d, x.node < (r.slProgram d).length ∧
      (r.slVf d x).length = ((r.slProgram d).word x.node).length := by
  intro x hx
  refine ⟨?_, itemWordBy_length _ _ _⟩
  rw [sl_reading₀_eq hI d hFS] at hx
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
  have hnode : (r.slRR d it).node = it.node := by
    rw [slRR_eq_sbRR_w]; unfold Record.sbRR RItem.reroot
    split <;> (try split) <;> (try split) <;> (try split) <;> rfl
  rw [hnode]
  obtain ⟨m₀, e₀⟩ := sl_program_ext hI d
  obtain ⟨-, -, ⟨m₂, e₂⟩, ⟨m₃, e₃⟩⟩ := Record.sb_sLL_spec hI d
  obtain ⟨m₄, e₄⟩ := sl_program_sLL hI d
  rcases List.mem_append.mp hit with hit | hit
  · rcases List.mem_append.mp hit with hit | hit
    · have := Record.item_node_lt hI (hall it (List.mem_append_left _ hit))
      rw [e₀]; simp; omega
    · unfold Record.slGh at hit
      split at hit
      · have := ((sb_xg_fine hI d).ritems it hit).2
        rw [e₄, e₂]; simp; omega
      · have := ((sb_yg_fine hI d).ritems it hit).2
        rw [e₄, e₃]; simp; omega
  · have := Record.item_node_lt hI (hall it (List.mem_append_right _ hit))
    rw [e₀]; simp; omega

/-- The nodes of the removed crossings of the hub lie on the program of the normal forms. -/
theorem sl_stubsH_lt : ∀ x ∈ r.slStubsH d, x.2.1 < (r.slProgram d).length := fun x hx =>
  Record.sl_stubs_lt hI d x (List.mem_filter.mp hx).1

end Record

end SymPlGH.Paper.Section14Record
