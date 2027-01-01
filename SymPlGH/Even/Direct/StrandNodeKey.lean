module

public import SymPlGH.Even.Direct.ReadEnd
public import SymPlGH.Even.Direct.StrandPref
public import SymPlGH.Even.Direct.ReadEndCuts

/-!
# The letter node of a place of the target of an owner

See Lemma 14.34. The port segments of an owner (`portSegsZero`) read the leaf occurrences of the ribbons of its ports in
the replay of the starts, reversed at a dual port; the wrapper of a ribbon reads the occurrences of its word in the
table of the replay (`occs_ribbon_wrapper`), so the letter node of a place of the target is the leaf occurrence at the
place of the ribbon of its port (`nodeOf`, `nodeOf_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The wrapper of a ribbon reads the leaf occurrences of its word in the replay table.** -/
theorem occs_ribbon_wrapper (p : MacroState) {e : ℕ} (he : e ∈ p.1.2.1.map Prod.fst) :
    (ribbonProgram p).occs (wrapperAddr p e) = (labelTable p).1.occs (tableAddr' (labelTable p).2 e) := by
  set L := (realProgram p).length with hL
  set k := (p.1.2.1.map Prod.fst).idxOf e with hk
  have hkl : k < p.1.2.1.length := by
    have := List.idxOf_lt_length_of_mem he
    simpa using this
  have hae : wrapperAddr p e = L + k := by simp [wrapperAddr, he, hL, hk]
  have hlt : L + k < (ribbonProgram p).length := by rw [length_ribbonProgram]; omega
  have hta : tableAddr' (labelTable p).2 e < L := by
    rw [hL, length_realProgram]
    exact (good_labelTable p).addr e
  have hname : (p.1.2.1[k]'hkl).1 = e := by
    have hidx := List.getElem_idxOf (List.idxOf_lt_length_of_mem he)
    rw [List.getElem_map] at hidx
    exact hidx
  have hnode : (ribbonProgram p).node (L + k) = .cat (tableAddr' (labelTable p).2 e) 0 := by
    have hget : ∀ (h : L + k < (ribbonProgram p).length), (ribbonProgram p)[L + k]'h =
        DecoNode.cat (tableAddr' (labelTable p).2 (p.1.2.1[k]'hkl).1) 0 := by
      intro h
      simp only [ribbonProgram, ribbonWrappers]
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_map]
      congr
      omega
    unfold DecoProgram.node
    rw [List.getD_eq_getElem _ _ hlt, hget hlt, hname]
  have h0 : 0 < L + k := by
    have : 0 < L := by rw [hL, length_realProgram]; exact (good_labelTable p).ne
    omega
  have hz : (ribbonProgram p).occs 0 = [] := by
    have hw : ((ribbonProgram p).word 0).length = 0 := by
      rw [ribbonProgram, DecoProgram.word_append _ _ (by omega), word_realProgram_zero]
      rfl
    exact List.eq_nil_of_length_eq_zero ((DecoProgram.length_occs _ 0).trans hw)
  rw [hae, DecoProgram.occs, hnode]
  simp only [show tableAddr' (labelTable p).2 e < L + k by omega, h0, dite_true]
  rw [hz, List.append_nil, ribbonProgram, DecoProgram.occs_append _ _ _ hta, realProgram, occs_map_mapLetter]

/-- **The letter node of a place of the target of a node**: the leaf occurrence at its place on the ribbon of its port
in the replay table, reflected at a dual port. -/
def nodeOf (p : MacroState) (v : MacroVertex) (k : ℕ) : ℕ :=
  (((labelTable p).1.occs (tableAddr' (labelTable p).2 (portPos (CutGraph.portLen p) v.2 k).1.1)).getD
    (if (portPos (CutGraph.portLen p) v.2 k).1.2
      then CutGraph.portLen p (portPos (CutGraph.portLen p) v.2 k).1 - 1 - (portPos (CutGraph.portLen p) v.2 k).2
      else (portPos (CutGraph.portLen p) v.2 k).2) (0, false)).1

/-- **The letter node of a place of the target is the node of its port segment** (Lemma 14.34), when the ports of the
node are ribbons whose occurrences have the lengths of the ports. -/
theorem nodeOf_eq {p : MacroState} {v : MacroVertex} (hrib : ∀ q ∈ v.2, q.1 ∈ p.1.2.1.map Prod.fst)
    (hlen : ∀ q ∈ v.2, ((ribbonProgram p).occs (wrapperAddr p q.1)).length = CutGraph.portLen p q) {k : ℕ}
    (hk : k < (v.2.map (CutGraph.portLen p)).sum) :
    nodeOf p v k = ((portSegsZero p v).getD k (0, false, false, 0)).1 := by
  have hL : ∀ q ∈ v.2, (portSegsAt (fun a => occSegs (ribbonProgram p) a fun _ => 0) (wrapperAddr p) q).length =
      CutGraph.portLen p q := by
    intro q hq
    unfold portSegsAt
    split_ifs <;> simp [dualSegs, length_occSegs, hlen q hq]
  unfold portSegsZero nodeOf
  rw [getD_flatMap_portPos _ (CutGraph.portLen p) _ v.2 hL k hk]
  obtain ⟨hq, hi⟩ := portPos_lt (CutGraph.portLen p) v.2 k hk
  generalize portPos (CutGraph.portLen p) v.2 k = pp at hq hi ⊢
  obtain ⟨⟨e, b⟩, i⟩ := pp
  simp only at hq hi ⊢
  have hocc := occs_ribbon_wrapper p (hrib _ hq)
  have hl := hlen _ hq
  simp only at hocc hl
  unfold portSegsAt occSegs
  simp only
  rw [hocc] at hl ⊢
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
    cases ((labelTable p).1.occs (tableAddr' (labelTable p).2 e))[i]? <;> rfl
  · simp only [↓reduceIte, dualSegs]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by simp; omega),
      List.getElem?_map, List.getElem?_mapIdx]
    simp only [List.length_map, List.length_mapIdx, hl]
    cases ((labelTable p).1.occs (tableAddr' (labelTable p).2 e))[CutGraph.portLen p (e, true) - 1 - i]? <;> rfl

end SymPlGH.Record.Direct
