module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageGMerge

/-!
# The unshaded bigon on records: the readings of the faces after the merge (Theorem 14.10)

After the merge the merged face reads `U a V`, and every other face has the entries and the content of a face before
the merge other than the face beyond and the disk (`Record.mergeOp_face_at`). The keys of the crossings and of the
readout leaves of the trees are distinct (`RTree.keys_perm_st`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

mutual
theorem RTree.keys_perm_st : ∀ t : RTree, t.keys.Perm (t.crossingKeys ++ t.readoutKeys)
  | .equality cs => by simp only [RTree.keys, RTree.crossingKeys, RTree.readoutKeys]; exact RForest.keys_perm_st cs
  | .crossing k _ _ c => by
    simp only [RTree.keys, RTree.crossingKeys, RTree.readoutKeys, List.cons_append]
    exact (RTree.keys_perm_st c).cons k
  | .readout k _ _ _ => by simp [RTree.keys, RTree.crossingKeys, RTree.readoutKeys]
  | .corner _ => by simp [RTree.keys, RTree.crossingKeys, RTree.readoutKeys]

theorem RForest.keys_perm_st : ∀ cs : RForest, cs.keys.Perm (cs.crossingKeys ++ cs.readoutKeys)
  | .nil => by simp [RForest.keys, RForest.crossingKeys, RForest.readoutKeys]
  | .cons t rest => by
    simp only [RForest.keys, RForest.crossingKeys, RForest.readoutKeys]
    refine ((RTree.keys_perm_st t).append (RForest.keys_perm_st rest)).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
end

/-- **No key of a crossing of the trees is the key of a readout leaf** when the keys are distinct. -/
theorem crossing_not_readout {s : Record} (h : (s.rtrees.flatMap RTree.keys).Nodup) {κ : ℕ}
    (hc : κ ∈ s.crossingKeys) : κ ∉ s.readoutKeys := by
  have hp : (s.trees.flatMap RTree.keys).Perm (s.crossingKeys ++ s.readoutKeys) := by
    unfold Record.crossingKeys Record.readoutKeys
    induction s.trees with
    | nil => simp
    | cons t l ih =>
      simp only [List.flatMap_cons]
      refine ((RTree.keys_perm_st t).append ih).trans ?_
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
  have hnd := hp.nodup_iff.mp h
  exact List.disjoint_of_nodup_append hnd hc

/-- **The faces after the merge**: the merged face reads `U a V`; every other face has the entries and the content of
a face before the merge other than the face beyond and the disk. -/
theorem Record.mergeOp_face_at (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    {j : ℕ} (hj : j < (r.mergeOp i vis ops).faces.length) :
    (j = shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i)) →
      Record.faceReading ((r.mergeOp i vis ops).faces[j]'hj) = r.mgU i ++ rootItems (r.mgRoot i vis) ++ r.mgV i vis) ∧
    (j ≠ shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i)) → ∃ j' : ℕ, ∃ hj' : j' < r.faces.length,
      j' ≠ r.faceIdx (r.graph.mgKz i) ∧ j' ≠ r.faceIdx i ∧
      ((r.mergeOp i vis ops).faces[j]'hj).2.1 = (r.faces[j']'hj').2.1 ∧
      ((r.mergeOp i vis ops).faces[j]'hj).2.2 = (r.faces[j']'hj').2.2) := by
  obtain ⟨cD, c, hfe⟩ := Record.mergeOp_faces_r hK hdim PL ops M hbl hS hF hsh
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set fD := r.faceIdx i with hfD
  have hBD : fB ≠ fD := hsh.fB_ne
  have hDB : fD ≠ fB := Ne.symm hBD
  set j' := if j < fD then j else j + 1 with hj'
  have hlen : (r.mergeOp i vis ops).faces.length + 1 = r.faces.length := by
    rw [hfe, List.length_map, List.length_eraseIdx_of_lt (by simpa using hsh.fD_lt)]
    simp only [List.length_modify]
    have := hsh.fD_lt; omega
  have hj'lt : j' < r.faces.length := by rw [hj']; split <;> omega
  have hj'D : j' ≠ fD := by rw [hj']; split <;> omega
  obtain ⟨x, e1, hx⟩ : ∃ x, (r.mergeOp i vis ops).faces[j]? = some x ∧ (r.mergeOp i vis ops).faces[j]'hj = x :=
    ⟨_, List.getElem?_eq_getElem hj, rfl⟩
  rw [hx]
  rw [hfe, List.getElem?_map, List.getElem?_eraseIdx] at e1
  have e2 : (if j < fD then ((((r.faces.modify fD (fun f => (f.1, f.2.1, cD))).modify fB
      (fun f => (f.1, f.2.1, c))).modify fB (r.mgFaceB i (r.mgRoot i vis)))[j]?)
      else ((((r.faces.modify fD (fun f => (f.1, f.2.1, cD))).modify fB
      (fun f => (f.1, f.2.1, c))).modify fB (r.mgFaceB i (r.mgRoot i vis)))[j + 1]?)) =
      ((((r.faces.modify fD (fun f => (f.1, f.2.1, cD))).modify fB
      (fun f => (f.1, f.2.1, c))).modify fB (r.mgFaceB i (r.mgRoot i vis)))[j']?) := by
    rw [hj']; split <;> rfl
  rw [e2, List.getElem?_modify, List.getElem?_modify, List.getElem?_modify, List.getElem?_eq_getElem hj'lt] at e1
  simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at e1
  have hshift : j = shiftIdx fD fB ↔ j' = fB := by
    rw [hj']; unfold shiftIdx; constructor
    · intro h; split <;> split at h <;> omega
    · intro h; split at h <;> split <;> omega
  refine ⟨fun hjB => ?_, fun hjB => ?_⟩
  · have hjf : j' = fB := hshift.mp hjB
    simp only [hjf, if_true, hDB, if_false] at e1
    rw [← e1]
    show Record.faceReading (r.mgFaceB i (r.mgRoot i vis) _) = _
    have e3 : ((r.faces[fB]'hsh.fB_lt).1, (r.faces[fB]'hsh.fB_lt).2.1, c) = ((r.mgFB i).1, (r.mgFB i).2.1, c) := by
      rw [Record.mgFB_eq vis hsh]
    rw [e3]
    exact Record.reading_mgFaceB_new r i vis c (Record.mgJ_lt hS hsh)
  · have hjf : j' ≠ fB := fun h => hjB (hshift.mpr h)
    have hfB' : fB ≠ j' := Ne.symm hjf
    have hfD' : fD ≠ j' := Ne.symm hj'D
    simp only [hfB', hfD', if_false] at e1
    rw [← e1]
    exact ⟨j', hj'lt, hjf, hj'D, rfl, rfl⟩

end SymPlGH.Paper.Section14Record
