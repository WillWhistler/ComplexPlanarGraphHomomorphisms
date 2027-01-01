module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageChain

/-!
# The unshaded bigon on records: the invariants of the expressions after the merge (Lemma 14.23)

After the merge (`Record.mergeOp`) and after the dead root is closed (`Record.mergeCloseRoot`) the invariants of the
expressions and forms through the contents hold, and the merged content is read along the reading of the merged
face: `U a V`, or `U V'` once the dead root is closed (`Record.mergeOp_gstate`, `Record.mergeCloseRoot_gstate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem contentOf_eq_map (s : Record) (j : ℕ) : s.contentOf j = (s.faces.map fun f => f.2.2).getD j 0 := by
  unfold Record.contentOf
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.faces[j]? <;> rfl

theorem map_content_modify_mgFaceB (r : Record) (i : ℕ) (ρ : Option (ℕ × ℕ × Bool))
    (l : List (List ℕ × List (List RItem) × ℕ)) (j : ℕ) :
    (l.modify j (r.mgFaceB i ρ)).map (fun f => f.2.2) = l.map (fun f => f.2.2) := by
  apply List.ext_getElem (by simp)
  intro m h₁ h₂
  simp only [List.getElem_map, List.getElem_modify]
  split <;> rfl

/-- **The faces after the merge, read on the merged content with the disk taken out.** -/
theorem Record.mergeOp_faces_C (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) :
    (r.mergeOp i vis ops).faces = (((r.mgContent i vis ops).faces.modify (r.faceIdx (r.graph.mgKz i))
      (r.mgFaceB i (r.mgRoot i vis))).eraseIdx (r.faceIdx i)).map (renumberFace (ubKeep r.graph i)) := by
  obtain ⟨fm, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hg, hvt, hst, -, -, -, cD, hfa⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  have hfst : (r.mgContent i vis ops).faces.map Prod.fst = r.faces.map Prod.fst := by
    rw [hfa, map_fst_modify_setc, map_fst_modify_setc]
  have hBi : (r.mgContent i vis ops).faceIdx ((r.mgContent i vis ops).graph.mgKz i) = r.faceIdx (r.graph.mgKz i) := by
    rw [hg]; exact faceIdx_eq_of_fst hfst _
  have hDi : (r.mgContent i vis ops).faceIdx i = r.faceIdx i := faceIdx_eq_of_fst hfst _
  show (((r.mgContent i vis ops).faces.modify ((r.mgContent i vis ops).faceIdx ((r.mgContent i vis ops).graph.mgKz i))
    ((r.mgContent i vis ops).mgFaceB i (r.mgRoot i vis))).eraseIdx ((r.mgContent i vis ops).faceIdx i)).map
      (renumberFace (ubKeep (r.mgContent i vis ops).graph i)) = _
  rw [hBi, hDi, hg, Record.mgFaceB_congr_st hg hvt hst]

/-- **The invariants of the expressions after the merge**, and the merged content read along `U a V`. -/
theorem Record.mergeOp_gstate (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) :
    (r.mergeOp i vis ops).GState K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f) ∧
      (r.mergeOp i vis ops).FaceAt K (shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i)))
        (r.mgU i ++ rootItems (r.mgRoot i vis) ++ r.mgV i vis) r.itemWord := by
  obtain ⟨g, A⟩ := Record.mgContent_gstate hK hdim PL ops hrot M hbl hS hF hsh
  have hMf := Record.mergeOp_faces_C hK hdim PL ops M hbl hS hF hsh
  have hcm : (r.mergeOp i vis ops).faces.map (fun f => f.2.2) =
      ((r.mgContent i vis ops).dropFace (r.faceIdx i)).faces.map (fun f => f.2.2) := by
    rw [hMf, List.map_map]
    have e : ((fun f : List ℕ × List (List RItem) × ℕ => f.2.2) ∘ renumberFace (ubKeep r.graph i)) =
        fun f => f.2.2 := rfl
    rw [e, map_eraseIdx_eq, map_content_modify_mgFaceB]
    show _ = ((r.mgContent i vis ops).faces.eraseIdx (r.faceIdx i)).map _
    rw [map_eraseIdx_eq]
  refine ⟨g.congr rfl rfl rfl hcm, A.congr rfl rfl rfl ?_⟩
  rw [contentOf_eq_map, contentOf_eq_map, hcm]

/-- The node of the root crossing of the visit is a node of the program. -/
theorem Record.mgRoot_node_lt_st {r : Record} {i : ℕ} {vis : Bool} (hS : StageInv K letters r)
    {ρ : ℕ × ℕ × Bool} (hρ : r.mgRoot i vis = some ρ) : ρ.2.1 < r.program.length := by
  have hX : (r.mgTreeX i).rootCross? = some ρ := by
    unfold Record.mgRoot at hρ; split at hρ
    · exact hρ
    · simp at hρ
  cases hf : r.vertexTrees.find? (fun v => decide (v.1 = i)) with
  | none =>
    have : r.mgTreeX i = .equality .nil := by simp [Record.mgTreeX, hf]
    rw [this] at hX; simp [RTree.rootCross?] at hX
  | some w =>
    have hw := List.mem_of_find?_eq_some hf
    have e : r.mgTreeX i = w.2 := by simp [Record.mgTreeX, hf]
    have hb := hS.treesBelow w.2 (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩))
    rw [← e] at hb
    revert hb hX
    cases r.mgTreeX i with
    | crossing κ p inv c =>
      intro hX hb
      have e2 : (κ, p, inv) = ρ := Option.some.inj hX
      rw [← e2]; exact hb.1
    | _ => intro hX _; cases hX

/-- **The invariants of the expressions after the dead root is closed**, and the merged content read along `U V'`. -/
theorem Record.mergeCloseRoot_gstate_dead (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) {ρ : ℕ × ℕ × Bool} (hρ : r.mgRoot i vis = some ρ)
    (hd : ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0) :
    (r.mergeCloseRoot ops i vis).GState K Kt letters (fun s b => K.bank s (K.wire b))
        (fun v => K.gen v.src v.tgt v.f) ∧
      (r.mergeCloseRoot ops i vis).FaceAt K (shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i)))
        (r.mgU i ++ (r.mgV i vis).tail) r.itemWord := by
  obtain ⟨g, A⟩ := Record.mergeOp_gstate hK hdim PL ops hrot M hbl hS hF hsh
  set jB := shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i)) with hjB
  set inv := r.itemInv ⟨ρ.1, some true, ρ.2.1⟩ with hinv
  have hZ : r.mergeCloseRoot ops i vis = (r.mergeOp i vis ops).rootCloseOp jB
      (itemsString r.program ((r.mgU i).map r.itemPair)).length (rankBelow (ubKeep r.graph i) (r.graph.mgKz i))
      (ρ.1, ρ.2.1, inv) := Record.mergeCloseRoot_dead r ops i vis hρ hd
  have hhead := (ht.dead ρ hρ hd).2
  obtain ⟨V', hV⟩ : ∃ V', r.mgV i vis = ⟨ρ.1, some true, ρ.2.1⟩ :: V' := by
    cases h : r.mgV i vis with
    | nil => rw [h] at hhead; simp at hhead
    | cons a V' => rw [h] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; exact ⟨V', by rw [hhead]⟩
  have hroot : rootItems (r.mgRoot i vis) = [⟨ρ.1, some false, ρ.2.1⟩] := by rw [hρ]; rfl
  rw [hroot, hV] at A
  have e : ∀ (X : List RItem) (a b : RItem) (Y : List RItem), X ++ [a] ++ b :: Y = X ++ a :: b :: Y := by
    intros; simp
  rw [e] at A
  have hplt := Record.mgRoot_node_lt_st hS hρ
  obtain ⟨fm, more', es, hp, -⟩ := Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  have hpM : (r.mergeOp i vis ops).program = r.program ++ more' := hp
  have hpl : ρ.2.1 < (r.mergeOp i vis ops).program.length := by rw [hpM, List.length_append]; omega
  have hx : r.itemWord ⟨ρ.1, some false, ρ.2.1⟩ = closeWord (r.mergeOp i vis ops).program ρ.2.1 (!inv) := by
    rw [hpM, closeWord_append _ _ hplt, closeWord_eq_crossWord, crossWord_not']; rfl
  have hy : r.itemWord ⟨ρ.1, some true, ρ.2.1⟩ =
      WordNode.dualWord (closeWord (r.mergeOp i vis ops).program ρ.2.1 (!inv)) := by
    rw [hpM, closeWord_append _ _ hplt, closeWord_eq_crossWord, crossWord_not', dualWord_dualWord]; rfl
  have hjBl : jB < (r.mergeOp i vis ops).faces.length := by
    obtain ⟨fm₀, hfr, -⟩ := Record.mergeOp_faceRot hK hdim PL ops M hbl hS hF hsh
    exact hfr.face
  obtain ⟨c1, c2, -, -, -, -, -⟩ := Record.FaceAt.close g hdim PL M hjBl A hpl (!inv) hx hy
  have hpos : ((r.mgU i).flatMap r.itemWord).length = (itemsString r.program ((r.mgU i).map r.itemPair)).length := by
    rw [itemsString_itemPair]
  rw [hpos] at c1 c2
  have hcm : ∀ s : Record, (s.faces.map fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)),
      f.2.2)).map (fun f => f.2.2) = s.faces.map (fun f => f.2.2) := by
    intro s; rw [List.map_map]; rfl
  refine ⟨?_, ?_⟩
  · rw [hZ]; exact c1.congr rfl rfl rfl (hcm _)
  · rw [hZ, hV]
    refine c2.congr rfl rfl rfl ?_
    unfold Record.rootCloseOp
    rw [contentOf_eq_map, contentOf_eq_map, hcm]

end SymPlGH.Paper.Section14Record
