module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageItems
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeBeyondRec

/-!
# The unshaded bigon on records: the items of the faces after the merge (Theorem 14.10)

The faces after the merge are those before it but the disk, the entry of the dart of the deleted `P` merged
(`Record.mergeOp_face_entries`). Their items, beside the far side `S` of the crossing of `P` and its near side on the
disk (when `P` has its crossing), are the items before the merge (`Record.mergeOp_allItems_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-! ## Lists -/

theorem perm_flatMap_eraseIdx' {α β : Type} (h : α → List β) (l : List α) {j : ℕ} (hj : j < l.length) :
    ((l.eraseIdx j).flatMap h ++ h (l[j]'hj)).Perm (l.flatMap h) := by
  obtain ⟨e, hl⟩ := split_at l hj
  have := perm_flatMap_eraseIdx h (l.take j) (l[j]'hj) (l.drop (j + 1))
  rw [← e, hl] at this
  exact this

theorem perm_flatMap_modify' {α β : Type} (h : α → List β) (φ : α → α) (l : List α) {j : ℕ} (hj : j < l.length) :
    ((l.modify j φ).flatMap h ++ h (l[j]'hj)).Perm (l.flatMap h ++ h (φ (l[j]'hj))) := by
  obtain ⟨e, hl⟩ := split_at l hj
  have := perm_flatMap_modify h φ (l.take j) (l[j]'hj) (l.drop (j + 1))
  rw [← e, hl] at this
  exact this

theorem flatMap_modify_of {α β : Type} (h : α → List β) (φ : α → α) (hφ : ∀ x, h (φ x) = h x) :
    ∀ (l : List α) (j : ℕ), (l.modify j φ).flatMap h = l.flatMap h
  | [], _ => by simp
  | x :: l, 0 => by simp [List.modify_zero_cons, hφ]
  | x :: l, j + 1 => by simp [List.modify_succ_cons, flatMap_modify_of h φ hφ l j]

theorem mergeEntry_perm (n₀ : ℕ) (ρ : Option (ℕ × ℕ × Bool)) (hasP : Bool) (en : List RItem) :
    (mergeEntry n₀ ρ hasP en ++ (en.drop n₀).take (if hasP then 1 else 0)).Perm (en ++ rootItems ρ) := by
  classical
  unfold mergeEntry
  have e : en = en.take n₀ ++ ((en.drop n₀).take (if hasP then 1 else 0) ++
      (en.drop n₀).drop (if hasP then 1 else 0)) := by simp
  conv_rhs => rw [e]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append]
  omega

/-! ## The faces after the merge -/

theorem Record.mgFaceB_congr_st {r r' : Record} (hg : r'.graph = r.graph) (hv : r'.vertexTrees = r.vertexTrees)
    (hs : r'.stretches = r.stretches) (i : ℕ) (ρ : Option (ℕ × ℕ × Bool)) : r'.mgFaceB i ρ = r.mgFaceB i ρ := by
  funext f
  simp only [Record.mgFaceB, Record.stretchItems, Record.mgTreeX, Record.mgKzN, hg, hv, hs]

/-- **The faces after the merge**, read on the faces before it. -/
theorem Record.mergeOp_faces_r (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) :
    ∃ cD c : ℕ, (r.mergeOp i vis ops).faces = ((((r.faces.modify (r.faceIdx i) (fun f => (f.1, f.2.1, cD))).modify
      (r.faceIdx (r.graph.mgKz i)) (fun f => (f.1, f.2.1, c))).modify (r.faceIdx (r.graph.mgKz i))
        (r.mgFaceB i (r.mgRoot i vis))).eraseIdx (r.faceIdx i)).map (renumberFace (ubKeep r.graph i)) := by
  obtain ⟨fm, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hg, hvt, hst, -, -, -, cD, hfa⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  refine ⟨cD, fm.node, ?_⟩
  rw [Record.mergeOp_faces_eq ops hfa hg, Record.mgFaceB_congr_st hg hvt hst]

/-- The dart of the deleted `P` stands in the face beyond, before the end of its entries. -/
theorem Record.mgJ_lt {r : Record} {i : ℕ} {vis : Bool} (hS : StageInv K letters r) (hsh : MergeContentShape r i vis) :
    r.mgJ i < (r.mgFB i).2.1.length := by
  have hm : r.mgFB i ∈ r.faces := by
    unfold Record.mgFB; rw [List.getD_eq_getElem _ _ hsh.fB_lt]; exact List.getElem_mem _
  rw [hS.facesNodup.2.2 _ hm]
  exact List.idxOf_lt_length_of_mem hsh.kz_mem

/-- The face of the dart of the deleted `P` in the list of faces. -/
theorem Record.mgFB_eq {r : Record} {i : ℕ} (vis : Bool) (hsh : MergeContentShape r i vis) :
    r.faces[r.faceIdx (r.graph.mgKz i)]'hsh.fB_lt = r.mgFB i := by
  unfold Record.mgFB; rw [List.getD_eq_getElem _ _ hsh.fB_lt]

theorem Record.mgFD_eq {r : Record} {i : ℕ} (vis : Bool) (hsh : MergeContentShape r i vis) :
    r.faces[r.faceIdx i]'hsh.fD_lt = r.mgFD i := by
  unfold Record.mgFD; rw [List.getD_eq_getElem _ _ hsh.fD_lt]

/-- **The items of the faces after the merge**, beside `S` and the near side of `P` on the disk. -/
theorem Record.mergeOp_allItems_perm (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) :
    ∃ cL : List RItem, ((r.mergeOp i vis ops).allItems ++ r.mgS i vis ++ cL).Perm r.allItems ∧
      ((r.mgS i vis = [] ∧ cL = [] ∧ r.mgPKey i vis = none) ∨ ∃ κ p, r.mgPKey i vis = some κ ∧
        cL = [⟨κ, some false, p⟩] ∧ r.mgS i vis = [⟨κ, some true, p⟩]) := by
  classical
  obtain ⟨cD, c, hfe⟩ := Record.mergeOp_faces_r hK hdim PL ops M hbl hS hF hsh
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set fD := r.faceIdx i with hfD
  have hBD : fB ≠ fD := hsh.fB_ne
  have hDB : fD ≠ fB := Ne.symm hBD
  set h : List ℕ × List (List RItem) × ℕ → List RItem := fun f => f.2.1.flatten with hh
  set L1 := (r.faces.modify fD (fun f => (f.1, f.2.1, cD))).modify fB (fun f => (f.1, f.2.1, c)) with hL1
  set L3 := L1.modify fB (r.mgFaceB i (r.mgRoot i vis)) with hL3
  have hlen1 : L1.length = r.faces.length := by simp [hL1]
  have hlen3 : L3.length = r.faces.length := by simp [hL3, hlen1]
  have hA : (r.mergeOp i vis ops).allItems = (L3.eraseIdx fD).flatMap h := by
    show (r.mergeOp i vis ops).faces.flatMap (fun f => f.2.1.flatten) = _
    rw [hfe, List.flatMap_map]; rfl
  have hL1h : L1.flatMap h = r.faces.flatMap h := by
    rw [hL1, flatMap_modify_of h (fun f => (f.1, f.2.1, c)) (fun _ => rfl),
      flatMap_modify_of h (fun f => (f.1, f.2.1, cD)) (fun _ => rfl)]
  have hrA : r.allItems = r.faces.flatMap h := rfl
  -- the face of the disk
  have hD3 : h (L3[fD]'(by rw [hlen3]; exact hsh.fD_lt)) = h (r.mgFD i) := by
    rw [← Record.mgFD_eq vis hsh]
    simp only [hL3, hL1, List.getElem_modify, hh, hBD, hDB, if_false, if_true]; rfl
  have p1 := perm_flatMap_eraseIdx' h L3 (j := fD) (by rw [hlen3]; exact hsh.fD_lt)
  rw [hD3, ← hA] at p1
  -- the face beyond
  have hB1 : L1[fB]'(by rw [hlen1]; exact hsh.fB_lt) = ((r.mgFB i).1, (r.mgFB i).2.1, c) := by
    rw [← Record.mgFB_eq vis hsh]
    simp only [hL1, List.getElem_modify, hBD, hDB, if_false, if_true]; rfl
  have p2 := perm_flatMap_modify' h (r.mgFaceB i (r.mgRoot i vis)) L1 (j := fB) (by rw [hlen1]; exact hsh.fB_lt)
  rw [← hL3, hL1h, hB1] at p2
  have hJ := Record.mgJ_lt hS hsh
  have hJ' : r.mgJ i < ((r.mgFB i).1, (r.mgFB i).2.1, c).2.1.length := hJ
  have hBn : h (r.mgFaceB i (r.mgRoot i vis) ((r.mgFB i).1, (r.mgFB i).2.1, c)) =
      ((r.mgFB i).2.1.modify (r.mgJ i) (mergeEntry (r.mgN₀ i) (r.mgRoot i vis) (r.mgHasP i vis))).flatten := rfl
  have p3 := perm_flatMap_modify' id (mergeEntry (r.mgN₀ i) (r.mgRoot i vis) (r.mgHasP i vis)) (r.mgFB i).2.1 hJ
  simp only [List.flatMap_id, id] at p3
  rw [← hBn] at p3
  have hen : (r.mgFB i).2.1[r.mgJ i]'hJ = r.mgEntry i := by
    unfold Record.mgEntry; rw [List.getD_eq_getElem _ _ hJ]
  rw [hen] at p3
  have p4 := mergeEntry_perm (r.mgN₀ i) (r.mgRoot i vis) (r.mgHasP i vis) (r.mgEntry i)
  have hSd : ((r.mgEntry i).drop (r.mgN₀ i)).take (if r.mgHasP i vis then 1 else 0) = r.mgS i vis := rfl
  rw [hSd] at p4
  have hhB : h ((r.mgFB i).1, (r.mgFB i).2.1, c) = (r.mgFB i).2.1.flatten := rfl
  rw [hhB] at p2
  -- the disk
  have hDr : (h (r.mgFD i)).Perm (Record.faceReading (r.mgFD i)) := by
    simp only [hh, Record.faceReading]
    exact (List.reverse_perm _).flatten.symm
  rcases hS' : r.mgS i vis with _ | ⟨it, _ | ⟨it', rest⟩⟩
  · -- `P` bare
    have hb := hsh.bare hS'
    have hn : r.mgPKey i vis = none := by
      have := hsh.s_iff.mp hS'; unfold Record.mgHasP at this; simpa using this
    refine ⟨[], ?_, Or.inl ⟨rfl, rfl, hn⟩⟩
    rw [hS'] at p4
    rw [hb] at hDr
    rw [List.perm_iff_count] at p1 p2 p3 p4 hDr ⊢
    intro a
    have q1 := p1 a; have q2 := p2 a; have q3 := p3 a; have q4 := p4 a; have q5 := hDr a
    simp only [List.count_append, List.count_nil, add_zero] at q1 q2 q3 q4 q5 ⊢
    rw [hrA]; omega
  · obtain ⟨κ, p, hPK, rfl, post, hread, hperm⟩ := hsh.far it hS'
    refine ⟨[⟨κ, some false, p⟩], ?_, Or.inr ⟨κ, p, hPK, rfl, rfl⟩⟩
    rw [hS'] at p4
    rw [hread] at hDr
    rw [List.perm_iff_count] at p1 p2 p3 p4 hDr hperm ⊢
    intro a
    have q1 := p1 a; have q2 := p2 a; have q3 := p3 a; have q4 := p4 a; have q5 := hDr a; have q6 := hperm a
    simp only [List.count_append, List.count_cons, List.count_nil] at q1 q2 q3 q4 q5 q6 ⊢
    rw [hrA]; omega
  · exfalso
    have : (r.mgS i vis).length ≤ 1 := by
      unfold Record.mgS; simp only [List.length_take]; split <;> omega
    rw [hS'] at this; simp at this

end SymPlGH.Paper.Section14Record
