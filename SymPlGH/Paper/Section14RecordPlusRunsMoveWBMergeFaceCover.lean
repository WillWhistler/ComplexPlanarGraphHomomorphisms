module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCoverFace
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageInv

/-!
# The merge keeps the cover of the faces (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

After the merge with the dead root closed (`Record.mergeCloseRoot`):

* the merged face reads `U a V`, or `U V'` once the dead root is closed, and every other face keeps the reading and
  the content of a face of the record before the merge other than the face beyond and the disk
  (`Record.mergeOp_face_skip`, `Record.mergeCloseRoot_face_at`): the face `skipIdx fD j`;
* every key of an item of the record after the merge keeps its crossings, readout leaves and orientations against
  the record before it with the program of the merge (`sideAgree_mergeCloseRoot`);
* so the occurrences in the ports of the merged content stand at the sides of its reading or at old occurrences of the
  merged content (the reading of the five steps of the merge), and those of every other face stand where they stood
  before the merge (`faceCover_mergeCloseRoot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The faces after the merge -/

section Faces

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The faces after the merge**: the face `j` other than the merged face has the entries and the content of the
face `skipIdx fD j` before the merge, other than the face beyond and the disk. -/
theorem Record.mergeOp_face_skip (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    {j : ℕ} (hj : j < (r.mergeOp i vis ops).faces.length) (hjB : j ≠ r.mgFaceIdx i) :
    ∃ hj' : skipIdx (r.faceIdx i) j < r.faces.length, skipIdx (r.faceIdx i) j ≠ r.faceIdx (r.graph.mgKz i) ∧
      ((r.mergeOp i vis ops).faces[j]'hj).2.1 = (r.faces[skipIdx (r.faceIdx i) j]'hj').2.1 ∧
      ((r.mergeOp i vis ops).faces[j]'hj).2.2 = (r.faces[skipIdx (r.faceIdx i) j]'hj').2.2 := by
  obtain ⟨cD, c, hfe⟩ := Record.mergeOp_faces_r hK hdim PL ops M hbl hS hF hsh
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set fD := r.faceIdx i with hfD
  have hBD : fB ≠ fD := hsh.fB_ne
  set j' := skipIdx fD j with hj'
  have hlen : (r.mergeOp i vis ops).faces.length + 1 = r.faces.length := by
    rw [hfe, List.length_map, List.length_eraseIdx_of_lt (by simpa using hsh.fD_lt)]
    simp only [List.length_modify]
    have := hsh.fD_lt; omega
  have hj'lt : j' < r.faces.length := by rw [hj']; unfold skipIdx; split <;> omega
  have hj'D : j' ≠ fD := skipIdx_ne fD j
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
    rw [hj']; unfold skipIdx; split <;> rfl
  rw [e2, List.getElem?_modify, List.getElem?_modify, List.getElem?_modify, List.getElem?_eq_getElem hj'lt] at e1
  simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at e1
  have hjf : j' ≠ fB := by
    intro h; apply hjB
    have h' : skipIdx fD j = skipIdx fD (r.mgFaceIdx i) := by rw [← hj', h, skipIdx_mgFaceIdx r i hBD]
    exact skipIdx_injective fD h'
  have hfB' : fB ≠ j' := Ne.symm hjf
  have hfD' : fD ≠ j' := Ne.symm hj'D
  simp only [hfB', hfD', ite_false] at e1
  rw [← e1]
  exact ⟨hj'lt, hjf, rfl, rfl⟩

/-- **The faces after the merge with the dead root closed**: the merged face reads `U a V`, or `U V'` when the dead
root is closed (`V = a' V'`, `a'` the far side of the root crossing); every other face has the reading and the
content of a face of the record before the merge other than the face beyond and the disk. -/
theorem Record.mergeCloseRoot_face_at (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) {j : ℕ} (hj : j < (r.mergeCloseRoot ops i vis).faces.length) :
    (j = r.mgFaceIdx i →
      ((∀ ρ, r.mgRoot i vis = some ρ → ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves ≠ 0) →
        Record.faceReading ((r.mergeCloseRoot ops i vis).faces[j]'hj) =
          r.mgU i ++ rootItems (r.mgRoot i vis) ++ r.mgV i vis) ∧
      ∀ (ρ : ℕ × ℕ × Bool) (V' : List RItem), r.mgRoot i vis = some ρ →
        ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0 → r.mgV i vis = ⟨ρ.1, some true, ρ.2.1⟩ :: V' →
        Record.faceReading ((r.mergeCloseRoot ops i vis).faces[j]'hj) = r.mgU i ++ V') ∧
    (j ≠ r.mgFaceIdx i → ∃ hj' : skipIdx (r.faceIdx i) j < r.faces.length,
      skipIdx (r.faceIdx i) j ≠ r.faceIdx (r.graph.mgKz i) ∧
      ((r.mergeCloseRoot ops i vis).faces[j]'hj).2.1 = (r.faces[skipIdx (r.faceIdx i) j]'hj').2.1 ∧
      ((r.mergeCloseRoot ops i vis).faces[j]'hj).2.2 = (r.faces[skipIdx (r.faceIdx i) j]'hj').2.2) := by
  have hmgF : r.mgFaceIdx i = shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i)) := rfl
  by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    obtain ⟨more, es, c, fs, hshc⟩ := Record.mergeCloseRoot_dead_shape hK hdim PL ops M hbl hS hF hsh ht hρ hd
    obtain ⟨cL, hperm, -⟩ := Record.mergeOp_allItems_perm hK hdim PL ops M hbl hS hF hsh
    have hndM : ((r.mergeOp i vis ops).allItems.map fun i => (i.key, i.side)).Nodup := by
      have := (hperm.map fun i : RItem => (i.key, i.side)).nodup_iff.mpr hS.keyed.1
      rw [List.map_append, List.map_append] at this
      exact this.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
    have hsubr : ∀ it ∈ (r.mergeOp i vis ops).allItems, it ∈ r.allItems := fun it h =>
      hperm.subset (List.mem_append_left _ (List.mem_append_left _ h))
    -- the key of the root crossing is the key of a crossing, not of a readout leaf
    have hκc : ρ.1 ∈ r.crossingKeys := by
      obtain ⟨w, hw, hwi, -⟩ := Record.mgTreeX_mem ht.mem_i
      obtain ⟨body, -, -, hw2, -, -⟩ := ht.treeX w hw hwi
      rw [hρ] at hw2
      refine List.mem_flatMap.mpr ⟨w.2, List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩), ?_⟩
      rw [hw2]; simp [wrapRoot, RTree.crossingKeys]
    have hκr := crossing_not_readout hS.keysNodup hκc
    have hside : ∀ x ∈ (r.mergeOp i vis ops).allItems, x.key = ρ.1 → x.side ≠ none := by
      intro x hx hk hn
      exact hκr (hk ▸ (hS.keyed.2 x (hsubr x hx)).2 hn)
    have hhead := (ht.dead ρ hρ hd).2
    obtain ⟨V', hV⟩ : ∃ V', r.mgV i vis = (RItem.mk ρ.1 (some true) ρ.2.1) :: V' := by
      cases h : r.mgV i vis with
      | nil => rw [h] at hhead; simp at hhead
      | cons a V' => rw [h] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; exact ⟨V', by rw [hhead]⟩
    have hroot : rootItems (r.mgRoot i vis) = [(RItem.mk ρ.1 (some false) ρ.2.1)] := by rw [hρ]; rfl
    have hjBl : (shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i))) < (r.mergeOp i vis ops).faces.length := by
      obtain ⟨fm₁, hfr, -⟩ := Record.mergeOp_faceRot hK hdim PL ops M hbl hS hF hsh
      exact hfr.face
    have hrB := (Record.mergeOp_face_at hK hdim PL ops M hbl hS hF hsh hjBl).1 rfl
    rw [hroot, hV] at hrB
    have e3 : ∀ (X : List RItem) (a b : RItem) (Y : List RItem), X ++ [a] ++ b :: Y = X ++ a :: b :: Y := by
      intros; simp
    rw [e3] at hrB
    have e : r.mergeCloseRoot ops i vis = closeShape (r.mergeOp i vis ops) more es
        (shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i))) c ρ.1 fs
        (rankBelow (ubKeep r.graph i) (r.graph.mgKz i)) := hshc
    have hfa : ∀ k (hk : k < (r.mergeOp i vis ops).faces.length),
        k ≠ (shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i))) →
        ∃ hj' : skipIdx (r.faceIdx i) k < r.faces.length, skipIdx (r.faceIdx i) k ≠ r.faceIdx (r.graph.mgKz i) ∧
          ((r.mergeOp i vis ops).faces[k]'hk).2.1 = (r.faces[skipIdx (r.faceIdx i) k]'hj').2.1 ∧
          ((r.mergeOp i vis ops).faces[k]'hk).2.2 = (r.faces[skipIdx (r.faceIdx i) k]'hj').2.2 :=
      fun k hk hne => Record.mergeOp_face_skip hK hdim PL ops M hbl hS hF hsh hk hne
    rw [hmgF]
    generalize hjB : (shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i))) = jB at hjBl hrB hfa e ⊢
    generalize hMr : r.mergeOp i vis ops = Mr at *
    have hfl : (Mr.faces.flatMap fun f => f.2.1.flatten.map fun i => (i.key, i.side)).Nodup := by
      have e' : (Mr.faces.flatMap fun f => f.2.1.flatten.map fun i => (i.key, i.side)) =
          Mr.allItems.map fun i => (i.key, i.side) := by
        show _ = (Mr.faces.flatMap fun f => f.2.1.flatten).map _
        rw [List.map_flatMap]
      rw [e']; exact hndM
    have hnB : ((Record.faceReading (Mr.faces[jB]'hjBl)).map fun i => (i.key, i.side)).Nodup :=
      ((reading_perm_flatten_mg _).map _).nodup_iff.mpr
        (flatMap_nodup_piece hfl (List.getElem_mem hjBl))
    have hmemF : ∀ k (hk : k < Mr.faces.length), ∀ x ∈ Record.faceReading (Mr.faces[k]'hk), x ∈ Mr.allItems :=
      fun k hk x hx => mem_allItems_of_reading_mg (List.getElem_mem hk) hx
    -- the items of the other faces do not have the key of the root crossing
    have hother : ∀ k (hk : k < Mr.faces.length), k ≠ jB → ∀ x ∈ Record.faceReading (Mr.faces[k]'hk),
        x.key ≠ ρ.1 := by
      intro k hk hkB x hx hkx
      have hs := hside x (hmemF k hk x hx) hkx
      have hxk : (x.key, x.side) ∈ (fun f : List ℕ × List (List RItem) × ℕ =>
          f.2.1.flatten.map fun i => (i.key, i.side)) (Mr.faces[k]'hk) :=
        List.mem_map.mpr ⟨x, (reading_perm_flatten_mg _).subset hx, rfl⟩
      refine piece_not_mem_mg hfl hk hjBl hkB hxk ?_
      have : (x.key, x.side) ∈ (Record.faceReading (Mr.faces[jB]'hjBl)).map fun i => (i.key, i.side) := by
        rw [hrB, hkx]
        rcases hxs : x.side with _ | ⟨_ | _⟩
        · exact absurd hxs hs
        · simp
        · simp
      exact List.mem_map.mpr (by
        obtain ⟨y, hy, e⟩ := List.mem_map.mp this
        exact ⟨y, (reading_perm_flatten_mg _).subset hy, e⟩)
    -- the merged face: `U` and `V'` do not have the key of the root crossing
    have hUV : ∀ x ∈ r.mgU i ++ V', x.key ≠ ρ.1 := by
      intro x hx hkx
      have hxM : x ∈ Mr.allItems := hmemF jB hjBl x (by
        rw [hrB]; rcases List.mem_append.mp hx with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      have hs := hside x hxM hkx
      rw [hrB] at hnB
      simp only [List.map_append, List.map_cons] at hnB
      have h1 := List.nodup_middle.mp hnB
      rw [List.nodup_cons] at h1
      have h2 := List.nodup_middle.mp h1.2
      rw [List.nodup_cons] at h2
      have hxU : (x.key, x.side) ∈ (r.mgU i).map (fun i => (i.key, i.side)) ∨
          (x.key, x.side) ∈ V'.map (fun i => (i.key, i.side)) := by
        rcases List.mem_append.mp hx with h | h
        · exact Or.inl (List.mem_map.mpr ⟨x, h, rfl⟩)
        · exact Or.inr (List.mem_map.mpr ⟨x, h, rfl⟩)
      rcases hxs : x.side with _ | ⟨_ | _⟩
      · exact hs hxs
      · apply h1.1
        rw [hkx, hxs] at hxU
        rcases hxU with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      · apply h2.1
        rw [hkx, hxs] at hxU
        rcases hxU with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
    have hjM : j < Mr.faces.length := by
      have : (r.mergeCloseRoot ops i vis).faces.length = Mr.faces.length := by
        rw [e]; show ((Mr.faces.modify jB _).map _).length = _; simp
      omega
    have hZj : (r.mergeCloseRoot ops i vis).faces[j]'hj = ((Mr.faces[j]'hjM).1,
        (Mr.faces[j]'hjM).2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)),
        if jB = j then c else (Mr.faces[j]'hjM).2.2) := by
      simp only [e, closeShape, List.getElem_map, List.getElem_modify]
      split <;> rfl
    refine ⟨fun hjj => ⟨fun hl => absurd hd (hl ρ hρ), fun ρ' V'' hρ' _ hV'' => ?_⟩, fun hjj => ?_⟩
    · subst j
      rw [hρ] at hρ'
      cases hρ'
      rw [hV] at hV''
      have h_vv : V'' = V' := (List.cons.inj hV'').2.symm
      subst h_vv
      rw [hZj, reading_filter_mg]
      have hrB' := hrB; unfold Record.faceReading at hrB'; rw [hrB']
      simp only [List.filter_append, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ite_false]
      rw [List.filter_eq_self.mpr (fun x hx => by simpa using hUV x (List.mem_append_left _ hx)),
        List.filter_eq_self.mpr (fun x hx => by simpa using hUV x (List.mem_append_right _ hx))]
    · obtain ⟨hj', h1, e1, e2⟩ := hfa j hjM hjj
      have hfil : (Mr.faces[j]'hjM).2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)) =
          (Mr.faces[j]'hjM).2.1 := by
        conv_rhs => rw [← List.map_id (Mr.faces[j]'hjM).2.1]
        refine List.map_congr_left fun en hen => List.filter_eq_self.mpr fun x hx => ?_
        have := hother j hjM hjj x (by
          unfold Record.faceReading
          exact List.mem_flatten.mpr ⟨en, List.mem_reverse.mpr hen, hx⟩)
        simpa using this
      refine ⟨hj', h1, ?_, ?_⟩
      · rw [hZj]; simp only; rw [hfil, e1]
      · rw [hZj]; simp only [Ne.symm hjj, ite_false]; exact e2
  · have hl := Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
    have hjM : j < (r.mergeOp i vis ops).faces.length := by rw [← hl]; exact hj
    have hfa := Record.mergeOp_face_at hK hdim PL ops M hbl hS hF hsh hjM
    have hgetj : (r.mergeCloseRoot ops i vis).faces[j]'hj = (r.mergeOp i vis ops).faces[j]'hjM :=
      List.getElem_of_eq (congrArg Record.faces hl) hj
    refine ⟨fun hjj => ⟨fun _ => by rw [hgetj]; exact hfa.1 hjj,
      fun ρ V' hρ hd _ => absurd ⟨ρ, hρ, hd⟩ hdead⟩, fun hjj => ?_⟩
    obtain ⟨hj', h1, e1, e2⟩ := Record.mergeOp_face_skip hK hdim PL ops M hbl hS hF hsh hjM hjj
    exact ⟨hj', h1, by rw [hgetj]; exact e1, by rw [hgetj]; exact e2⟩

/-- After the merge with the dead root closed one face fewer. -/
theorem Record.mergeCloseRoot_faces_length
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    {r : Record} {i : ℕ} {vis : Bool} (hsh : MergeContentShape r i vis) :
    (r.mergeCloseRoot ops i vis).faces.length + 1 = r.faces.length := by
  have hM := faces_length_mergeOp ops r i vis hsh.fD_lt
  unfold Record.mergeCloseRoot
  split
  · split
    · rw [rootCloseOp_faces_length]; exact hM
    · exact hM
  · exact hM

end Faces

/-! ## The sides after the merge -/

section Sides

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **Agreement on a key, carried along records with the same trees.** -/
theorem Record.SideAgree.trans_trees {a a' b c d : Record} {κ : ℕ} (h₁ : Record.SideAgree a b κ)
    (h₂ : Record.SideAgree c d κ) (hcb : c.trees = b.trees) (ha : a'.trees = a.trees)
    (hp : d.program = a'.program) : Record.SideAgree a' d κ := by
  have hC : ∀ s s' : Record, s.trees = s'.trees → Record.crossingItems s = Record.crossingItems s' := by
    intro s s' h; unfold Record.crossingItems; rw [h]
  have hR : ∀ s s' : Record, s.trees = s'.trees → Record.readoutItems s = Record.readoutItems s' := by
    intro s s' h; unfold Record.readoutItems; rw [h]
  have hD : ∀ s s' : Record, s.trees = s'.trees → ∀ c, Record.sideDual s κ c = Record.sideDual s' κ c := by
    intro s s' h c; unfold Record.sideDual Record.crossingInvs; rw [h]
  refine ⟨hp, fun p => ?_, fun p e => ?_, fun c' => ?_⟩
  · rw [h₂.cross, hC c b hcb, h₁.cross, hC a' a ha]
  · rw [h₂.read, hR c b hcb, h₁.read, hR a' a ha]
  · rw [h₂.dual, hD c b hcb, h₁.dual, hD a' a ha]

/-- An item of a record names a crossing or a readout leaf of its trees. -/
theorem Record.item_named {s : Record} (hs : ∀ it ∈ s.allItems, it ∈ s.rtrees.flatMap RTree.ritems)
    {it : RItem} (hit : it ∈ s.allItems) :
    (∃ p, (it.key, p) ∈ Record.crossingItems s) ∨ ∃ p d, (it.key, p, d) ∈ Record.readoutItems s := by
  obtain ⟨t, ht, hti⟩ := List.mem_flatMap.mp (hs it hit)
  obtain ⟨hc, hr⟩ := RTree.ritems_node_mem t hti
  cases hsd : it.side with
  | none =>
    obtain ⟨d, hd⟩ := hr hsd
    exact .inr ⟨it.node, d, List.mem_flatMap.mpr ⟨t, ht, hd⟩⟩
  | some b =>
    exact .inl ⟨it.node, List.mem_flatMap.mpr ⟨t, ht, hc (by rw [hsd]; rfl)⟩⟩

/-- **Every key of an item after the merge with the dead root closed keeps its side letters**, against the record
before the merge with the program after it. -/
theorem sideAgree_mergeCloseRoot (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) (hSR : StageInv K letters (r.mergeCloseRoot ops i vis)) {it : RItem}
    (hit : it ∈ (r.mergeCloseRoot ops i vis).allItems) :
    Record.SideAgree ({ r with program := (r.mergeCloseRoot ops i vis).program } : Record)
      (r.mergeCloseRoot ops i vis) it.key := by
  have hk : (r.trees.flatMap RTree.keys).Nodup := hS.keysNodup
  have hnm := Record.item_named hSR.itemsOfTrees hit
  have hkey : it.key ∈ (r.mergeCloseRoot ops i vis).trees.flatMap RTree.keys := by
    rcases hnm with ⟨p, hp⟩ | ⟨p, d, hp⟩
    · obtain ⟨t, ht', hx⟩ := List.mem_flatMap.mp hp
      exact List.mem_flatMap.mpr ⟨t, ht', RTree.crossingsKN_keys t _ hx⟩
    · obtain ⟨t, ht', hx⟩ := List.mem_flatMap.mp hp
      exact List.mem_flatMap.mpr ⟨t, ht', RTree.readoutsKND_keys t _ hx⟩
  by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    have hZ := Record.mergeCloseRoot_dead r ops i vis hρ hd
    set Mr := r.mergeOp i vis ops with hMr
    set v := rankBelow (ubKeep r.graph i) (r.graph.mgKz i) with hv
    set ρ' : ℕ × ℕ × Bool := (ρ.1, ρ.2.1, r.itemInv ⟨ρ.1, some true, ρ.2.1⟩) with hρ'
    obtain ⟨hvm, hvt⟩ := Record.mergeOp_vertex_kz hK hdim PL ops M hbl hS hF hsh ht
    have hkeys : ((r.mgTreeX i).dropAt (r.mgRoot i vis).isSome (r.mgKzN i)).keys = [ρ.1] := by
      rw [hρ]; exact (ht.dead ρ hρ hd).1
    have hvk : ∀ w ∈ Mr.vertexTrees, w.1 = v → ∀ k ∈ w.2.keys, k = ρ'.1 := by
      intro w hw hw1 k hk'
      rw [hvt w hw hw1, hkeys] at hk'
      exact List.mem_singleton.mp hk'
    have hκv : ∃ w ∈ Mr.vertexTrees, w.1 = v ∧ ρ'.1 ∈ w.2.keys :=
      ⟨_, hvm, rfl, by rw [hkeys]; exact List.mem_singleton_self _⟩
    have hkM : (Mr.trees.flatMap RTree.keys).Nodup :=
      (Record.mergeOp_stageTrees hK hdim PL ops M hbl hS hF hsh ht).2.2.1
    rw [hZ] at hnm hkey ⊢
    have hne : it.key ≠ ρ'.1 := fun h =>
      rootClose_gone_absent Mr _ _ v ρ' hkM hκv (h ▸ hkey)
    have hg : ¬ r.MgGone i (r.mgRoot i vis) it.key := by
      intro hg
      obtain ⟨g1, g2⟩ := mergeOp_gone_items K ops r i vis ht.dropped hk hg
      rcases hnm with ⟨p, hp⟩ | ⟨p, d, hp⟩
      · exact g1 p (crossingItems_rootCloseOp_sub Mr _ _ v ρ' hvk hp)
      · exact g2 p d (readoutItems_rootCloseOp_sub Mr _ _ v ρ' hvk hp)
    exact Record.SideAgree.trans_trees (sideAgree_mergeOp K ops r i vis ht.dropped hk hg)
      (sideAgree_rootCloseOp Mr _ _ v ρ' hvk hkM hne) rfl rfl rfl
  · have hl := Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
    rw [hl] at hnm ⊢
    have hg : ¬ r.MgGone i (r.mgRoot i vis) it.key := by
      intro hg
      obtain ⟨g1, g2⟩ := mergeOp_gone_items K ops r i vis ht.dropped hk hg
      rcases hnm with ⟨p, hp⟩ | ⟨p, d, hp⟩
      · exact g1 p hp
      · exact g2 p d hp
    exact sideAgree_mergeOp K ops r i vis ht.dropped hk hg

end Sides

/-! ## The cover of the faces -/

section Cover

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- The places of a list of items name the keys of its items. -/
theorem itemSlots_key {r : Record} {l : List RItem} {j κ c k : ℕ}
    (h : (Record.itemSlots Cat r l)[j]? = some (κ, c, k)) : ∃ it ∈ l, it.key = κ := by
  have hm := List.mem_of_getElem? h
  unfold Record.itemSlots at hm
  obtain ⟨it, hit, hx⟩ := List.mem_flatMap.mp hm
  obtain ⟨n, -, hn⟩ := List.mem_map.mp hx
  exact ⟨it, hit, (Prod.mk.inj hn).1⟩

/-- **The merge with the dead root closed keeps the cover of the faces** (proof of Lemma 14.23): the occurrences in
the ports of the merged content stand at the sides of its reading or at old occurrences of the merged content; those
of every other face stand where they stood before the merge. -/
theorem faceCover_mergeCloseRoot (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r₀ : Record} {i : ℕ} {vis : Bool}
    (hl : Cat.WordsListed r₀.program) (hold : Cat.OldWords r₀.program) (hFc : Cat.FlatCat) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hS : StageInv K letters r₀) (hFs : r₀.FormsSound K Kt)
    (hcov : r₀.Covered Cat K) (hsh : MergeContentShape r₀ i vis) (ht : MergeTreeShape r₀ i vis)
    (hSR : StageInv K letters (r₀.mergeCloseRoot ops i vis)) (hc : FaceCover Cat K r₀) :
    FaceCover Cat K (r₀.mergeCloseRoot ops i vis) := by
  set R := r₀.mergeCloseRoot ops i vis with hR
  obtain ⟨o₁, o₂, o₅, o₃, o₆, tB, tD, t₆, hl6, htag, -, -, -, hT6, -, -, -, ⟨Xm, htr, hXl, hXd⟩, hback, ho₆⟩ :=
    Record.mergeFresh ops hl hold hFc hCat hNew hK hS hFs hcov hsh ht hSR.typed hSR.backward hc
  have hext : r₀.Extends R := (Record.nodeTagged_mergeCloseRoot_close Cat K ops hl hold hCat hK hS hFs hcov hsh
    hSR.typed).1
  set r : Record := { r₀ with program := R.program } with hr
  have grow : Record.ProgGrow r₀ r := ⟨hext.program, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r₀ r := ⟨hCat, hNew, hK, hS.growInv, hcov, grow⟩
  have hon := itemsOn_of_wellTyped hS.typed
  -- the keys of the readings after the merge
  have hside : ∀ f, ∀ it ∈ Record.faceReading (R.faces.getD f ([], [], 0)), Record.SideAgree r R it.key :=
    fun f it h => sideAgree_mergeCloseRoot hK hdim PL ops M hbl hS hFs hsh ht hSR (mem_allItems_of_faceReading h)
  intro f hf t hft
  obtain ⟨hA1, hA2⟩ := Record.mergeCloseRoot_face_at hK hdim PL ops M hbl hS hFs hsh ht hf
  by_cases hjj : f = r₀.mgFaceIdx i
  · subst hjj
    rw [hl6] at hft
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hft)
    have hread : Record.faceReading (R.faces.getD (r₀.mgFaceIdx i) ([], [], 0)) = Xm := by
      rw [List.getD_eq_getElem _ _ hf]
      by_cases hdead : ∃ ρ, r₀.mgRoot i vis = some ρ ∧ ((r₀.mgTreeX i).dropAt true (r₀.mgKzN i)).leaves = 0
      · obtain ⟨ρ, hρ, hd⟩ := hdead
        obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.mp fun h => (ho₆.mp h) ρ hρ hd
        obtain ⟨ρ', V', hρ', hV', hX⟩ := hXd t' ht'
        rw [hρ] at hρ'
        cases hρ'
        rw [hX]; exact (hA1 rfl).2 ρ V' hρ hd hV'
      · have ho : o₆ = none := ho₆.mpr fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
        rw [hXl ho]; exact (hA1 rfl).1 fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
    have hslots : Record.readingSlots Cat R (r₀.mgFaceIdx i) = Record.itemSlots Cat r Xm := by
      rw [readingSlots_eq_itemSlots, hread]; rfl
    rw [hslots, htag]
    refine Record.SlotOcc.transfer (s := r) rfl htr.slots ?_ ?_ ?_
    · rw [← hT6, List.length_map, List.length_map]
    · intro j κ c k hj
      obtain ⟨it, hit, rfl⟩ := itemSlots_key hj
      exact hside _ it (by rw [hread]; exact hit)
    · intro q hq hpos L w Rr hW kd hk f' X hX hTq
      by_cases hq0 : q < r₀.program.length
      · have hpos0 : 0 < Record.itemLen Cat r₀ q := by rw [← Record.ProgGrow.itemLen grow hq0]; exact hpos
        have hg : Record.SlotOld Cat K r q (Record.wLetter Cat r q (.content f' X)) := ⟨f', X, hX, fun _ _ => rfl⟩
        obtain ⟨TB, htb, -⟩ := hback q hq0 hpos0 L w Rr kd _ hW hk hg (fun p hp => by
          rw [← occPos_itemLen hq]; exact hTq p (by rw [itemLen_eq_qLen hq]; exact hp))
        refine ⟨r₀.mgFaceIdx i, TB, ⟨hf, ?_⟩, fun p hp => ?_⟩
        · rw [htag]; exact htb.2.2.1
        · rw [List.getElem?_map, occPos_itemLen hq, htb.2.2.2 p (by rw [itemLen_eq_qLen hq] at hp; exact hp)]
          rfl
      · exact absurd hX ((E.absent (Nat.le_of_not_gt hq0) hq).2 _)
  · obtain ⟨hj', -, e1, e2⟩ := hA2 hjj
    set j' := skipIdx (r₀.faceIdx i) f with hj'd
    have hj'r : j' < r.faces.length := hj'
    have hcf : Record.faceContent R f = Record.faceContent r j' := by
      unfold Record.faceContent
      rw [List.getD_eq_getElem _ _ hf, List.getD_eq_getElem _ _ hj'r, e2]
    have hread : Record.faceReading (R.faces.getD f ([], [], 0)) =
        Record.faceReading (r.faces.getD j' ([], [], 0)) := by
      rw [List.getD_eq_getElem _ _ hf, List.getD_eq_getElem _ _ hj'r]
      unfold Record.faceReading; rw [e1]
    have hmem : r₀.faces[j']'hj' ∈ r₀.faces := List.getElem_mem _
    obtain ⟨its, hits, -⟩ := hS.contentItems _ hmem
    have hlt : Record.faceContent r j' < r₀.exprs.length := by
      have h := Record.exprLegs_lt hits
      have e : Record.faceContent r j' = (r₀.faces[j']'hj').2.2 := by
        unfold Record.faceContent; exact congrArg (fun x => x.2.2) (List.getD_eq_getElem _ _ hj'r)
      rw [e]; exact h
    have hlegR : R.exprLegs K (Record.faceContent r j') = r.exprLegs K (Record.faceContent r j') := by
      rw [exprLegs_extend hK hext hS.backward hS.exprsBelow hon _ hlt,
        exprLegs_extend hK (Record.ProgGrow.extends grow) hS.backward hS.exprsBelow hon _ hlt]
    have htagO : Record.nodeTagged Cat K R (Record.faceContent R f) =
        Record.nodeTagged Cat K r (Record.faceContent r j') := by
      rw [hcf, nodeTagged_extend_stage hCat hK hS hcov hext hlt]
      exact (E.taggedAll _).symm
    rw [hcf, hlegR] at hft
    have hcr := E.face_cover hc j' hj'r t hft
    have hslots : Record.readingSlots Cat R f = Record.readingSlots Cat r j' := by
      rw [readingSlots_eq_itemSlots, readingSlots_eq_itemSlots, hread]; rfl
    rw [hslots, htagO]
    refine Record.SlotOcc.transfer (s := r) rfl hcr (by rw [List.length_map, List.length_map]) ?_ ?_
    · intro j κ c k hj
      rw [readingSlots_eq_itemSlots] at hj
      obtain ⟨it, hit, rfl⟩ := itemSlots_key hj
      exact hside f it (by rw [hread]; exact hit)
    · intro q hq hpos L w Rr hW kd hk f' X hX hTq
      have hff : f' = j' := by
        have h1 := hTq 0 hpos
        rw [List.getElem?_map] at h1
        obtain ⟨z, -, he⟩ := Option.map_eq_some_iff.mp h1
        simp only [Record.wLetter, WPos.content.injEq] at he
        exact he.1.symm
      subst hff
      refine ⟨f, X, ⟨hf, ?_⟩, fun p hp => ?_⟩
      · rw [htagO]; exact hX.2
      · have h1 := hTq p hp
        rw [List.getElem?_map] at h1 ⊢
        obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.mp h1
        simp only [Record.wLetter, WPos.content.injEq] at he
        rw [hz, he.2]
        rfl

end Cover

end SymPlGH.Paper.Section14Record
