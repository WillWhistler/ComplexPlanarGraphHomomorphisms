module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageKeyed

/-!
# The unshaded bigon on records: the entries start with their stretches after the merge (Theorem 14.10)

When the pairing is an involution on the darts, the mate of a surviving dart survives; the stretch on the edge of a
surviving dart after the merge is the stretch before it, and every entry after the merge with the dead root closed
starts with the items of the stretch on its edge (`Record.mergeCloseRoot_entriesStart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The mate of a surviving dart of the unshaded bigon survives.** -/
theorem ubKeep_R {c : DartCode} {d : ℕ} (hd : d < c.count) (hFd : c.F d < c.count)
    (hRR : ∀ x < c.count, c.R x < c.count ∧ c.R (c.R x) = x) {x : ℕ} (hx : x < c.count)
    (hk : ubKeep c d x = true) : ubKeep c d (c.R x) = true ∧ c.R x < c.count := by
  rw [ubKeep_iff] at hk ⊢
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hk
  refine ⟨⟨fun e => h₃ ?_, fun e => h₄ ?_, fun e => h₁ ?_, fun e => h₂ ?_⟩, (hRR x hx).1⟩
  · rw [← e, (hRR x hx).2]
  · rw [← e, (hRR x hx).2]
  · rw [← (hRR x hx).2, e, (hRR d hd).2]
  · rw [← (hRR x hx).2, e, (hRR _ hFd).2]

theorem lookup_renumber (keep : ℕ → Bool) {β : Type} :
    ∀ (L : List (ℕ × β)) {y : ℕ}, keep y = true →
      ((L.filter fun s => keep s.1).map fun s => (rankBelow keep s.1, s.2)).lookup (rankBelow keep y) = L.lookup y
  | [], _, _ => rfl
  | (a, b) :: L, y, hy => by
    simp only [List.filter_cons]
    cases hk : keep a
    · simp only [Bool.false_eq_true, if_false]
      rw [lookup_renumber keep L hy]
      have hne : (y == a) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; rw [e] at hy; rw [hy] at hk; cases hk
      simp [List.lookup, hne]
    · simp only [if_true, List.map_cons, List.lookup]
      by_cases e : y = a
      · subst e; simp
      · have h1 : (rankBelow keep y == rankBelow keep a) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun h => e (rankBelow_injective keep hy hk h)
        have h2 : (y == a) = false := by simpa using e
        simp only [h1, h2]
        exact lookup_renumber keep L hy

theorem mem_of_lookup_eq_some_mg {β : Type} {d : ℕ} {l : β} : ∀ {L : List (ℕ × β)}, L.lookup d = some l → (d, l) ∈ L
  | [], h => by simp at h
  | (a, b) :: L, h => by
    simp only [List.lookup] at h
    split at h
    · next hh => simp only [beq_iff_eq] at hh; cases h; simp [hh]
    · exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some_mg h)

/-- The keys of the items of a stretch are keys of its hanging trees. -/
theorem key_of_stretchItems {s : Record} {d : ℕ} {it : RItem} (h : it ∈ s.stretchItems d) :
    it.key ∈ (s.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys := by
  unfold Record.stretchItems at h
  cases hl : s.stretches.lookup d with
  | none => rw [hl] at h; simp at h
  | some L =>
    rw [hl] at h
    obtain ⟨t, ht, hi⟩ := List.mem_flatMap.mp h
    refine List.mem_flatMap.mpr ⟨t.2, List.mem_flatMap.mpr ⟨(d, L), mem_of_lookup_eq_some_mg hl,
      List.mem_map.mpr ⟨t, ht, rfl⟩⟩, RTree.key_mem_keys_of_ritems _ it hi⟩

theorem prefix_filter_of {P Q : List RItem} {p : RItem → Bool} (h : P <+: Q) (hp : ∀ x ∈ P, p x = true) :
    P <+: Q.filter p := by
  obtain ⟨T, rfl⟩ := h
  rw [List.filter_append, List.filter_eq_self.mpr hp]
  exact List.prefix_append _ _

/-- **The entries of the shaped record start with their stretches**, when no item of a stretch has the removed key. -/
theorem closeShape_entriesStart {s : Record} (more : WordProgram) (es : List ENode) (j c κ : ℕ) (fs : List BVForm)
    (v : ℕ) (hE : s.EntriesStart) (hk : ∀ d, ∀ it ∈ s.stretchItems d, it.key ≠ κ) :
    (closeShape s more es j c κ fs v).EntriesStart := by
  intro f hf a ha
  obtain ⟨g, hg, e1, e2⟩ := closeShape_mem_faces hf
  rw [e1, e2] at ha
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ha
  have hm' : m < (g.1.zip g.2.1).length := by simpa using hm
  have hz := hE g hg _ (List.getElem_mem hm')
  simp only [List.getElem_zip, List.getElem_map] at hz ⊢
  exact prefix_filter_of hz fun x hx => by simpa using hk _ x hx

/-- The stretch on the edge of a surviving dart after the merge is the stretch before it. -/
theorem Record.mergeOp_stretch (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (hi : i < r.graph.count) (hFi : r.graph.F i < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    {x : ℕ} (hx : x < r.graph.count) (hk : ubKeep r.graph i x = true) :
    (r.mergeOp i vis ops).stretchItems ((r.mergeOp i vis ops).graph.right.getD (rankBelow (ubKeep r.graph i) x) 0) =
      r.stretchItems (r.graph.R x) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hg, hvt, hst, -, -, -, -, -⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  obtain ⟨-, hSt, hG⟩ := Record.mergeOp_trees_eq ops hg hvt hst
  have hR : (r.mergeOp i vis ops).graph.right.getD (rankBelow (ubKeep r.graph i) x) 0 =
      rankBelow (ubKeep r.graph i) (r.graph.R x) := by
    rw [hG, wbCode_right]
    exact (DartCode.restrict_getD r.graph (ubKeep r.graph i) _ _ hx hk).2.1
  rw [hR]
  unfold Record.stretchItems
  rw [hSt, lookup_renumber _ _ (ubKeep_R hi hFi hRR hx hk).1]

/-- **The entries after the merge start with their stretches.** -/
theorem Record.mergeOp_entriesStart (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis)
    (hi : i < r.graph.count) (hFi : r.graph.F i < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    (r.mergeOp i vis ops).EntriesStart := by
  obtain ⟨cD, c, hfe⟩ := Record.mergeOp_faces_r hK hdim PL ops M hbl hS hF hsh
  intro f hf a ha
  rw [hfe] at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  obtain ⟨j, hj, hjD, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hg
  have hjr : j < r.faces.length := by simpa using hj
  -- the face before the merge
  set φ := mergeEntry (r.stretchItems (r.graph.R (r.graph.mgKz i))).length (r.mgRoot i vis)
    ((r.mgTreeX i).pKey (r.mgRoot i vis).isSome (r.mgKzN i)).isSome with hφ
  have hgj : ((((r.faces.modify (r.faceIdx i) (fun f => (f.1, f.2.1, cD))).modify
      (r.faceIdx (r.graph.mgKz i)) (fun f => (f.1, f.2.1, c))).modify (r.faceIdx (r.graph.mgKz i))
        (r.mgFaceB i (r.mgRoot i vis)))[j]'hj).1 = (r.faces[j]'hjr).1 ∧
      ((((r.faces.modify (r.faceIdx i) (fun f => (f.1, f.2.1, cD))).modify
      (r.faceIdx (r.graph.mgKz i)) (fun f => (f.1, f.2.1, c))).modify (r.faceIdx (r.graph.mgKz i))
        (r.mgFaceB i (r.mgRoot i vis)))[j]'hj).2.1 = (if j = r.faceIdx (r.graph.mgKz i) then
          (r.faces[j]'hjr).2.1.modify ((r.faces[j]'hjr).1.idxOf (r.graph.mgKz i)) φ else (r.faces[j]'hjr).2.1) := by
    simp only [List.getElem_modify]
    by_cases hB : r.faceIdx (r.graph.mgKz i) = j
    · subst hB
      have hD : r.faceIdx i ≠ r.faceIdx (r.graph.mgKz i) := Ne.symm hsh.fB_ne
      simp only [if_true, hD, if_false, Record.mgFaceB]
      refine ⟨?_, ?_⟩ <;> first | trivial | rfl
    · have hD : r.faceIdx i ≠ j := Ne.symm hjD
      simp only [hB, hD, if_false, Ne.symm hB, if_false]
      refine ⟨?_, ?_⟩ <;> first | trivial | rfl
  obtain ⟨g1, g2⟩ := hgj
  simp only [renumberFace] at ha ⊢
  rw [g1, g2] at ha
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ha
  have hm' : m < ((r.faces[j]'hjr).1.zip (r.faces[j]'hjr).2.1).length := by
    simp only [List.length_zip, List.length_map] at hm ⊢
    split at hm <;> simpa using hm
  have hm1 : m < (r.faces[j]'hjr).1.length := by simp at hm'; omega
  have hz := hS.entriesStart _ (List.getElem_mem hjr) _ (List.getElem_mem hm')
  simp only [List.getElem_zip] at hz ⊢
  simp only [List.getElem_map]
  have hxm : (r.faces[j]'hjr).1[m] ∈ (r.faces[j]'hjr).1 := List.getElem_mem hm1
  have hxk := ht.kept j hjr hjD _ hxm
  have hxc := hS.facesNodup.2.1 _ (List.getElem_mem hjr) _ hxm
  rw [Record.mergeOp_stretch hK hdim PL ops M hbl hS hF hsh hi hFi hRR hxc hxk]
  split
  · next hB =>
    simp only [List.getElem_modify]
    split
    · next hJ =>
      have hlt : (r.faces[j]'hjr).1.idxOf (r.graph.mgKz i) < (r.faces[j]'hjr).1.length :=
        List.idxOf_lt_length_of_mem (by
          have := hsh.kz_mem; rw [← Record.mgFB_eq vis hsh] at this; subst hB; exact this)
      have e := List.getElem_idxOf hlt
      have hx : (r.faces[j]'hjr).1[m] = r.graph.mgKz i := by subst hJ; exact e
      rw [hx] at hz ⊢
      simp only [hφ, mergeEntry]
      obtain ⟨T, hT⟩ := hz
      have eR : r.graph.right.getD (r.graph.mgKz i) 0 = r.graph.R (r.graph.mgKz i) := rfl
      rw [eR] at hT
      rw [← hT, List.take_left' rfl, List.append_assoc]
      exact List.prefix_append _ _
    · exact hz
  · exact hz

/-- **The entries after the merge with the dead root closed start with their stretches.** -/
theorem Record.mergeCloseRoot_entriesStart (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis)
    (hi : i < r.graph.count) (hFi : r.graph.F i < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    (r.mergeCloseRoot ops i vis).EntriesStart := by
  have hE := Record.mergeOp_entriesStart hK hdim PL ops M hbl hS hF hsh ht hi hFi hRR
  by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    obtain ⟨more, es, c, fs, hshc⟩ := Record.mergeCloseRoot_dead_shape hK hdim PL ops M hbl hS hF hsh ht hρ hd
    have e : r.mergeCloseRoot ops i vis = closeShape (r.mergeOp i vis ops) more es
        (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
          else r.faceIdx (r.graph.mgKz i)) c ρ.1 fs (rankBelow (ubKeep r.graph i) (r.graph.mgKz i)) := hshc
    rw [e]
    refine closeShape_entriesStart _ _ _ _ _ _ _ hE fun d it hit hk => ?_
    obtain ⟨-, -, tK, -⟩ := Record.mergeOp_stageTrees hK hdim PL ops M hbl hS hF hsh ht
    obtain ⟨hmemX, -⟩ := Record.mergeOp_vertex_kz hK hdim PL ops M hbl hS hF hsh ht
    have hsome : (r.mgRoot i vis).isSome = true := by rw [hρ]; rfl
    rw [hsome] at hmemX
    have h1 := key_of_stretchItems hit
    have h2 : ρ.1 ∈ ((r.mergeOp i vis ops).vertexTrees.map Prod.snd).flatMap RTree.keys := by
      refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨_, hmemX, rfl⟩, ?_⟩
      rw [(ht.dead ρ hρ hd).1]; simp
    have tK' : ((r.mergeOp i vis ops).vertexTrees.map Prod.snd ++ (r.mergeOp i vis ops).stretches.flatMap
        (fun s => s.2.map Prod.snd)).flatMap RTree.keys |>.Nodup := tK
    rw [List.flatMap_append] at tK'
    rw [hk] at h1
    exact List.disjoint_of_nodup_append tK' h2 h1
  · have hl : r.mergeCloseRoot ops i vis = r.mergeOp i vis ops :=
      Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
    rw [hl]; exact hE

end SymPlGH.Paper.Section14Record
