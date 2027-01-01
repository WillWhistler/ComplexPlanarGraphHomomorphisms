module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageAssemble

/-!
# The unshaded bigon on records: the invariants between the stages after the merge (Theorem 14.10)

The merge with the dead root closed (`Record.mergeCloseRoot`) keeps the invariants between the stages
(`Record.mergeCloseRoot_stageInv`), when the pairing of the darts is an involution: the trees, stretches and darts of
the faces; the items naming the trees and the entries starting with their stretches; the invariants of the expressions
and forms; the contents spelling their readings, the merged face reading `U a V`, or `U V'` once the dead root is
closed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem piece_not_mem_mg {α β : Type} {l : List α} {f : α → List β} (h : (l.flatMap f).Nodup) {j k : ℕ}
    (hj : j < l.length) (hk : k < l.length) (hjk : j ≠ k) {x : β} (hx : x ∈ f (l[j]'hj)) : x ∉ f (l[k]'hk) := by
  have hp := perm_flatMap_eraseIdx' f l hk
  have hnd := hp.nodup_iff.mpr h
  have hm : x ∈ (l.eraseIdx k).flatMap f :=
    List.mem_flatMap.mpr ⟨l[j]'hj, List.mem_eraseIdx_iff_getElem.mpr ⟨j, hj, hjk, rfl⟩, hx⟩
  exact List.disjoint_of_nodup_append hnd hm

theorem reading_filter_mg (a : List ℕ) (E : List (List RItem)) (c : ℕ) (p : RItem → Bool) :
    Record.faceReading (a, E.map (List.filter p), c) = (E.reverse.flatten).filter p := by
  unfold Record.faceReading
  simp only [List.filter_flatten, List.map_reverse]

theorem reading_perm_flatten_mg (f : List ℕ × List (List RItem) × ℕ) :
    (Record.faceReading f).Perm f.2.1.flatten := by
  unfold Record.faceReading; exact (List.reverse_perm _).flatten

/-- **The invariants between the stages after the merge with the dead root closed.** -/
theorem Record.mergeCloseRoot_stageInv (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) (hi : i < r.graph.count) (hFi : r.graph.F i < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    StageInv K letters (r.mergeCloseRoot ops i vis) := by
  obtain ⟨tB, tF, tK, tV, tS, tSh, tFa⟩ := Record.mergeCloseRoot_stageTrees hK hdim PL ops M hbl hS hF hsh ht
  obtain ⟨keyed, iot, hsubI, hcross⟩ := Record.mergeCloseRoot_keyed hK hdim PL ops M hbl hS hF hsh ht
  have hE := Record.mergeCloseRoot_entriesStart hK hdim PL ops M hbl hS hF hsh ht hi hFi hRR
  obtain ⟨fm₀, moreC, esC, hpC, hxC, -⟩ := Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  have hpM : (r.mergeOp i vis ops).program = r.program ++ moreC := hpC
  have hxM : (r.mergeOp i vis ops).exprs = r.exprs ++ esC := hxC
  -- the program and the expressions of the record after the merge extend those before it
  have hext : r.Extends (r.mergeCloseRoot ops i vis) := by
    by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
    · obtain ⟨ρ, hρ, hd⟩ := hdead
      obtain ⟨more, es, c, fs, hshc⟩ := Record.mergeCloseRoot_dead_shape hK hdim PL ops M hbl hS hF hsh ht hρ hd
      rw [hshc]
      exact ⟨⟨moreC ++ more, by show (r.mergeOp i vis ops).program ++ more = _; rw [hpM, List.append_assoc]⟩,
        ⟨esC ++ es, by show (r.mergeOp i vis ops).exprs ++ es = _; rw [hxM, List.append_assoc]⟩⟩
    · rw [Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩]
      exact ⟨⟨moreC, hpM⟩, ⟨esC, hxM⟩⟩
  -- the items keep their strings
  have hnode : ∀ it ∈ (r.mergeCloseRoot ops i vis).allItems, it.node < r.program.length := by
    intro it h
    rcases hsubI it h with h' | h'
    · exact allItems_node_lt_mg hS it h'
    · cases hρ : r.mgRoot i vis with
      | none => rw [hρ] at h'; simp [rootItems] at h'
      | some ρ =>
        rw [hρ] at h'
        simp only [rootItems, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at h'
        rw [h']; exact Record.mgRoot_node_lt_st hS hρ
  have hWZ : ∀ it ∈ (r.mergeCloseRoot ops i vis).allItems,
      (r.mergeCloseRoot ops i vis).itemWord it = r.itemWord it := by
    intro it h
    obtain ⟨more, hmore⟩ := hext.program
    exact itemWord_eq_of_sublist hmore hcross (crossInvs_nodup hS.keysNodup) (hnode it h)
      fun hs => (keyed.2 it h).1 hs
  have hWf : ∀ f ∈ (r.mergeCloseRoot ops i vis).faces, ∀ it ∈ Record.faceReading f,
      (r.mergeCloseRoot ops i vis).itemWord it = r.itemWord it := fun f hf it h =>
    hWZ it (mem_allItems_of_reading_mg hf h)
  -- the items of the faces after the merge
  obtain ⟨cL, hperm, -⟩ := Record.mergeOp_allItems_perm hK hdim PL ops M hbl hS hF hsh
  have hndM : ((r.mergeOp i vis ops).allItems.map fun i => (i.key, i.side)).Nodup := by
    have := (hperm.map fun i : RItem => (i.key, i.side)).nodup_iff.mpr hS.keyed.1
    rw [List.map_append, List.map_append] at this
    exact this.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
  have hsubr : ∀ it ∈ (r.mergeOp i vis ops).allItems, it ∈ r.allItems := fun it h =>
    hperm.subset (List.mem_append_left _ (List.mem_append_left _ h))
  have hc : ∀ f ∈ (r.mergeCloseRoot ops i vis).faces, FaceContent K (r.mergeCloseRoot ops i vis) f := by
    by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
    · obtain ⟨ρ, hρ, hd⟩ := hdead
      obtain ⟨gZ, AZ⟩ := Record.mergeCloseRoot_gstate_dead hK hdim PL ops hrot M hbl hS hF hsh ht hρ hd
      obtain ⟨-, AM⟩ := Record.mergeOp_gstate hK hdim PL ops hrot M hbl hS hF hsh
      obtain ⟨more, es, c, fs, hshc⟩ := Record.mergeCloseRoot_dead_shape hK hdim PL ops M hbl hS hF hsh ht hρ hd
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
      -- the merged face after the merge reads `U`, the near and far sides of the root, `V'`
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
      have e : r.mergeCloseRoot ops i vis = closeShape (r.mergeOp i vis ops) more es (shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i))) c ρ.1 fs
          (rankBelow (ubKeep r.graph i) (r.graph.mgKz i)) := hshc
      have hfa : ∀ k (hk : k < (r.mergeOp i vis ops).faces.length), k ≠ (shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i))) →
          ∃ j' : ℕ, ∃ hj' : j' < r.faces.length, j' ≠ r.faceIdx (r.graph.mgKz i) ∧ j' ≠ r.faceIdx i ∧
            ((r.mergeOp i vis ops).faces[k]'hk).2.1 = (r.faces[j']'hj').2.1 ∧
            ((r.mergeOp i vis ops).faces[k]'hk).2.2 = (r.faces[j']'hj').2.2 :=
        fun k hk hne => (Record.mergeOp_face_at hK hdim PL ops M hbl hS hF hsh hk).2 hne
      generalize hjB : (shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i))) = jB at AZ hjBl hrB hfa e
      generalize hMr : r.mergeOp i vis ops = Mr at *
      -- the items of the faces after the merge with their keys and sides
      have hfl : (Mr.faces.flatMap fun f => f.2.1.flatten.map fun i => (i.key, i.side)).Nodup := by
        have e : (Mr.faces.flatMap fun f => f.2.1.flatten.map fun i => (i.key, i.side)) =
            Mr.allItems.map fun i => (i.key, i.side) := by
          show _ = (Mr.faces.flatMap fun f => f.2.1.flatten).map _
          rw [List.map_flatMap]
        rw [e]; exact hndM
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
      intro f hf
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
      have hjM : j < Mr.faces.length := by
        have : (r.mergeCloseRoot ops i vis).faces.length = Mr.faces.length := by
          rw [e]; show ((Mr.faces.modify jB _).map _).length = _; simp
        omega
      have hZj : (r.mergeCloseRoot ops i vis).faces[j]'hj = ((Mr.faces[j]'hjM).1,
          (Mr.faces[j]'hjM).2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)),
          if jB = j then c else (Mr.faces[j]'hjM).2.2) := by
        simp only [e, closeShape, List.getElem_map, List.getElem_modify]
        split <;> rfl
      by_cases hjj : j = jB
      · subst j
        have hread : Record.faceReading ((r.mergeCloseRoot ops i vis).faces[jB]'hj) = r.mgU i ++ V' := by
          rw [hZj, reading_filter_mg]
          have hrB' := hrB; unfold Record.faceReading at hrB'; rw [hrB']
          simp only [List.filter_append, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
            Bool.false_eq_true, if_false]
          rw [List.filter_eq_self.mpr (fun x hx => by simpa using hUV x (List.mem_append_left _ hx)),
            List.filter_eq_self.mpr (fun x hx => by simpa using hUV x (List.mem_append_right _ hx))]
        have AZ' := AZ
        rw [hV, List.tail_cons, ← hread] at AZ'
        exact faceContent_of_faceAt gZ hj AZ' fun it h => hWf _ (List.getElem_mem hj) it h
      · obtain ⟨j', hj', -, -, e1, e2⟩ := hfa j hjM hjj
        have hfil : (Mr.faces[j]'hjM).2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)) =
            (Mr.faces[j]'hjM).2.1 := by
          conv_rhs => rw [← List.map_id (Mr.faces[j]'hjM).2.1]
          refine List.map_congr_left fun en hen => List.filter_eq_self.mpr fun x hx => ?_
          have := hother j hjM hjj x (by
            unfold Record.faceReading
            exact List.mem_flatten.mpr ⟨en, List.mem_reverse.mpr hen, hx⟩)
          simpa using this
        refine faceContent_of_old hS hK hext (List.getElem_mem hj') ?_ ?_ (hWf _ (List.getElem_mem hj))
        · rw [hZj]; simp only; rw [hfil, e1]
        · rw [hZj]; simp only [Ne.symm hjj, if_false]; exact e2
    · have hl := Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
      rw [hl]
      rw [hl] at hWf
      obtain ⟨gM, AM⟩ := Record.mergeOp_gstate hK hdim PL ops hrot M hbl hS hF hsh
      have hextM : r.Extends (r.mergeOp i vis ops) := ⟨⟨moreC, hpM⟩, ⟨esC, hxM⟩⟩
      have hfa := fun k (hk : k < (r.mergeOp i vis ops).faces.length) =>
        Record.mergeOp_face_at hK hdim PL ops M hbl hS hF hsh hk
      generalize hMr : r.mergeOp i vis ops = Mr at *
      intro f hf
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
      have hWM := hWf _ (List.getElem_mem hj)
      by_cases hjj : j = shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i))
      · have hread := (hfa j hj).1 hjj
        rw [← hjj, ← hread] at AM
        exact faceContent_of_faceAt gM hj AM hWM
      · obtain ⟨j', hj', -, -, e1, e2⟩ := (hfa j hj).2 hjj
        exact faceContent_of_old hS hK hextM (List.getElem_mem hj') e1 e2 hWM
  -- the invariants of the expressions
  have g : (r.mergeCloseRoot ops i vis).GState K Kt letters (fun s b => K.bank s (K.wire b))
      (fun v => K.gen v.src v.tgt v.f) := by
    by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
    · obtain ⟨ρ, hρ, hd⟩ := hdead
      exact (Record.mergeCloseRoot_gstate_dead hK hdim PL ops hrot M hbl hS hF hsh ht hρ hd).1
    · rw [Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩]
      exact (Record.mergeOp_gstate hK hdim PL ops hrot M hbl hS hF hsh).1
  exact stageInv_of_parts g tB tF tK tV tS tSh tFa keyed iot hE hc

end SymPlGH.Paper.Section14Record
