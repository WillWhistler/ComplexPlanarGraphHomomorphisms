module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageWords
public import SymPlGH.Paper.Section14RecordMoveShadedInvEntries
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvItems

/-!
# The unshaded bigon on records: the items of the trees after the merge (Theorem 14.10)

The items of the trees after the merge, beside those of the chain of the deleted `P`, are those of the trees before it
(`Record.mergeOp_ritems_perm`): the chain of `P` holds the two sides of the crossing of `P` when it has one, and
nothing else. After the dead root is closed the items of its tree are gone (`Record.mergeCloseRoot_ritems_perm`).
The crossings of the trees after the merge are a sublist of those before it (`Record.mergeCloseRoot_crossInvs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-! ## Items name their keys -/

mutual
theorem RTree.key_of_ritems_mg : ∀ (t : RTree), ∀ it ∈ t.ritems,
    (it.side.isSome → it.key ∈ t.crossingKeys) ∧ (it.side = none → it.key ∈ t.readoutKeys)
  | .equality cs, it, h => RForest.key_of_ritems_mg cs it h
  | .crossing key p inv c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · simp [RTree.crossingKeys]
    · obtain ⟨a, b⟩ := RTree.key_of_ritems_mg c it h
      exact ⟨fun hs => List.mem_cons_of_mem _ (a hs), fun hs => by simpa [RTree.readoutKeys] using b hs⟩
    · simp [RTree.crossingKeys]
  | .readout key _ p _, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp [RTree.readoutKeys]
  | .corner _, it, h => by simp [RTree.ritems] at h

theorem RForest.key_of_ritems_mg : ∀ (cs : RForest), ∀ it ∈ cs.ritems,
    (it.side.isSome → it.key ∈ cs.crossingKeys) ∧ (it.side = none → it.key ∈ cs.readoutKeys)
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    simp only [RForest.crossingKeys, RForest.readoutKeys, List.mem_append]
    rcases h with h | h
    · obtain ⟨a, b⟩ := RTree.key_of_ritems_mg t it h
      exact ⟨fun hs => Or.inl (a hs), fun hs => Or.inl (b hs)⟩
    · obtain ⟨a, b⟩ := RForest.key_of_ritems_mg rest it h
      exact ⟨fun hs => Or.inr (a hs), fun hs => Or.inr (b hs)⟩
end

/-- **The items of a record name its trees** when they are items of its trees. -/
theorem itemsKeyed_of_trees_mg {s : Record} (hnd : (s.allItems.map fun i => (i.key, i.side)).Nodup)
    (hit : ∀ it ∈ s.allItems, it ∈ s.rtrees.flatMap RTree.ritems) : s.ItemsKeyed := by
  refine ⟨hnd, fun it h => ?_⟩
  obtain ⟨t, ht, hi⟩ := List.mem_flatMap.mp (hit it h)
  obtain ⟨a, b⟩ := RTree.key_of_ritems_mg t it hi
  exact ⟨fun hs => List.mem_flatMap.mpr ⟨t, ht, a hs⟩, fun hs => List.mem_flatMap.mpr ⟨t, ht, b hs⟩⟩

/-! ## The chain of the deleted `P` -/

/-- **The chain of the deleted `P`**: the key of its crossing is read by `pKey`; its items are the two sides of that
crossing, none when it is bare. -/
theorem chain_facts {k : ℕ} {body Ar : RTree} {rest : RForest}
    (hb : body = .equality (.cons Ar rest) ∨ body = Ar) (hA : Ar.chainTo k = true) (ρ : Option (ℕ × ℕ × Bool)) :
    (wrapRoot ρ body).pKey ρ.isSome k = Ar.chainKeyOf k ∧
      (∀ x ∈ Ar.ritems, ∃ κ, Ar.chainKeyOf k = some κ ∧ x.key = κ ∧ x.side.isSome = true) := by
  have hbk : body.bodyChainKey k = Ar.chainKeyOf k := by
    rcases RTree.chainTo_shape hA with rfl | ⟨κ, p, i, rfl⟩ <;> rcases hb with rfl | rfl <;> rfl
  refine ⟨?_, fun x hx => ?_⟩
  · cases ρ with
    | none => exact hbk
    | some y => exact hbk
  · rcases RTree.chainTo_shape hA with rfl | ⟨κ, p, i, rfl⟩
    · simp [RTree.ritems] at hx
    · simp only [RTree.ritems, RForest.ritems, List.nil_append, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at hx
      refine ⟨κ, by simp [RTree.chainKeyOf], ?_⟩
      rcases hx with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- The tree of the vertex of `F i` without the bare corner of `Q` has the same items and crossings. -/
theorem dropY_items {k : ℕ} {body : RTree} {rest : RForest}
    (hb : body = .equality (.cons (.corner k) rest) ∨ body = .corner k) :
    (body.dropAt false k).ritems = body.ritems ∧ (body.dropAt false k).crossInvs = body.crossInvs := by
  rcases hb with rfl | rfl
  · simp only [RTree.dropAt, RTree.dropEq, RTree.chainTo, decide_true, if_true, Bool.false_eq_true, if_false]
    rw [(RForest.collapseR_ritems rest).1, RForest.collapseR_crossInvs]
    simp [RTree.ritems, RForest.ritems, RTree.crossInvs, RForest.crossInvs]
  · simp [RTree.dropAt, RTree.dropEq, RTree.chainTo, RTree.ritems, RForest.ritems, RTree.crossInvs,
      RForest.crossInvs]

/-! ## A list with one element changed -/

theorem perm_flatMap_one {α β : Type} (f g : α → List β) (A : List β) (P : α → Prop) [DecidablePred P] :
    ∀ L : List α, (L.filter fun x => decide (P x)).length = 1 → (∀ x ∈ L, P x → (f x ++ A).Perm (g x)) →
      (∀ x ∈ L, ¬ P x → (f x).Perm (g x)) → (L.flatMap f ++ A).Perm (L.flatMap g)
  | [], h, _, _ => by simp at h
  | x :: L, h, h1, h2 => by
    simp only [List.flatMap_cons, List.append_assoc]
    by_cases hx : P x
    · simp only [List.filter_cons, hx, decide_true, if_true, List.length_cons] at h
      have h0 : (L.filter fun x => decide (P x)).length = 0 := by omega
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
      have h : ∀ y ∈ L, ¬ P y := fun y hy => by simpa using h0 y hy
      have hL : (L.flatMap f).Perm (L.flatMap g) := by
        refine List.Perm.flatMap_left _ fun y hy => h2 y (List.mem_cons_of_mem _ hy) (h y hy)
      have := h1 x List.mem_cons_self hx
      refine (List.Perm.append_left _ (hL.append_right A)).trans ?_
      refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
      rw [← List.append_assoc]
      exact this.append_right _
    · simp only [List.filter_cons, hx, decide_false, Bool.false_eq_true, if_false] at h
      exact (h2 x List.mem_cons_self hx).append
        (perm_flatMap_one f g A P L h (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
          fun y hy => h2 y (List.mem_cons_of_mem _ hy))

theorem filter_fst_length_one {α : Type} {L : List (ℕ × α)} (hnd : (L.map Prod.fst).Nodup) {i : ℕ}
    (hi : i ∈ L.map Prod.fst) : (L.filter fun x => decide (x.1 = i)).length = 1 := by
  induction L with
  | nil => simp at hi
  | cons x L ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd hi
    by_cases hx : x.1 = i
    · simp only [List.filter_cons, hx, decide_true, if_true, List.length_cons, Nat.add_eq_right,
        List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
      intro y hy e
      exact hnd.1 (List.mem_map.mpr ⟨y, hy, by rw [e, hx]⟩)
    · simp only [List.filter_cons, hx, decide_false, Bool.false_eq_true, if_false]
      rcases hi with hi | hi
      · exact absurd hi.symm hx
      · exact ih hnd.2 hi

theorem flatMap_filter_eq_of {α β : Type} (p : α → Bool) (h : α → List β) :
    ∀ L : List α, (∀ x ∈ L, p x = false → h x = []) → (L.filter p).flatMap h = L.flatMap h
  | [], _ => rfl
  | x :: L, hL => by
    simp only [List.filter_cons, List.flatMap_cons]
    have ih := flatMap_filter_eq_of p h L fun y hy => hL y (List.mem_cons_of_mem _ hy)
    cases hp : p x
    · simp only [Bool.false_eq_true, if_false, hL x List.mem_cons_self hp, List.nil_append, ih]
    · simp only [if_true, List.flatMap_cons, ih]

/-! ## The trees after the merge -/

theorem Record.mergeOp_trees_split (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) :
    (r.mergeOp i vis ops).trees = (r.vertexTrees.map fun v => (r.mgVertex i (r.mgRoot i vis) v).2) ++
      (r.stretches.filter fun s => ubKeep r.graph i s.1).flatMap (fun s => s.2.map Prod.snd) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hg, hvt, hst, -, -, -, -, -⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  obtain ⟨hV, hSt, -⟩ := Record.mergeOp_trees_eq ops hg hvt hst
  show (r.mergeOp i vis ops).vertexTrees.map Prod.snd ++ (r.mergeOp i vis ops).stretches.flatMap
    (fun s => s.2.map Prod.snd) = _
  rw [hV, hSt]
  simp only [List.map_map, Function.comp_def, List.flatMap_map]

/-- **The items of the trees after the merge**, beside those of the chain of `P` (the two sides of its crossing, when
it has one), are those before it; the crossings after the merge are a sublist of those before it. -/
theorem Record.mergeOp_ritems_perm (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) :
    (∃ A : List RItem, ((r.mergeOp i vis ops).trees.flatMap RTree.ritems ++ A).Perm (r.trees.flatMap RTree.ritems) ∧
      ∀ x ∈ A, ∃ κ, r.mgPKey i vis = some κ ∧ x.key = κ ∧ x.side.isSome = true) ∧
    List.Sublist ((r.mergeOp i vis ops).trees.flatMap RTree.crossInvs) (r.trees.flatMap RTree.crossInvs) := by
  rw [Record.mergeOp_trees_split hK hdim PL ops M hbl hS hF hsh]
  have htr : r.trees = r.vertexTrees.map Prod.snd ++ r.stretches.flatMap (fun s => s.2.map Prod.snd) := rfl
  rw [htr]
  set ρ := r.mgRoot i vis with hρ
  obtain ⟨w, hw, hwi, hwX⟩ := Record.mgTreeX_mem ht.mem_i
  obtain ⟨body, Ar, rest, hw2, hb, hA⟩ := ht.treeX w hw hwi
  obtain ⟨hpk, hAr⟩ := chain_facts hb hA ρ
  have hPK : r.mgPKey i vis = Ar.chainKeyOf (r.mgKzN i) := by
    show (r.mgTreeX i).pKey ρ.isSome (r.mgKzN i) = _
    rw [hwX, hw2]; exact hpk
  have hst : ∀ (h : RTree → List RItem) , ((r.stretches.filter fun s => ubKeep r.graph i s.1).flatMap
      (fun s => s.2.map Prod.snd)).flatMap h = (r.stretches.flatMap (fun s => s.2.map Prod.snd)).flatMap h := by
    intro h
    rw [flatMap_filter_eq_of _ _ _ fun s hs hk => by rw [ht.dropped s hs hk]; rfl]
  have hstC : ((r.stretches.filter fun s => ubKeep r.graph i s.1).flatMap
      (fun s => s.2.map Prod.snd)).flatMap RTree.crossInvs =
      (r.stretches.flatMap (fun s => s.2.map Prod.snd)).flatMap RTree.crossInvs := by
    rw [flatMap_filter_eq_of _ _ _ fun s hs hk => by rw [ht.dropped s hs hk]; rfl]
  have huw : ∀ v ∈ r.vertexTrees, v.1 = i → v = w := fun v hv hvi =>
    List.inj_on_of_nodup_map ht.roots_nodup hv hw (by rw [hvi, hwi])
  refine ⟨⟨Ar.ritems, ?_, fun x hx => ?_⟩, ?_⟩
  · simp only [List.flatMap_append, List.flatMap_map, hst]
    have hv : ((r.vertexTrees.flatMap fun v => (r.mgVertex i ρ v).2.ritems) ++ Ar.ritems).Perm
        (r.vertexTrees.flatMap fun v => v.2.ritems) := by
      refine perm_flatMap_one _ _ _ (fun v : ℕ × RTree => v.1 = i) _
        (filter_fst_length_one ht.roots_nodup ht.mem_i) (fun v hv hvi => ?_) (fun v hv hvi => ?_)
      · rw [huw v hv hvi]
        simp only [Record.mgVertex, hwi, if_true, hw2]
        exact (dropAt_wrapRoot_perm hb hA ρ).1
      · simp only [Record.mgVertex, hvi, if_false]
        split
        · next hF =>
          obtain ⟨body', rest', h1, h2⟩ := ht.treeY v hv hF
          rw [h1, (dropY_items h2).1]
        · exact List.Perm.refl _
    try simp only [Function.comp_def] at hv ⊢
    refine List.Perm.trans ?_ (hv.append_right _)
    simp only [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  · obtain ⟨κ, h1, h2, h3⟩ := hAr x hx
    exact ⟨κ, by rw [hPK, h1], h2, h3⟩
  · simp only [List.flatMap_append, List.flatMap_map, hstC]
    refine List.Sublist.append (flatMap_sublist_pointwise _ fun v hv => ?_) (List.Sublist.refl _)
    simp only [Function.comp_apply, Record.mgVertex]
    split
    · dsimp only; exact RTree.dropAt_crossInvs _ _ _
    · split
      · dsimp only; exact RTree.dropAt_crossInvs _ _ _
      · exact List.Sublist.refl _

end SymPlGH.Paper.Section14Record
