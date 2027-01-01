module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvContents

/-!
# The strings of the items after the move at an unshaded doubled leaf (proof of Lemma 14.23)

The string that an item reads (`Record.itemWord`) is read from the orientation of the crossing with its key among the
trees. After the move (`wlpStep`) the trees are, up to order, those of the record with the new tree of the hub in
place of the old one (`wlpStep_rtrees_perm`); the new tree of the hub has the crossings of the old one except that by
`U` (`hubAfter_invOf`), and a key stands in one tree at most. So every item whose key is not that of `U` reads the
same string after the move (`wlpStep_itemWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {lk : LeafEmission} {r r' : Record} {d : ℕ} {K : RecordKit} {letters : List ℕ}
  {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt letters bank Gen}

mutual
theorem RTree.key_mem_of_invOf (κ : ℕ) : ∀ (t : RTree) (b : Bool), t.invOf κ = some b → κ ∈ t.keys
  | .equality cs, b, h => RForest.key_mem_of_invOf κ cs b h
  | .crossing k p inv c, b, h => by
    simp only [RTree.invOf] at h
    simp only [RTree.keys, List.mem_cons]
    by_cases e : k = κ
    · exact Or.inl e.symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false e)] at h; exact Or.inr (RTree.key_mem_of_invOf κ c b h)
  | .readout _ _ _ _, b, h => by simp [RTree.invOf] at h
  | .corner _, b, h => by simp [RTree.invOf] at h

theorem RForest.key_mem_of_invOf (κ : ℕ) : ∀ (cs : RForest) (b : Bool), RForest.invOf κ cs = some b → κ ∈ cs.keys
  | .nil, b, h => by simp [RForest.invOf] at h
  | .cons t rest, b, h => by
    simp only [RForest.invOf] at h
    simp only [RForest.keys, List.mem_append]
    cases ht : RTree.invOf κ t with
    | some b' => exact Or.inl (RTree.key_mem_of_invOf κ t b' ht)
    | none =>
      rw [ht] at h
      exact Or.inr (RForest.key_mem_of_invOf κ rest b (by simpa using h))
end

/-- At most one tree of a list with distinct keys has a crossing with a given key. -/
theorem reduceOption_invOf_length (κ : ℕ) :
    ∀ (l : List RTree), (l.flatMap RTree.keys).Nodup → ((l.map (RTree.invOf κ)).reduceOption).length ≤ 1
  | [], _ => by simp [List.reduceOption]
  | t :: l, h => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨-, h₂, hdis⟩ := h
    have ih := reduceOption_invOf_length κ l h₂
    cases ht : RTree.invOf κ t with
    | none => rw [List.map_cons, ht, List.reduceOption_cons_of_none]; exact ih
    | some b =>
      rw [List.map_cons, ht, List.reduceOption_cons_of_some]
      have hκ := RTree.key_mem_of_invOf κ t b ht
      have hnil : (l.map (RTree.invOf κ)).reduceOption = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro b' hb'
        rw [List.reduceOption_mem_iff, List.mem_map] at hb'
        obtain ⟨u, hu, hub⟩ := hb'
        exact hdis κ hκ κ (List.mem_flatMap.mpr ⟨u, hu, RTree.key_mem_of_invOf κ u b' hub⟩) rfl
      rw [hnil]; simp

theorem headD_eq_of_perm_length_le {α : Type} {l₁ l₂ : List α} (hp : l₁.Perm l₂) (h : l₁.length ≤ 1) (x : α) :
    l₁.headD x = l₂.headD x := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rw [List.Perm.nil_eq hp]
  · rw [List.perm_singleton.mp hp.symm]
  · simp at h

/-- The orientation of a key among the trees of a list with distinct keys does not depend on their order. -/
theorem invOf_headD_perm (κ : ℕ) {l₁ l₂ : List RTree} (hp : l₁.Perm l₂) (h : (l₁.flatMap RTree.keys).Nodup) :
    ((l₁.map (RTree.invOf κ)).reduceOption).headD false = ((l₂.map (RTree.invOf κ)).reduceOption).headD false := by
  refine headD_eq_of_perm_length_le ?_ (reduceOption_invOf_length κ l₁ h) false
  unfold List.reduceOption
  exact (hp.map _).filterMap _

/-- **The new tree of the hub has the crossings of the old one other than that by `U`.** -/
theorem hubAfter_invOf {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest} {t : RTree}
    (hs : hubSplit t = some (U, cz, th)) (ro : Option (ℕ × ℕ × ℕ)) (κ : ℕ) (hκ : κ ∉ leafUKey U) :
    (hubAfter ro th).invOf κ = t.invOf κ := by
  have hX : t.invOf κ = RForest.invOf κ th := (leafHub_rest hs).2.2.2.2.2.2.2.2 κ hκ
  rw [hX]
  rcases hubAfter_cases ro th with ⟨key, k, p, -, rfl, e⟩ | ⟨key, k, p, -, e⟩ | ⟨-, u, rfl, e⟩ | ⟨-, e⟩
  · rw [e]; simp [RTree.invOf, RForest.invOf]
  · rw [e]; simp [RTree.invOf, RForest.invOf]
  · rw [e]; simp [RForest.invOf]
  · rw [e]; rfl

/-- **An item whose key is not that of `U` reads the same string after the move.** -/
theorem wlpStep_itemWord (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hT : LeafTrees r d)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) {it : RItem}
    (hκ : it.side.isSome → it.key ∉ leafUKey U) (hn : it.node < r.program.length) :
    r'.itemWord it = r.itemWord it := by
  obtain ⟨-, -, -, -, -, -, -, ⟨more, hm⟩, -⟩ := wlpStep_parts h
  cases hsd : it.side with
  | none =>
    unfold Record.itemWord
    rw [hsd, hm]
    exact WordProgram.word_append _ _ hn
  | some b =>
    have hκ' := hκ (by rw [hsd]; rfl)
    have hp := hT.perm hI h hs
    have hinv : ((r'.rtrees.map (RTree.invOf it.key)).reduceOption.headD false) =
        ((r.rtrees.map (RTree.invOf it.key)).reduceOption.headD false) := by
      rw [invOf_headD_perm it.key hp hI.keysNodup, wlpStep_rtrees h hs, List.map_cons, List.map_cons,
        hubAfter_invOf hs _ _ hκ']
    unfold Record.itemWord
    rw [hinv, hm, hsd]
    cases b <;> simp only [crossWord, WordProgram.word_append _ _ hn]

/-- No item of a face other than the bigon and the face beyond is a side of `U`. -/
theorem leafOther_not_U (hI : StageInv K letters r) {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U)
    {it : RItem} (hit : it ∈ r.leafOther d) : it.side.isSome → it.key ∉ leafUKey U := by
  intro hside hk
  rcases U with _ | ⟨k, p, inv⟩
  · simp [leafUKey] at hk
  · simp only [leafUKey, List.mem_singleton] at hk
    have hnd := items_blocks_nodup hI hF
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hside
    have e : RItem.ks it = RItem.ks ⟨k, some b, p⟩ := by simp [RItem.ks, hk, hb]
    cases b
    · exact ne_of_mem_append_nodup hnd (List.mem_append_left _ (List.mem_map_of_mem hit))
        (List.mem_append_right _ (List.mem_map_of_mem (by simp [leafNear]))) e
    · exact ne_of_mem_append_nodup (List.nodup_append.mp hnd).1 (List.mem_map_of_mem hit)
        (List.mem_map_of_mem (hF.far_mem _ (by simp [leafFar]))) e

/-- **The letters of an untouched face after the move**: its content and the strings of its items do not change. -/
theorem wlpStep_contentLetters_other (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hT : LeafTrees r d)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U)
    (hK : K.DetachedLocal) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hd : d ∉ f.1)
    (hk : r.graph.leafKi d ∉ f.1) :
    (nodeValue K r' f.2.2).tgt.map (fun a => K.A.dim a.1) =
      (Record.faceReading f).flatMap fun it => (r'.itemWord it).map fun a => K.A.dim a.1 := by
  obtain ⟨-, -, -, -, -, -, -, hprog, hex, -⟩ := wlpStep_parts h
  have hE : r.Extends r' := ⟨hprog, hex⟩
  obtain ⟨its, hl, -⟩ := hI.contentItems f hf
  rw [nodeValue_extend hK hE hI.backward hI.exprsBelow _ (exprLegs_lt_of_some hl), hI.contentLetters f hf]
  refine List.flatMap_congr fun it hit => ?_
  have hO : it ∈ r.leafOther d := by
    unfold Record.leafOther
    refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hk)),
      ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hd))]
    exact (flatten_reverse_perm _).subset hit
  rw [wlpStep_itemWord hI h hT hs (leafOther_not_U hI hF hO)
    (allItems_node_lt hI it (mem_allItems_of_face hf hit))]

end SymPlGH.Paper.Section14Record
