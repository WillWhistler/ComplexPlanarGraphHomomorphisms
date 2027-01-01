module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvHubSec

/-!
# The passages of the items before and after the clearing (proof of Lemma 14.23)

The string of an item of a reading is read through the passage of the crossing with its key among the trees of the
record (`Record.itemWord`). With distinct keys the passage is that of the one tree with the key (`invR_eq`); an item
of a tree carries the passage of its crossing (`RTree.invOf_oatoms`). The chains of a cleared tree carry crossings by
the passage only, under fresh keys (`CvChainShape`), so a new item reads its string forwards (`invR_false`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The passage under which a record reads an item. -/
def invR (ts : List RTree) (κ : ℕ) : Bool := ((ts.map (RTree.invOf κ)).reduceOption.headD false)

theorem itemWord_eq_S (r : Record) (it : RItem) :
    r.itemWord it = itemWordS r.program it (invR r.rtrees it.key) := by
  unfold Record.itemWord itemWordS invR
  rfl

mutual
theorem RTree.invOf_mem_keys : ∀ (t : RTree) {κ : ℕ} {v : Bool}, t.invOf κ = some v → κ ∈ t.keys
  | .equality cs, _, _, h => RForest.invOf_mem_keys cs h
  | .crossing key _ _ c, κ, v, h => by
    simp only [RTree.invOf] at h
    split at h
    · next e => simp [RTree.keys, e]
    · exact List.mem_cons_of_mem _ (RTree.invOf_mem_keys c h)
  | .readout _ _ _ _, _, _, h => by simp [RTree.invOf] at h
  | .corner _, _, _, h => by simp [RTree.invOf] at h

theorem RForest.invOf_mem_keys : ∀ (cs : RForest) {κ : ℕ} {v : Bool}, cs.invOf κ = some v → κ ∈ cs.keys
  | .nil, _, _, h => by simp [RForest.invOf] at h
  | .cons t rest, κ, v, h => by
    simp only [RForest.invOf] at h
    cases ht : RTree.invOf κ t with
    | some w => exact List.mem_append_left _ (RTree.invOf_mem_keys t ht)
    | none =>
      rw [ht] at h
      exact List.mem_append_right _ (RForest.invOf_mem_keys rest h)
end

theorem RTree.cvInvOf_none {t : RTree} {κ : ℕ} (h : κ ∉ t.keys) : t.invOf κ = none := by
  cases hv : t.invOf κ with
  | none => rfl
  | some v => exact absurd (RTree.invOf_mem_keys t hv) h

theorem RForest.cvInvOf_none {cs : RForest} {κ : ℕ} (h : κ ∉ cs.keys) : cs.invOf κ = none := by
  cases hv : cs.invOf κ with
  | none => rfl
  | some v => exact absurd (RForest.invOf_mem_keys cs hv) h

/-- **With distinct keys, a record reads an item through the one tree with its key.** -/
theorem invR_eq : ∀ {ts : List RTree} {T : RTree} {κ : ℕ} {v : Bool}, (ts.flatMap RTree.keys).Nodup → T ∈ ts →
    T.invOf κ = some v → invR ts κ = v
  | [], _, _, _, _, hT, _ => absurd hT (by simp)
  | T₀ :: ts, T, κ, v, hnd, hT, hv => by
    unfold invR
    rw [List.flatMap_cons] at hnd
    cases h₀ : T₀.invOf κ with
    | some w =>
      simp only [List.map_cons, h₀, List.reduceOption_cons_of_some, List.headD_cons]
      rcases List.mem_cons.mp hT with rfl | hT
      · rw [h₀] at hv; exact Option.some.inj hv
      · exfalso
        have h₁ := RTree.invOf_mem_keys T₀ h₀
        have h₂ : κ ∈ ts.flatMap RTree.keys := List.mem_flatMap.mpr ⟨T, hT, RTree.invOf_mem_keys T hv⟩
        exact List.disjoint_of_nodup_append hnd h₁ h₂
    | none =>
      simp only [List.map_cons, h₀, List.reduceOption_cons_of_none]
      rcases List.mem_cons.mp hT with rfl | hT
      · rw [h₀] at hv; cases hv
      · exact invR_eq (List.nodup_append.mp hnd).2.1 hT hv

/-- **A record reads an item forwards when every tree has the crossing of its key by the passage, or none.** -/
theorem invR_false {ts : List RTree} {κ : ℕ} (h : ∀ T ∈ ts, ∀ v, T.invOf κ = some v → v = false) :
    invR ts κ = false := by
  unfold invR
  induction ts with
  | nil => rfl
  | cons T ts ih =>
    cases h₀ : T.invOf κ with
    | some w =>
      simp only [List.map_cons, h₀, List.reduceOption_cons_of_some, List.headD_cons]
      exact h T List.mem_cons_self w h₀
    | none =>
      simp only [List.map_cons, h₀, List.reduceOption_cons_of_none]
      exact ih fun T' hT' => h T' (List.mem_cons_of_mem _ hT')

/-! ## The items of a tree carry the passages of their crossings -/

mutual
theorem RTree.oatoms_key_mem : ∀ (t : RTree) {it : RItem} {inv : Bool}, CAtom.old it inv ∈ t.oatoms → it.key ∈ t.keys
  | .equality cs, _, _, h => RForest.oatoms_key_mem cs h
  | .crossing key p inv' c, it, inv, h => by
    simp only [RTree.oatoms, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · cases h; simp [RTree.keys]
    · exact List.mem_cons_of_mem _ (RTree.oatoms_key_mem c h)
    · cases h; simp [RTree.keys]
  | .readout key _ _ _, it, inv, h => by
    simp only [RTree.oatoms, List.mem_singleton] at h; cases h; simp [RTree.keys]
  | .corner _, _, _, h => by simp [RTree.oatoms] at h

theorem RForest.oatoms_key_mem : ∀ (cs : RForest) {it : RItem} {inv : Bool}, CAtom.old it inv ∈ cs.oatoms →
    it.key ∈ cs.keys
  | .nil, _, _, h => by simp [RForest.oatoms] at h
  | .cons t rest, it, inv, h => by
    simp only [RForest.oatoms, List.mem_append] at h
    rcases h with h | h
    · exact List.mem_append_left _ (RTree.oatoms_key_mem t h)
    · exact List.mem_append_right _ (RForest.oatoms_key_mem rest h)
end

mutual
/-- **An item of a crossing of a tree with distinct keys is read through the passage of its crossing.** -/
theorem RTree.invOf_oatoms : ∀ (t : RTree) {it : RItem} {inv : Bool} {sd : Bool}, t.keys.Nodup →
    CAtom.old it inv ∈ t.oatoms → it.side = some sd → t.invOf it.key = some inv
  | .equality cs, _, _, _, hnd, h, hs => RForest.invOf_oatoms cs hnd h hs
  | .crossing key p inv' c, it, inv, sd, hnd, h, hs => by
    simp only [RTree.keys, List.nodup_cons] at hnd
    simp only [RTree.oatoms, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · cases h; simp [RTree.invOf]
    · have hk := RTree.oatoms_key_mem c h
      have hne : key ≠ it.key := fun e => hnd.1 (e ▸ hk)
      simp only [RTree.invOf, if_neg hne]
      exact RTree.invOf_oatoms c hnd.2 h hs
    · cases h; simp [RTree.invOf]
  | .readout _ _ _ _, it, inv, sd, _, h, hs => by
    simp only [RTree.oatoms, List.mem_singleton] at h; cases h; simp at hs
  | .corner _, _, _, _, _, h, _ => by simp [RTree.oatoms] at h

theorem RForest.invOf_oatoms : ∀ (cs : RForest) {it : RItem} {inv : Bool} {sd : Bool}, cs.keys.Nodup →
    CAtom.old it inv ∈ cs.oatoms → it.side = some sd → cs.invOf it.key = some inv
  | .nil, _, _, _, _, h, _ => by simp [RForest.oatoms] at h
  | .cons t rest, it, inv, sd, hnd, h, hs => by
    simp only [RForest.keys, List.nodup_append] at hnd
    simp only [RForest.oatoms, List.mem_append] at h
    simp only [RForest.invOf]
    rcases h with h | h
    · rw [RTree.invOf_oatoms t hnd.1 h hs]; rfl
    · have hk := RForest.oatoms_key_mem rest h
      have ht : t.invOf it.key = none := RTree.cvInvOf_none fun hm => hnd.2.2 _ hm _ hk rfl
      rw [ht]
      exact RForest.invOf_oatoms rest hnd.2.1 h hs
end

/-- **A record reads an item of a tree through the passage of its crossing**, when the keys of its trees are
distinct. -/
theorem itemWord_oatoms {r : Record} {t : RTree} (ht : t ∈ r.rtrees) (hnd : (r.rtrees.flatMap RTree.keys).Nodup)
    {it : RItem} {inv : Bool} (h : CAtom.old it inv ∈ t.oatoms) :
    r.itemWord it = itemWordS r.program it inv := by
  rw [itemWord_eq_S]
  have htk : t.keys.Nodup := (List.nodup_flatMap.mp hnd).1 t ht
  cases hs : it.side with
  | none => simp [itemWordS, hs]
  | some sd => rw [invR_eq hnd ht (RTree.invOf_oatoms t htk h hs)]

/-! ## The chains of a cleared tree -/

/-- **The shape of a chain of a cleared tree**: the empty equality tensor, a readout leaf, a corner leaf, or one
crossing by the passage under a key from `lo` on, over a corner leaf or the empty equality tensor. -/
def CvChainShape (lo : ℕ) : RTree → Prop
  | .equality .nil => True
  | .readout _ _ _ _ => True
  | .corner _ => True
  | .crossing κ _ inv L => inv = false ∧ lo ≤ κ ∧ (L = .equality .nil ∨ ∃ c, L = .corner c)
  | _ => False

mutual
theorem RTree.bare_le : ∀ (t : RTree) (acc : Option ℕ) (s : BState), s.2 ≤ (t.bare acc s).2.2
  | .equality .nil, none, s => le_rfl
  | .equality .nil, some P, s => Nat.le_succ _
  | .equality (.cons t rest), acc, s => by
    rw [RTree.bare_equality_cons]; exact RForest.bare_le (.cons t rest) acc s
  | .crossing _ p inv c, acc, s => by
    rw [RTree.bare_crossing]; exact RTree.bare_le c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2)
  | .readout _ _ _ _, none, s => le_rfl
  | .readout _ _ _ _, some P, s => Nat.le_succ _
  | .corner _, none, s => le_rfl
  | .corner _, some P, s => Nat.le_succ _

theorem RForest.bare_le : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), s.2 ≤ (cs.bare acc s).2.2
  | .nil, _, s => le_rfl
  | .cons t rest, acc, s => by
    rw [RForest.bare_cons]
    exact le_trans (RTree.bare_le t acc s) (RForest.bare_le rest acc _)
end

theorem CvChainShape.mono {lo lo' : ℕ} (h : lo ≤ lo') : ∀ {c : RTree}, CvChainShape lo' c → CvChainShape lo c
  | .equality .nil, _ => trivial
  | .equality (.cons _ _), hc => hc
  | .readout _ _ _ _, _ => trivial
  | .corner _, _ => trivial
  | .crossing _ _ _ _, ⟨a, b, c⟩ => ⟨a, le_trans h b, c⟩

mutual
theorem RTree.bare_shape : ∀ (t : RTree) (acc : Option ℕ) (s : BState), ∀ c ∈ (t.bare acc s).1, CvChainShape s.2 c
  | .equality .nil, none, s, c, hc => by simp [RTree.bare] at hc; subst hc; trivial
  | .equality .nil, some P, s, c, hc => by
    simp [RTree.bare] at hc; subst hc; exact ⟨rfl, le_rfl, .inl rfl⟩
  | .equality (.cons t rest), acc, s, c, hc => by
    rw [RTree.bare_equality_cons] at hc; exact RForest.bare_shape (.cons t rest) acc s c hc
  | .crossing _ p inv c', acc, s, c, hc => by
    rw [RTree.bare_crossing] at hc
    exact RTree.bare_shape c' (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) c hc
  | .readout _ _ _ _, none, s, c, hc => by simp [RTree.bare] at hc; subst hc; trivial
  | .readout _ _ _ _, some P, s, c, hc => by simp [RTree.bare] at hc; subst hc; trivial
  | .corner _, none, s, c, hc => by simp [RTree.bare] at hc; subst hc; trivial
  | .corner _, some P, s, c, hc => by
    simp [RTree.bare] at hc; subst hc; exact ⟨rfl, le_rfl, .inr ⟨_, rfl⟩⟩

theorem RForest.bare_shape : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), ∀ c ∈ (cs.bare acc s).1,
    CvChainShape s.2 c
  | .nil, _, _, c, hc => by simp [RForest.bare] at hc
  | .cons t rest, acc, s, c, hc => by
    rw [RForest.bare_cons] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact RTree.bare_shape t acc s c hc
    · exact (RForest.bare_shape rest acc (t.bare acc s).2 c hc).mono (RTree.bare_le t acc s)
end

/-! ## Items of trees -/

mutual
theorem RTree.ritems_oatoms : ∀ t : RTree, t.ritems = t.oatoms.filterMap oldItem
  | .equality cs => RForest.ritems_oatoms cs
  | .crossing _ _ _ c => by simp [RTree.ritems, RTree.oatoms, RTree.ritems_oatoms c, oldItem]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.ritems_oatoms : ∀ cs : RForest, cs.ritems = cs.oatoms.filterMap oldItem
  | .nil => rfl
  | .cons t rest => by simp [RForest.ritems, RForest.oatoms, RTree.ritems_oatoms t, RForest.ritems_oatoms rest]
end

theorem RTree.cvMem_ritems {t : RTree} {it : RItem} (h : it ∈ t.ritems) : ∃ inv, CAtom.old it inv ∈ t.oatoms := by
  rw [RTree.ritems_oatoms, List.mem_filterMap] at h
  obtain ⟨a, ha, he⟩ := h
  cases a <;> simp [oldItem] at he
  subst he
  exact ⟨_, ha⟩

/-- **An item of another tree is read alike after the clearing**: when the item lies in a tree of both records with
distinct keys, its node in the old program. -/
theorem itemWord_keep {r r' : Record} {T : RTree} (hT : T ∈ r.rtrees) (hT' : T ∈ r'.rtrees)
    (hnd : (r.rtrees.flatMap RTree.keys).Nodup) (hnd' : (r'.rtrees.flatMap RTree.keys).Nodup)
    (hp : ∃ more, r'.program = r.program ++ more) {it : RItem} (hit : it ∈ T.ritems)
    (hlt : it.node < r.program.length) : r'.itemWord it = r.itemWord it := by
  obtain ⟨inv, hmem⟩ := RTree.cvMem_ritems hit
  rw [itemWord_oatoms hT hnd hmem, itemWord_oatoms hT' hnd' hmem]
  have hw : r'.program.word it.node = r.program.word it.node := word_ext hp hlt
  unfold itemWordS
  split <;> simp [crossWord, hw]

end SymPlGH.Paper.Section14Record
