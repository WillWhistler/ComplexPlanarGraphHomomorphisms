module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesRefine
public import SymPlGH.Paper.Section14RecordPlusEntryAddedReadersValues

/-!
# Refinements of sites along flags of new variables (Lemma 14.37)

A refinement `SiteRef s sp emb` of the sites of a comparison is **flagged** by a list `F` of booleans over the public
variables of `sp` (`SiteRefF`) when the flags mark the new public variables: the public variables of `s` go in order
to the unflagged variables of `sp` (`emb i` is the `i`-th unflagged position), and the added private positions of `s`
go in order to the flagged ones (the added position `j` to the flagged position of its rank `addedRank`). Flagged
refinements pass to concatenated sites (`SiteRefF.catFlags`), to chains of flags (`SiteRefF.flags`) and to sites with a
common prefix of kept positions (`SiteRefF.prefix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

variable {d : ℕ}

/-! ## The positions of the flagged and of the unflagged entries -/

/-- The positions of the flagged entries of a list of flags, in order. -/
def trueIdx : List Bool → List ℕ
  | [] => []
  | b :: F => (if b then [0] else []) ++ (trueIdx F).map (· + 1)

/-- The positions of the unflagged entries of a list of flags, in order. -/
def falseIdx : List Bool → List ℕ
  | [] => []
  | b :: F => (if b then [] else [0]) ++ (falseIdx F).map (· + 1)

theorem trueIdx_append : ∀ F G : List Bool, trueIdx (F ++ G) = trueIdx F ++ (trueIdx G).map (· + F.length)
  | [], G => by simp [trueIdx]
  | b :: F, G => by
      rw [List.cons_append, trueIdx, trueIdx, trueIdx_append F G]
      simp only [List.map_append, List.map_map, List.append_assoc, List.length_cons]
      congr 2

theorem falseIdx_append : ∀ F G : List Bool, falseIdx (F ++ G) = falseIdx F ++ (falseIdx G).map (· + F.length)
  | [], G => by simp [falseIdx]
  | b :: F, G => by
      rw [List.cons_append, falseIdx, falseIdx, falseIdx_append F G]
      simp only [List.map_append, List.map_map, List.append_assoc, List.length_cons]
      congr 2

theorem length_trueIdx : ∀ F : List Bool, (trueIdx F).length = F.count true
  | [] => rfl
  | b :: F => by cases b <;> simp [trueIdx, length_trueIdx F]

theorem length_falseIdx : ∀ F : List Bool, (falseIdx F).length = F.count false
  | [] => rfl
  | b :: F => by cases b <;> simp [falseIdx, length_falseIdx F]

theorem falseIdx_replicate : ∀ n : ℕ, falseIdx (List.replicate n false) = List.range n
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ, falseIdx, falseIdx_replicate n, List.range_succ_eq_map]
      simp

theorem trueIdx_replicate : ∀ n : ℕ, trueIdx (List.replicate n false) = []
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, trueIdx, trueIdx_replicate n]; simp

theorem getD_append_map (l₁ l₂ : List ℕ) (k i : ℕ) (hi : i < l₁.length + l₂.length) :
    (l₁ ++ l₂.map (· + k)).getD i 0 = if i < l₁.length then l₁.getD i 0 else l₂.getD (i - l₁.length) 0 + k := by
  split_ifs with h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have h2 : i - l₁.length < l₂.length := by omega
    rw [List.getD_eq_getElem _ _ (by simpa using h2), List.getD_eq_getElem _ _ h2, List.getElem_map]

/-! ## Ranks of added positions -/

theorem filter_isNone_shiftSrc (k : ℕ) (l : List (Option ℕ)) :
    ((shiftSrc k l).filter fun o => o.isNone).length = (l.filter fun o => o.isNone).length := by
  induction l with
  | nil => rfl
  | cons o l ih => cases o <;> simp_all [shiftSrc, List.filter_cons]

theorem addedRank_append_left (l₁ l₂ : List (Option ℕ)) {j : ℕ} (hj : j ≤ l₁.length) :
    addedRank (l₁ ++ l₂) j = addedRank l₁ j := by
  unfold addedRank
  rw [List.take_append_of_le_length hj]

theorem addedRank_append_right (l₁ l₂ : List (Option ℕ)) {j : ℕ} (hj : l₁.length ≤ j) :
    addedRank (l₁ ++ l₂) j = (l₁.filter fun o => o.isNone).length + addedRank l₂ (j - l₁.length) := by
  unfold addedRank
  rw [List.take_append, List.take_of_length_le hj, List.filter_append, List.length_append]

theorem addedRank_shiftSrc (k : ℕ) (l : List (Option ℕ)) (j : ℕ) : addedRank (shiftSrc k l) j = addedRank l j := by
  unfold addedRank shiftSrc
  rw [← List.map_take]
  exact filter_isNone_shiftSrc k (l.take j)

/-! ## Flagged refinements -/

/-- **A refinement flagged by the new public variables `F`**: the public variables of `s` go in order to the
unflagged variables of `sp`, and the added private positions of `s` go in order to the flagged ones. -/
structure SiteRefF (s sp : List (Option ℕ) × List (Option (Fin d))) (emb : ℕ → ℕ) (F : List Bool) : Prop where
  ref : SiteRef s sp emb
  lenF : sp.2.length = F.length
  lenS : s.2.length = F.count false
  nAdded : (s.1.filter fun o => o.isNone).length = F.count true
  embEq : ∀ i < s.2.length, emb i = (falseIdx F).getD i 0
  addedEq : ∀ j, s.1[j]? = some none → sp.1[j]? = some (some ((trueIdx F).getD (addedRank s.1 j) 0))

namespace SiteRefF

theorem filter_isNone_eq_nil {l : List (Option ℕ)} (hn : ∀ o ∈ l, o ≠ none) : l.filter (fun o => o.isNone) = [] := by
  rw [List.filter_eq_nil_iff]
  intro o ho
  cases o with
  | none => exact absurd rfl (hn none ho)
  | some _ => simp

/-- **Sites with every position kept refine themselves**, with no flag. -/
theorem ofKept (s : List (Option ℕ) × List (Option (Fin d))) (hb : ∀ (j i : ℕ), s.1[j]? = some (some i) → i < s.2.length)
    (hn : ∀ o ∈ s.1, o ≠ none) : SiteRefF s s id (List.replicate s.2.length false) where
  ref := SiteRef.ofAllKept s hb hn
  lenF := by simp
  lenS := by simp
  nAdded := by rw [filter_isNone_eq_nil hn]; simp [List.count_replicate]
  embEq i hi := by
    rw [falseIdx_replicate, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  addedEq j h := absurd h (fun h' => hn none (List.mem_of_getElem? h') rfl)

theorem noFlags : SiteRefF (d := d) ([], []) ([], []) id [] := by
  simpa using ofKept (d := d) ([], []) (fun j i h => by simp at h) (fun o ho => by simp at ho)

theorem keptN (n : ℕ) : SiteRefF (d := d) (reflN n) (reflN n) id (List.replicate n false) := by
  have := ofKept (d := d) (SymPlGH.Paper.Section14Record.reflN n) (fun j i h => by
      simp only [SymPlGH.Paper.Section14Record.reflN, List.length_replicate] at h ⊢
      have hm := List.mem_of_getElem? h
      simp only [List.mem_map, List.mem_range] at hm
      obtain ⟨_, h1, h2⟩ := hm
      cases h2; exact h1)
    (fun o ho => by simp [SymPlGH.Paper.Section14Record.reflN] at ho; obtain ⟨_, _, rfl⟩ := ho; simp)
  simpa [SymPlGH.Paper.Section14Record.reflN] using this

theorem forcedRefl (l : List (Option (Fin d))) :
    SiteRefF (([] : List (Option ℕ)), l) ([], l) id (List.replicate l.length false) :=
  ofKept _ (fun j i h => by simp at h) (fun o ho => by simp at ho)

/-- **One added position to one new public variable.** -/
theorem addOne : SiteRefF (d := d) ([none], []) ([some 0], [none]) id [true] where
  ref := SiteRef.addOne
  lenF := rfl
  lenS := rfl
  nAdded := rfl
  embEq i hi := by simp at hi
  addedEq j h := by
    cases j with
    | zero => rfl
    | succ j => simp at h

/-- **Flagged refinement passes to concatenated sites.** -/
theorem catFlags {a ap b bp : List (Option ℕ) × List (Option (Fin d))} {ea eb : ℕ → ℕ} {Fa Fb : List Bool}
    (ha : SiteRefF a ap ea Fa) (hb : SiteRefF b bp eb Fb) :
    SiteRefF (catSites a b) (catSites ap bp) (SiteRef.catEmb a.2.length ap.2.length ea eb) (Fa ++ Fb) where
  ref := SiteRef.cat ha.ref hb.ref
  lenF := by simp [catSites, ha.lenF, hb.lenF]
  lenS := by simp [catSites, ha.lenS, hb.lenS, List.count_append]
  nAdded := by
    simp only [catSites, List.filter_append, List.length_append, filter_isNone_shiftSrc, ha.nAdded, hb.nAdded,
      List.count_append]
  embEq i hi := by
    simp only [catSites, List.length_append] at hi
    unfold SiteRef.catEmb
    rw [falseIdx_append, getD_append_map _ _ _ _ (by rw [length_falseIdx, length_falseIdx, ← ha.lenS, ← hb.lenS]; omega),
      length_falseIdx, ← ha.lenS, ha.lenF]
    split_ifs with h
    · exact ha.embEq i h
    · rw [hb.embEq _ (by omega)]; omega
  addedEq j h := by
    have lenA := ha.ref.len
    simp only [catSites] at h ⊢
    by_cases hj : j < a.1.length
    · rw [List.getElem?_append_left hj] at h
      rw [List.getElem?_append_left (by omega), ha.addedEq j h, addedRank_append_left _ _ (le_of_lt hj), trueIdx_append]
      have hr := addedRank_lt h
      rw [ha.nAdded, ← length_trueIdx] at hr
      rw [List.getD_append _ _ _ _ hr]
    · rw [List.getElem?_append_right (by omega)] at h
      have hb' := SiteRef.shiftSrc_none h
      rw [List.getElem?_append_right (by omega), SiteRef.getElem?_shiftSrc, lenA, hb.addedEq _ hb',
        addedRank_append_right _ _ (by omega), addedRank_shiftSrc, ha.nAdded, trueIdx_append]
      have hr := addedRank_lt hb'
      rw [hb.nAdded, ← length_trueIdx] at hr
      have hla := length_trueIdx Fa
      rw [getD_append_map _ _ _ _ (by omega), if_neg (by rw [length_trueIdx]; omega), length_trueIdx,
        Nat.add_sub_cancel_left, ha.lenF]
      rfl

/-- **A chain of flags refines** along the chain flagged everywhere, flagged at the places it does not flag. -/
theorem flags : ∀ (f g : List Bool), f.length = g.length → (∀ b ∈ g, b = true) →
    ∃ e, SiteRefF (d := d) (flagSrc f, List.replicate (f.count true) none) (flagSrc g, List.replicate (g.count true) none)
      e (f.map not)
  | [], [], _, _ => ⟨id, by simpa [flagSrc] using noFlags (d := d)⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: f, c :: g, h, hg => by
      have hc : c = true := hg c (by simp)
      subst hc
      obtain ⟨e, he⟩ := flags f g (by simpa using h) (fun x hx => hg x (by simp [hx]))
      have e1 : (b :: f).count true = (if b then 1 else 0) + f.count true := by
        cases b <;> simp [List.count_cons] <;> omega
      have e2 : (true :: g).count true = (if true then 1 else 0) + g.count true := by
        simp [List.count_cons]; omega
      rw [e1, e2, flagSrc_cons_cat, flagSrc_cons_cat]
      cases b
      · exact ⟨_, catFlags addOne he⟩
      · have h1 := ofKept (d := d) ([some 0], [none]) (fun j i hj => by cases j <;> simp_all)
          (fun o ho => by simp at ho; simp [ho])
        exact ⟨_, by simpa using catFlags h1 he⟩

/-- **Flagged refinement passes to sites with a common prefix of kept positions** fixed by `emb`. -/
theorem prefixKept {s sp : List (Option ℕ) × List (Option (Fin d))} {emb : ℕ → ℕ} {F : List Bool} (h : SiteRefF s sp emb F)
    (B : List (Option ℕ)) (hB : ∀ o ∈ B, ∃ k, o = some k ∧ k < s.2.length ∧ emb k = k) :
    SiteRefF (B ++ s.1, s.2) (B ++ sp.1, sp.2) emb F where
  ref := h.ref.prefix B hB
  lenF := h.lenF
  lenS := h.lenS
  nAdded := by
    have hB' : ∀ o ∈ B, o ≠ none := fun o ho => by obtain ⟨k, rfl, -⟩ := hB o ho; simp
    simp only [List.filter_append, List.length_append, filter_isNone_eq_nil hB', List.length_nil, Nat.zero_add]
    exact h.nAdded
  embEq := h.embEq
  addedEq j hj := by
    simp only at hj ⊢
    by_cases hjl : j < B.length
    · rw [List.getElem?_append_left hjl] at hj
      obtain ⟨k, hk, -⟩ := hB _ (List.mem_of_getElem? hj)
      cases hk
    · rw [List.getElem?_append_right (by omega)] at hj
      have hB' : ∀ o ∈ B, o ≠ none := fun o ho => by obtain ⟨k, rfl, -⟩ := hB o ho; simp
      rw [List.getElem?_append_right (by omega), h.addedEq _ hj, addedRank_append_right _ _ (by omega),
        filter_isNone_eq_nil hB']
      simp

end SiteRefF

end SymPlGH.Paper.Section14Record
