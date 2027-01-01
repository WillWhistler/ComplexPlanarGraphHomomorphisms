module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacTrees

/-!
# The unshaded bigon on records: the vacuum strip on the record tree (Theorem 14.10)

On the record the strip of `[M]` that the vacuum of the `L` current `M` leaves on the stem of the deleted `Q` joins
the crossing just above the corner leaf `k` of `Q` (a regrouping): the program gets the leaf of `M` and the node of
`M` followed by the string of that crossing (`vacNodes`), the crossing is replaced by one crossing `κQ` by that node
(`RTree.vacAt`), its near side gains the leg `a₁` at its end and its far side the leg `a₂` at its start
(`vacNaming`). The tree of the diagram is the old one with the strip joined (`RTree.toCTree_vacAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## The program and the naming -/

theorem word_snoc_two' (ws : WordProgram) (n₀ n₁ : WordNode ℕ ℕ) :
    (ws ++ [n₀, n₁]).word (ws.length + 1) =
      n₁.read (fun i => if i = ws.length then n₀.read ws.word else (ws ++ [n₀]).word i) := by
  have e : ws ++ [n₀, n₁] = (ws ++ [n₀]) ++ [n₁] := by simp
  have l₁ : (ws ++ [n₀]).length = ws.length + 1 := by simp
  rw [e, ← l₁, word_snoc]
  congr 1
  funext i
  split
  · next h => subst h; exact word_snoc ws n₀
  · rfl

/-- **The nodes written for the joined crossing**, after `n` nodes: the leaf of `M`, then (when a crossing by the node
`p` with the passage `inv` is just above the leaf) the dual of `p` for the inverse passage and the concatenation. -/
def vacNodes (n : ℕ) (M : Letter) : Option (ℕ × ℕ × Bool) → List (WordNode ℕ ℕ)
  | none => [.letter M.1 M.2]
  | some (_, p, false) => [.letter M.1 M.2, .cat n p]
  | some (_, p, true) => [.letter M.1 M.2, .dual p, .cat n (n + 1)]

/-- The node of the joined crossing: the last node written. -/
def vacNode (n : ℕ) : Option (ℕ × ℕ × Bool) → ℕ
  | none => n
  | some (_, _, false) => n + 1
  | some (_, _, true) => n + 2

theorem word_vacNode (ws : WordProgram) (M : Letter) :
    ∀ cr : Option (ℕ × ℕ × Bool), (∀ x ∈ cr, x.2.1 < ws.length) →
      crossWord (ws ++ vacNodes ws.length M cr) (vacNode ws.length cr) false =
        [M] ++ (cr.elim [] fun x => crossWord ws x.2.1 x.2.2)
  | none, _ => by
      simp only [vacNodes, vacNode, crossWord, Bool.false_eq_true, ↓reduceIte, Option.elim]
      rw [word_snoc]
      simp [WordNode.read]
  | some (κ, p, false), h => by
      have hp : p < ws.length := h _ rfl
      simp only [vacNodes, vacNode, crossWord, Bool.false_eq_true, ↓reduceIte, Option.elim]
      rw [word_snoc_two']
      simp [WordNode.read, Nat.ne_of_lt hp, WordProgram.word_append ws _ hp]
  | some (κ, p, true), h => by
      have hp : p < ws.length := h _ rfl
      simp only [vacNodes, vacNode, crossWord, Bool.false_eq_true, ↓reduceIte, Option.elim]
      have e : ws ++ [WordNode.letter M.1 M.2, .dual p, .cat ws.length (ws.length + 1)] =
          (ws ++ [WordNode.letter M.1 M.2, .dual p]) ++ [.cat ws.length (ws.length + 1)] := by simp
      have l₂ : (ws ++ [WordNode.letter M.1 M.2, WordNode.dual p]).length = ws.length + 2 := by simp
      have w₀ : (ws ++ [WordNode.letter M.1 M.2, WordNode.dual p]).word ws.length = [M] := by
        rw [show ws ++ [WordNode.letter M.1 M.2, WordNode.dual p] =
          (ws ++ [WordNode.letter M.1 M.2]) ++ [WordNode.dual p] by simp,
          WordProgram.word_append _ _ (by simp), word_snoc]
        simp [WordNode.read]
      have w₁ : (ws ++ [WordNode.letter M.1 M.2, WordNode.dual p]).word (ws.length + 1) =
          WordNode.dualWord (ws.word p) := by
        rw [word_snoc_two']
        simp [WordNode.read, Nat.ne_of_lt hp, WordProgram.word_append ws _ hp]
      rw [e, ← l₂, word_snoc]
      simp only [WordNode.read]
      rw [w₀, w₁]

/-- **The naming of the joined crossing `κQ`**: its near side the near side of the crossing `κ` (of `n` letters)
followed by `a₁`, its far side `a₂` followed by the far side of `κ`; the other keys keep their names. -/
def vacNaming (nm : Naming) (κQ κ n a₁ a₂ : ℕ) : Naming := fun κ' s i =>
  if κ' = κQ ∧ s = nearSide then (if i < n then nm κ nearSide i else a₁)
  else if κ' = κQ ∧ s = farSide then (if i = 0 then a₂ else nm κ farSide (i - 1))
  else nm κ' s i

theorem names_vacNaming_near (nm : Naming) (κQ κ n a₁ a₂ : ℕ) :
    names (vacNaming nm κQ κ n a₁ a₂) κQ nearSide 0 (n + 1) = names nm κ nearSide 0 n ++ [a₁] := by
  apply List.ext_getElem
  · simp [length_names]
  · intro i h₁ h₂
    simp only [length_names] at h₁
    rw [List.getElem_append]
    by_cases hi : i < n
    · simp [names, vacNaming, hi]
    · have : i = n := by omega
      subst this
      simp [names, vacNaming]

theorem names_vacNaming_far (nm : Naming) (κQ κ n a₁ a₂ : ℕ) :
    names (vacNaming nm κQ κ n a₁ a₂) κQ farSide 0 (n + 1) = [a₂] ++ names nm κ farSide 0 n := by
  apply List.ext_getElem
  · simp [length_names]
  · intro i h₁ h₂
    have hns : ¬ (farSide = nearSide) := by decide
    cases i with
    | zero => simp [names, vacNaming, hns]
    | succ i => simp [names, vacNaming, hns]

/-! ## The record tree -/

mutual
/-- **The crossing `κQ` by the node `pQ` just above the corner leaf `k`**, in place of the crossing just above it, or
on the bare leaf. -/
def RTree.vacAt : RTree → ℕ → ℕ → ℕ → RTree
  | .equality cs, k, κQ, pQ => .equality (cs.vacAt k κQ pQ)
  | .crossing key p inv c, k, κQ, pQ =>
    if c.cornerName? = some k then .crossing κQ pQ false c else .crossing key p inv (c.vacAt k κQ pQ)
  | .readout key k' p dd, _, _, _ => .readout key k' p dd
  | .corner c, k, κQ, pQ => if c = k then .crossing κQ pQ false (.corner c) else .corner c

/-- The joined crossing in a forest. -/
def RForest.vacAt : RForest → ℕ → ℕ → ℕ → RForest
  | .nil, _, _, _ => .nil
  | .cons t rest, k, κQ, pQ => .cons (t.vacAt k κQ pQ) (rest.vacAt k κQ pQ)
end

/-! ## The tree of the diagram of the record tree -/

mutual
theorem RTree.vacAt_of_not_mem (k κQ pQ : ℕ) : ∀ t : RTree, k ∉ t.cornerNames → t.vacAt k κQ pQ = t
  | .equality cs, h => by
      simp only [RTree.vacAt]
      rw [RForest.vacAt_of_not_mem k κQ pQ cs (by simpa [RTree.cornerNames] using h)]
  | .crossing key p inv c, h => by
      have hc : k ∉ c.cornerNames := by simpa [RTree.cornerNames] using h
      have hn : c.cornerName? ≠ some k := by
        intro e
        cases c <;> simp_all [RTree.cornerName?, RTree.cornerNames]
      simp only [RTree.vacAt, hn, ↓reduceIte]
      rw [RTree.vacAt_of_not_mem k κQ pQ c hc]
  | .readout _ _ _ _, _ => rfl
  | .corner c, h => by
      have : c ≠ k := by simpa [RTree.cornerNames, eq_comm] using h
      simp [RTree.vacAt, this]

theorem RForest.vacAt_of_not_mem (k κQ pQ : ℕ) : ∀ cs : RForest, k ∉ cs.cornerNames → cs.vacAt k κQ pQ = cs
  | .nil, _ => rfl
  | .cons t rest, h => by
      simp only [RForest.cornerNames, List.mem_append, not_or] at h
      simp only [RForest.vacAt]
      rw [RTree.vacAt_of_not_mem k κQ pQ t h.1, RForest.vacAt_of_not_mem k κQ pQ rest h.2]
end

mutual
theorem RTree.crossAt_of_not_mem (k : ℕ) : ∀ t : RTree, k ∉ t.cornerNames → t.crossAt k = none
  | .equality cs, h => by
      simp only [RTree.crossAt]
      exact RForest.crossAt_of_not_mem k cs (by simpa [RTree.cornerNames] using h)
  | .crossing key p inv c, h => by
      have hc : k ∉ c.cornerNames := by simpa [RTree.cornerNames] using h
      have hn : c.cornerName? ≠ some k := by
        intro e
        cases c <;> simp_all [RTree.cornerName?, RTree.cornerNames]
      simp only [RTree.crossAt, hn, ↓reduceIte]
      exact RTree.crossAt_of_not_mem k c hc
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.crossAt_of_not_mem (k : ℕ) : ∀ cs : RForest, k ∉ cs.cornerNames → cs.crossAt k = none
  | .nil, _ => rfl
  | .cons t rest, h => by
      simp only [RForest.cornerNames, List.mem_append, not_or] at h
      simp only [RForest.crossAt, RTree.crossAt_of_not_mem k t h.1]
      exact RForest.crossAt_of_not_mem k rest h.2
end

mutual
theorem CTree.growAt_of_not_mem (k : ℕ) (x : Word × List ℕ × List ℕ) :
    ∀ t : CTree, k ∉ t.leaves → t.growAt k x = t
  | .copy cs, h => by
      simp only [CTree.growAt]
      rw [CForest.growAt_of_not_mem k x cs (by simpa [CTree.leaves] using h)]
  | .strip W a b c, h => by
      have hc : k ∉ c.leaves := by simpa [CTree.leaves] using h
      have hn : c.isLeafOf k = false := by
        cases c <;> simp_all [CTree.isLeafOf, CTree.leaves, eq_comm]
      simp only [CTree.growAt, hn, Bool.false_eq_true, ↓reduceIte]
      rw [CTree.growAt_of_not_mem k x c hc]
  | .decoder _ _, _ => rfl
  | .leaf j, h => by
      have : j ≠ k := by simpa [CTree.leaves, eq_comm] using h
      simp [CTree.growAt, this]

theorem CForest.growAt_of_not_mem (k : ℕ) (x : Word × List ℕ × List ℕ) :
    ∀ cs : CForest, k ∉ cs.leaves → cs.growAt k x = cs
  | .nil, _ => rfl
  | .cons t rest, h => by
      simp only [CForest.leaves, List.mem_append, not_or] at h
      simp only [CForest.growAt]
      rw [CTree.growAt_of_not_mem k x t h.1, CForest.growAt_of_not_mem k x rest h.2]
end

/-- The tree of the diagram of a record tree other than a corner leaf is no leaf. -/
theorem RTree.isLeafOf_toCTree (ws : WordProgram) (nm : Naming) (k : ℕ) :
    ∀ c : RTree, c.cornerName? ≠ some k → (c.toCTree ws nm).isLeafOf k = false
  | .equality _, _ => rfl
  | .crossing _ _ _ _, _ => rfl
  | .readout key k' p dd, _ => by
      simp only [RTree.toCTree]
      generalize (peel ws p dd).1 = Xs
      cases Xs <;> rfl
  | .corner c, h => by
      simp only [RTree.cornerName?, ne_eq, Option.some.injEq] at h
      simp [RTree.toCTree, CTree.isLeafOf, h]

/-- The data of the joined crossing at the crossing `cr` just above the leaf: the node `pQ` reads the word `W` of the
strip followed by the string of `cr`; its near side is the near side of `cr` followed by `A`, its far side `B` followed
by the far side of `cr`. -/
def VacJoin (ws ws' : WordProgram) (nm nm' : Naming) (κQ pQ : ℕ) (W : Word) (A B : List ℕ)
    (cr : Option (ℕ × ℕ × Bool)) : Prop :=
  crossWord ws' pQ false = W ++ cr.elim [] (fun x => crossWord ws x.2.1 x.2.2) ∧
    names nm' κQ nearSide 0 (crossWord ws' pQ false).length =
      cr.elim [] (fun x => names nm x.1 nearSide 0 (crossWord ws x.2.1 x.2.2).length) ++ A ∧
    names nm' κQ farSide 0 (crossWord ws' pQ false).length =
      B ++ cr.elim [] (fun x => names nm x.1 farSide 0 (crossWord ws x.2.1 x.2.2).length)

mutual
/-- **The tree of the diagram of the record tree with the joined crossing** is the old tree of the diagram with the
strip `(W, A, B)` joined above the leaf `k`. -/
theorem RTree.toCTree_vacAt (ws more : WordProgram) (hB : Backward ws) (nm nm' : Naming) (k κQ pQ : ℕ) (W : Word)
    (A B : List ℕ) : ∀ t : RTree, t.NodesBelow ws.length → (∀ κ ∈ t.keys, ∀ s i, nm' κ s i = nm κ s i) →
      k ∈ t.cornerNames → t.cornerNames.Nodup → VacJoin ws (ws ++ more) nm nm' κQ pQ W A B (t.crossAt k) →
      (t.vacAt k κQ pQ).toCTree (ws ++ more) nm' = (t.toCTree ws nm).growAt k (W, A, B)
  | .equality cs, hb, hk, hm, hnd, hj => by
      simp only [RTree.vacAt, RTree.toCTree, CTree.growAt]
      rw [RForest.toCForest_vacAt ws more hB nm nm' k κQ pQ W A B cs hb hk hm hnd hj]
  | .crossing key p inv c, hb, hk, hm, hnd, hj => by
      simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.cornerNames] at hb hk hm hnd
      by_cases hc : c.cornerName? = some k
      · have hc' : c = .corner k := by
          cases c <;> simp_all [RTree.cornerName?]
        subst hc'
        simp only [RTree.crossAt, hc, ↓reduceIte, VacJoin, Option.elim] at hj
        obtain ⟨hw, ha, hb'⟩ := hj
        rw [hw] at ha hb'
        simp only [RTree.vacAt, hc, ↓reduceIte, RTree.toCTree, CTree.growAt, CTree.isLeafOf, decide_true]
        rw [hw, ha, hb']
      · simp only [RTree.crossAt, hc, ↓reduceIte] at hj
        simp only [RTree.vacAt, hc, ↓reduceIte, RTree.toCTree, CTree.growAt,
          RTree.isLeafOf_toCTree ws nm k c hc, Bool.false_eq_true,
          show crossWord (ws ++ more) p inv = crossWord ws p inv by
            simp [crossWord, WordProgram.word_append ws more hb.1],
          names_congr nm nm' key nearSide 0 _ (hk.1 _), names_congr nm nm' key farSide 0 _ (hk.1 _)]
        rw [RTree.toCTree_vacAt ws more hB nm nm' k κQ pQ W A B c hb.2 hk.2 hm hnd hj]
  | .readout _ _ _ _, _, _, hm, _, _ => by simp [RTree.cornerNames] at hm
  | .corner c, _, _, hm, _, hj => by
      have hck : k = c := by simpa [RTree.cornerNames] using hm
      subst hck
      simp only [RTree.crossAt, VacJoin, Option.elim, List.append_nil, List.nil_append] at hj
      obtain ⟨hw, ha, hb'⟩ := hj
      rw [hw] at ha hb'
      simp only [RTree.vacAt, ↓reduceIte, RTree.toCTree, CTree.growAt]
      rw [hw, ha, hb']

theorem RForest.toCForest_vacAt (ws more : WordProgram) (hB : Backward ws) (nm nm' : Naming) (k κQ pQ : ℕ)
    (W : Word) (A B : List ℕ) : ∀ cs : RForest, cs.NodesBelow ws.length → (∀ κ ∈ cs.keys, ∀ s i, nm' κ s i = nm κ s i) →
      k ∈ cs.cornerNames → cs.cornerNames.Nodup → VacJoin ws (ws ++ more) nm nm' κQ pQ W A B (cs.crossAt k) →
      (cs.vacAt k κQ pQ).toCForest (ws ++ more) nm' = (cs.toCForest ws nm).growAt k (W, A, B)
  | .nil, _, _, hm, _, _ => by simp [RForest.cornerNames] at hm
  | .cons t rest, hb, hk, hm, hnd, hj => by
      simp only [RForest.NodesBelow, RForest.keys, List.mem_append, RForest.cornerNames] at hb hk hm hnd
      rw [List.nodup_append] at hnd
      simp only [RForest.vacAt, RForest.toCForest, CForest.growAt]
      rcases hm with hm | hm
      · have hr : k ∉ rest.cornerNames := fun h => hnd.2.2 k hm k h rfl
        have hj' : VacJoin ws (ws ++ more) nm nm' κQ pQ W A B (t.crossAt k) := by
          simp only [RForest.crossAt] at hj
          cases ht : t.crossAt k with
          | some x => rw [ht] at hj; exact hj
          | none => rw [ht, RForest.crossAt_of_not_mem k rest hr] at hj; exact hj
        rw [RTree.toCTree_vacAt ws more hB nm nm' k κQ pQ W A B t hb.1 (fun κ h => hk κ (Or.inl h)) hm hnd.1 hj',
          RForest.vacAt_of_not_mem k κQ pQ rest hr,
          RForest.toCForest_append ws more hB nm nm' rest hb.2 (fun κ h => hk κ (Or.inr h)),
          CForest.growAt_of_not_mem k _ _ (by rw [RForest.leaves_toCForest]; exact hr)]
      · have ht : k ∉ t.cornerNames := fun h => hnd.2.2 k h k hm rfl
        have hj' : VacJoin ws (ws ++ more) nm nm' κQ pQ W A B (rest.crossAt k) := by
          simp only [RForest.crossAt, RTree.crossAt_of_not_mem k t ht] at hj
          exact hj
        rw [RForest.toCForest_vacAt ws more hB nm nm' k κQ pQ W A B rest hb.2 (fun κ h => hk κ (Or.inr h)) hm
            hnd.2.1 hj',
          RTree.vacAt_of_not_mem k κQ pQ t ht,
          RTree.toCTree_append ws more hB nm nm' t hb.1 (fun κ h => hk κ (Or.inl h)),
          CTree.growAt_of_not_mem k _ _ (by rw [RTree.leaves_toCTree]; exact ht)]
end

/-- The key of the crossing just above the leaf (`0` when there is none). -/
def vacKey (cr : Option (ℕ × ℕ × Bool)) : ℕ := cr.elim 0 Prod.fst

/-- The letters of the crossing just above the leaf. -/
def vacLen (ws : WordProgram) (cr : Option (ℕ × ℕ × Bool)) : ℕ := cr.elim 0 fun x => (crossWord ws x.2.1 x.2.2).length

/-- **The written nodes and the naming give the joined crossing** of the strip `[M]` with the sides `[a₁]`, `[a₂]`. -/
theorem vacJoin_spec (ws : WordProgram) (nm : Naming) (κQ : ℕ) (M : Letter) (a₁ a₂ : ℕ)
    (cr : Option (ℕ × ℕ × Bool)) (hcr : ∀ x ∈ cr, x.2.1 < ws.length) :
    VacJoin ws (ws ++ vacNodes ws.length M cr) nm (vacNaming nm κQ (vacKey cr) (vacLen ws cr) a₁ a₂) κQ
      (vacNode ws.length cr) [M] [a₁] [a₂] cr := by
  have hw := word_vacNode ws M cr hcr
  have hl : (crossWord (ws ++ vacNodes ws.length M cr) (vacNode ws.length cr) false).length = vacLen ws cr + 1 := by
    rw [hw]
    cases cr with
    | none => rfl
    | some x => simp [vacLen, Nat.add_comm]
  refine ⟨hw, ?_, ?_⟩
  · rw [hl, names_vacNaming_near]
    cases cr with
    | none => simp [vacLen, names]
    | some x => rfl
  · rw [hl, names_vacNaming_far]
    cases cr with
    | none => simp [vacLen, names]
    | some x => rfl

theorem vacNaming_of_ne (nm : Naming) (κQ κ n a₁ a₂ : ℕ) {κ' : ℕ} (h : κ' ≠ κQ) (s i : ℕ) :
    vacNaming nm κQ κ n a₁ a₂ κ' s i = nm κ' s i := by
  simp [vacNaming, h]

end SymPlGH.Paper.Section14Record
