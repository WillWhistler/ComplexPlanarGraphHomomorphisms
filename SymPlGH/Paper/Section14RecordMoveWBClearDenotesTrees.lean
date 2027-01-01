module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvRecTrees
public import SymPlGH.Paper.Section14RecordMoveWBTermVacRec

/-!
# The trees of the diagram after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`)

The pass at the corner `k` puts, on the state, the strip of the pass in place of the leaf of `k` (`cornerPassStrip`).
On the record the crossing directly above the corner leaf takes the string of the strip as its innermost part
(`RTree.setNode`), or the corner leaf gets a new crossing by it (`RTree.substCorner`). In both cases the tree of the
diagram of the record tree is the old one with the strip joined above the leaf (`CTree.growAt`), when the new node,
the new naming of the crossing and the naming of the other keys are as the pass writes them (`PassJoin`):

* `RTree.toCTree_setNode`: the crossing kept, its node extended;
* `RTree.toCTree_substCorner`: a new crossing on the bare leaf;
* `RTree.setNode_of_not_mem`, `RTree.substCorner_of_not_mem`: a tree without the key or the corner is kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## Trees without the key or the corner -/

mutual
theorem RTree.setNode_of_not_mem (κ p' : ℕ) : ∀ t : RTree, κ ∉ t.keys → t.setNode κ p' = t
  | .equality cs, h => by
      simp only [RTree.setNode]
      rw [RForest.setNode_of_not_mem κ p' cs (by simpa [RTree.keys] using h)]
  | .crossing key p inv c, h => by
      simp only [RTree.keys, List.mem_cons, not_or] at h
      simp only [RTree.setNode, if_neg (Ne.symm h.1), RTree.setNode_of_not_mem κ p' c h.2]
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.setNode_of_not_mem (κ p' : ℕ) : ∀ cs : RForest, κ ∉ cs.keys → cs.setNode κ p' = cs
  | .nil, _ => rfl
  | .cons t rest, h => by
      simp only [RForest.keys, List.mem_append, not_or] at h
      simp only [RForest.setNode, RTree.setNode_of_not_mem κ p' t h.1, RForest.setNode_of_not_mem κ p' rest h.2]
end

mutual
theorem RTree.substCorner_of_not_mem (cn : ℕ) (new : RTree) : ∀ t : RTree, cn ∉ t.cornerNames →
    RTree.substCorner cn new t = t
  | .equality cs, h => by
      simp only [RTree.substCorner]
      rw [RForest.substCorner_of_not_mem cn new cs (by simpa [RTree.cornerNames] using h)]
  | .crossing key p inv c, h => by
      simp only [RTree.substCorner]
      rw [RTree.substCorner_of_not_mem cn new c (by simpa [RTree.cornerNames] using h)]
  | .readout _ _ _ _, _ => rfl
  | .corner c, h => by
      have : c ≠ cn := fun e => h (by simp [RTree.cornerNames, e])
      simp [RTree.substCorner, this]

theorem RForest.substCorner_of_not_mem (cn : ℕ) (new : RTree) : ∀ cs : RForest, cn ∉ cs.cornerNames →
    RForest.substCorner cn new cs = cs
  | .nil, _ => rfl
  | .cons t rest, h => by
      simp only [RForest.cornerNames, List.mem_append, not_or] at h
      simp only [RForest.substCorner, RTree.substCorner_of_not_mem cn new t h.1,
        RForest.substCorner_of_not_mem cn new rest h.2]
end

mutual
theorem RTree.cornerCrossing_of_not_mem (cn : ℕ) : ∀ t : RTree, cn ∉ t.cornerNames → t.cornerCrossing cn = none
  | .equality cs, h => RForest.cornerCrossing_of_not_mem cn cs (by simpa [RTree.cornerNames] using h)
  | .crossing key p inv c, h => by
      have hc : cn ∉ c.cornerNames := by simpa [RTree.cornerNames] using h
      have hn : c.isCornerOf cn = false := by
        cases c with
        | corner c₀ =>
            have : c₀ ≠ cn := fun e => hc (by simp [RTree.cornerNames, e])
            simp [RTree.isCornerOf, this]
        | _ => rfl
      simp only [RTree.cornerCrossing, hn, Bool.false_eq_true, ↓reduceIte]
      exact RTree.cornerCrossing_of_not_mem cn c hc
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.cornerCrossing_of_not_mem (cn : ℕ) : ∀ cs : RForest, cn ∉ cs.cornerNames →
    cs.cornerCrossing cn = none
  | .nil, _ => rfl
  | .cons t rest, h => by
      simp only [RForest.cornerNames, List.mem_append, not_or] at h
      simp only [RForest.cornerCrossing, RTree.cornerCrossing_of_not_mem cn t h.1,
        RForest.cornerCrossing_of_not_mem cn rest h.2, Option.or_none]
end

theorem RTree.mem_cornerNames_of_cornerCrossing (cn : ℕ) (t : RTree) {x : ℕ × ℕ × Bool}
    (h : t.cornerCrossing cn = some x) : cn ∈ t.cornerNames := by
  by_contra hn
  rw [RTree.cornerCrossing_of_not_mem cn t hn] at h
  cases h

/-- The tree of the diagram of a record tree is the leaf `cn` only for the corner leaf `cn`. -/
theorem RTree.isLeafOf_toCTree' (ws : WordProgram) (nm : Naming) (cn : ℕ) :
    ∀ c : RTree, c.isCornerOf cn = false → (c.toCTree ws nm).isLeafOf cn = false := by
  intro c h
  refine RTree.isLeafOf_toCTree ws nm cn c ?_
  cases c <;> simp_all [RTree.cornerName?, RTree.isCornerOf]

/-! ## The joined crossing -/

/-- **The data of the crossing of the pass**: the new node `p'` reads the word `W` of the strip followed by the old
string; the near side of the crossing `κ` is the old near side followed by `A`, its far side `B` followed by the old
far side (the old string and sides empty for a new crossing). -/
def PassJoin (ws ws' : WordProgram) (nm nm' : Naming) (κ p' : ℕ) (inv : Bool) (W : Word) (A B : List ℕ)
    (old : Option ℕ) : Prop :=
  crossWord ws' p' inv = W ++ old.elim [] (fun p => crossWord ws p inv) ∧
    names nm' κ nearSide 0 (crossWord ws' p' inv).length =
      old.elim [] (fun p => names nm κ nearSide 0 (crossWord ws p inv).length) ++ A ∧
    names nm' κ farSide 0 (crossWord ws' p' inv).length =
      B ++ old.elim [] (fun p => names nm κ farSide 0 (crossWord ws p inv).length)

mutual
/-- **The crossing above the corner leaf with its node extended** stands for the old tree of the diagram with the
strip `(W, A, B)` joined above the leaf. -/
theorem RTree.toCTree_setNode (ws more : WordProgram) (hB : Backward ws) (nm nm' : Naming) (cn κ p p' : ℕ)
    (inv : Bool) (W : Word) (A B : List ℕ) (hj : PassJoin ws (ws ++ more) nm nm' κ p' inv W A B (some p)) :
    ∀ t : RTree, t.NodesBelow ws.length → (∀ κ' ∈ t.keys, κ' ≠ κ → ∀ s i, nm' κ' s i = nm κ' s i) →
      t.keys.Nodup → t.cornerNames.Nodup → t.cornerCrossing cn = some (κ, p, inv) →
      (t.setNode κ p').toCTree (ws ++ more) nm' = (t.toCTree ws nm).growAt cn (W, A, B)
  | .equality cs, hb, hk, hnk, hnd, hc => by
      simp only [RTree.setNode, RTree.toCTree, CTree.growAt]
      rw [RForest.toCForest_setNode ws more hB nm nm' cn κ p p' inv W A B hj cs hb hk hnk hnd hc]
  | .crossing key q i c, hb, hk, hnk, hnd, hc => by
      simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.cornerNames,
        List.nodup_cons] at hb hk hnk hnd
      by_cases hcn : c.isCornerOf cn = true
      · have hc' : c = .corner cn := by
          cases c <;> simp_all [RTree.isCornerOf]
        subst hc'
        simp only [RTree.cornerCrossing, hcn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        obtain ⟨hw, ha, hb'⟩ := hj
        simp only [Option.elim] at hw ha hb'
        rw [hw] at ha hb'
        simp only [RTree.setNode, ↓reduceIte, RTree.toCTree, CTree.growAt, CTree.isLeafOf, decide_true]
        rw [hw, ha, hb']
      · have hcn' : c.isCornerOf cn = false := by simpa using hcn
        simp only [RTree.cornerCrossing, hcn', Bool.false_eq_true, ↓reduceIte] at hc
        have hκc : κ ∈ c.keys := RTree.crossingKeys_sub_keys c κ (RTree.cornerCrossing_spec cn c hc).1
        have hne : key ≠ κ := fun e => hnk.1 (e ▸ hκc)
        simp only [RTree.setNode, if_neg hne, RTree.toCTree, CTree.growAt,
          RTree.isLeafOf_toCTree' ws nm cn c hcn', Bool.false_eq_true, ↓reduceIte,
          show crossWord (ws ++ more) q i = crossWord ws q i by
            simp [crossWord, WordProgram.word_append ws more hb.1],
          names_congr nm nm' key nearSide 0 _ (hk.1 hne _), names_congr nm nm' key farSide 0 _ (hk.1 hne _)]
        rw [RTree.toCTree_setNode ws more hB nm nm' cn κ p p' inv W A B hj c hb.2 hk.2 hnk.2 hnd hc]
  | .readout _ _ _ _, _, _, _, _, hc => by simp [RTree.cornerCrossing] at hc
  | .corner _, _, _, _, _, hc => by simp [RTree.cornerCrossing] at hc

theorem RForest.toCForest_setNode (ws more : WordProgram) (hB : Backward ws) (nm nm' : Naming) (cn κ p p' : ℕ)
    (inv : Bool) (W : Word) (A B : List ℕ) (hj : PassJoin ws (ws ++ more) nm nm' κ p' inv W A B (some p)) :
    ∀ cs : RForest, cs.NodesBelow ws.length → (∀ κ' ∈ cs.keys, κ' ≠ κ → ∀ s i, nm' κ' s i = nm κ' s i) →
      cs.keys.Nodup → cs.cornerNames.Nodup → cs.cornerCrossing cn = some (κ, p, inv) →
      (cs.setNode κ p').toCForest (ws ++ more) nm' = (cs.toCForest ws nm).growAt cn (W, A, B)
  | .nil, _, _, _, _, hc => by simp [RForest.cornerCrossing] at hc
  | .cons t rest, hb, hk, hnk, hnd, hc => by
      simp only [RForest.NodesBelow, RForest.keys, List.mem_append, RForest.cornerNames] at hb hk hnk hnd
      rw [List.nodup_append] at hnd hnk
      simp only [RForest.setNode, RForest.toCForest, CForest.growAt]
      simp only [RForest.cornerCrossing] at hc
      cases ht : t.cornerCrossing cn with
      | some x =>
          rw [ht, Option.some_or] at hc
          cases hc
          have hm := RTree.mem_cornerNames_of_cornerCrossing cn t ht
          have hr : cn ∉ rest.cornerNames := fun h => hnd.2.2 cn hm cn h rfl
          have hκt : κ ∈ t.keys := RTree.crossingKeys_sub_keys t κ (RTree.cornerCrossing_spec cn t ht).1
          have hκr : κ ∉ rest.keys := fun h => hnk.2.2 κ hκt κ h rfl
          rw [RTree.toCTree_setNode ws more hB nm nm' cn κ p p' inv W A B hj t hb.1
              (fun κ' h => hk κ' (Or.inl h)) hnk.1 hnd.1 ht,
            RForest.setNode_of_not_mem κ p' rest hκr,
            RForest.toCForest_append ws more hB nm nm' rest hb.2 (fun κ' h => hk κ' (Or.inr h) (fun e => hκr (e ▸ h))),
            CForest.growAt_of_not_mem cn _ _ (by rw [RForest.leaves_toCForest]; exact hr)]
      | none =>
          rw [ht, Option.none_or] at hc
          have hmr : cn ∈ rest.cornerNames := by
            by_contra hn
            rw [RForest.cornerCrossing_of_not_mem cn rest hn] at hc
            cases hc
          have htn : cn ∉ t.cornerNames := fun h => hnd.2.2 cn h cn hmr rfl
          have hκr : κ ∈ rest.keys := RForest.crossingKeys_sub_keys rest κ (RForest.cornerCrossing_spec cn rest hc).1
          have hκt : κ ∉ t.keys := fun h => hnk.2.2 κ h κ hκr rfl
          rw [RForest.toCForest_setNode ws more hB nm nm' cn κ p p' inv W A B hj rest hb.2
              (fun κ' h => hk κ' (Or.inr h)) hnk.2.1 hnd.2.1 hc,
            RTree.setNode_of_not_mem κ p' t hκt,
            RTree.toCTree_append ws more hB nm nm' t hb.1 (fun κ' h => hk κ' (Or.inl h) (fun e => hκt (e ▸ h))),
            CTree.growAt_of_not_mem cn _ _ (by rw [RTree.leaves_toCTree]; exact htn)]
end

mutual
/-- **A new crossing on the bare corner leaf** stands for the old tree of the diagram with the strip `(W, A, B)` on
the leaf. -/
theorem RTree.toCTree_substCorner (ws more : WordProgram) (hB : Backward ws) (nm nm' : Naming) (cn κ p' : ℕ)
    (W : Word) (A B : List ℕ) (hj : PassJoin ws (ws ++ more) nm nm' κ p' true W A B none) :
    ∀ t : RTree, t.NodesBelow ws.length → (∀ κ' ∈ t.keys, ∀ s i, nm' κ' s i = nm κ' s i) →
      cn ∈ t.cornerNames → t.cornerNames.Nodup → t.cornerCrossing cn = none →
      (RTree.substCorner cn (.crossing κ p' true (.corner cn)) t).toCTree (ws ++ more) nm' =
        (t.toCTree ws nm).growAt cn (W, A, B)
  | .equality cs, hb, hk, hm, hnd, hc => by
      simp only [RTree.substCorner, RTree.toCTree, CTree.growAt]
      rw [RForest.toCForest_substCorner ws more hB nm nm' cn κ p' W A B hj cs hb hk hm hnd hc]
  | .crossing key q i c, hb, hk, hm, hnd, hc => by
      simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.cornerNames] at hb hk hm hnd
      have hcn : c.isCornerOf cn = false := by
        cases h : c.isCornerOf cn
        · rfl
        · simp [RTree.cornerCrossing, h] at hc
      simp only [RTree.cornerCrossing, hcn, Bool.false_eq_true, ↓reduceIte] at hc
      have hc' : RTree.substCorner cn (.crossing κ p' true (.corner cn)) c ≠ .corner cn := by
        cases c with
        | corner c₀ =>
            have : c₀ ≠ cn := by simpa [RTree.isCornerOf] using hcn
            simp [RTree.substCorner, this]
        | _ => simp [RTree.substCorner]
      simp only [RTree.substCorner, RTree.toCTree, CTree.growAt,
        RTree.isLeafOf_toCTree' ws nm cn c hcn, Bool.false_eq_true, ↓reduceIte,
        show crossWord (ws ++ more) q i = crossWord ws q i by
          simp [crossWord, WordProgram.word_append ws more hb.1],
        names_congr nm nm' key nearSide 0 _ (hk.1 _), names_congr nm nm' key farSide 0 _ (hk.1 _)]
      rw [RTree.toCTree_substCorner ws more hB nm nm' cn κ p' W A B hj c hb.2 hk.2 hm hnd hc]
  | .readout _ _ _ _, _, _, hm, _, _ => by simp [RTree.cornerNames] at hm
  | .corner c, _, _, hm, _, _ => by
      have hck : cn = c := by simpa [RTree.cornerNames] using hm
      subst hck
      obtain ⟨hw, ha, hb'⟩ := hj
      simp only [Option.elim, List.append_nil, List.nil_append] at hw ha hb'
      rw [hw] at ha hb'
      simp only [RTree.substCorner, ↓reduceIte, RTree.toCTree, CTree.growAt]
      rw [hw, ha, hb']

theorem RForest.toCForest_substCorner (ws more : WordProgram) (hB : Backward ws) (nm nm' : Naming) (cn κ p' : ℕ)
    (W : Word) (A B : List ℕ) (hj : PassJoin ws (ws ++ more) nm nm' κ p' true W A B none) :
    ∀ cs : RForest, cs.NodesBelow ws.length → (∀ κ' ∈ cs.keys, ∀ s i, nm' κ' s i = nm κ' s i) →
      cn ∈ cs.cornerNames → cs.cornerNames.Nodup → cs.cornerCrossing cn = none →
      (RForest.substCorner cn (.crossing κ p' true (.corner cn)) cs).toCForest (ws ++ more) nm' =
        (cs.toCForest ws nm).growAt cn (W, A, B)
  | .nil, _, _, hm, _, _ => by simp [RForest.cornerNames] at hm
  | .cons t rest, hb, hk, hm, hnd, hc => by
      simp only [RForest.NodesBelow, RForest.keys, List.mem_append, RForest.cornerNames] at hb hk hm hnd
      rw [List.nodup_append] at hnd
      simp only [RForest.cornerCrossing] at hc
      have hct : t.cornerCrossing cn = none := by
        cases h : t.cornerCrossing cn
        · rfl
        · rw [h, Option.some_or] at hc; cases hc
      rw [hct, Option.none_or] at hc
      simp only [RForest.substCorner, RForest.toCForest, CForest.growAt]
      rcases hm with hm | hm
      · have hr : cn ∉ rest.cornerNames := fun h => hnd.2.2 cn hm cn h rfl
        rw [RTree.toCTree_substCorner ws more hB nm nm' cn κ p' W A B hj t hb.1 (fun κ' h => hk κ' (Or.inl h)) hm
            hnd.1 hct,
          RForest.substCorner_of_not_mem cn _ rest hr,
          RForest.toCForest_append ws more hB nm nm' rest hb.2 (fun κ' h => hk κ' (Or.inr h)),
          CForest.growAt_of_not_mem cn _ _ (by rw [RForest.leaves_toCForest]; exact hr)]
      · have ht : cn ∉ t.cornerNames := fun h => hnd.2.2 cn h cn hm rfl
        rw [RForest.toCForest_substCorner ws more hB nm nm' cn κ p' W A B hj rest hb.2
            (fun κ' h => hk κ' (Or.inr h)) hm hnd.2.1 hc,
          RTree.substCorner_of_not_mem cn _ t ht,
          RTree.toCTree_append ws more hB nm nm' t hb.1 (fun κ' h => hk κ' (Or.inl h)),
          CTree.growAt_of_not_mem cn _ _ (by rw [RTree.leaves_toCTree]; exact ht)]
end

end SymPlGH.Paper.Section14Record
