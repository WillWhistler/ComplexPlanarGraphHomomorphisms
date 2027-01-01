module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvProgFull

/-!
# The unshaded bigon on records: the strings of the items after the vacuum step (Theorem 14.10, `The content`)

An item away from the joined crossing reads the same string after the vacuum step (`vacFull_itemWord_old`); the near
side of the joined crossing reads the dual of `M` followed by the string of the old crossing, read backwards, and its
far side `M` followed by the string of the old crossing (`vacFull_itemWord_near`, `vacFull_itemWord_far`): the joined
crossing is by the passage, its node reads `M` and then the old string, and the old crossing was by the passage too.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

mutual
theorem RTree.invOf_none_vi {key : ℕ} : ∀ {t : RTree}, key ∉ t.keys → t.invOf key = none
  | .equality cs, h => RForest.invOf_none_vi (t := cs) h
  | .crossing k _ _ c, h => by
    simp only [RTree.keys, List.mem_cons, not_or] at h
    simp only [RTree.invOf, if_neg (Ne.symm h.1)]
    exact RTree.invOf_none_vi h.2
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.invOf_none_vi {key : ℕ} : ∀ {t : RForest}, key ∉ t.keys → t.invOf key = none
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.keys, List.mem_append, not_or] at h
    rw [RForest.invOf, RTree.invOf_none_vi h.1]
    exact RForest.invOf_none_vi h.2
end

/-- The orientation the strings of a key read with. -/
def headInv (ts : List RTree) (key : ℕ) : Bool := (ts.map (RTree.invOf key)).reduceOption.headD false

theorem itemWord_eq_headInv (r : Record) (it : RItem) :
    r.itemWord it = match it.side with
      | some false => WordNode.dualWord (crossWord r.program it.node (headInv r.rtrees it.key))
      | some true => crossWord r.program it.node (headInv r.rtrees it.key)
      | none => r.program.word it.node := rfl

theorem invOf_wrap (o : Option RForest) (X : RTree) (key : ℕ) :
    (vacWrap o X).invOf key = (X.invOf key).orElse fun _ => o.elim none (RForest.invOf key) := by
  cases o with
  | none => simp only [vacWrap]; cases X.invOf key <;> rfl
  | some rest => rfl

theorem headInv_split (L R : List RTree) (X X' : RTree) (key : ℕ) (h : X'.invOf key = X.invOf key) :
    headInv (L ++ X' :: R) key = headInv (L ++ X :: R) key := by
  simp [headInv, h]

theorem headInv_unique (L R : List RTree) (X : RTree) (key : ℕ) (hL : ∀ t ∈ L, key ∉ t.keys)
    {v : Bool} (hX : X.invOf key = some v) : headInv (L ++ X :: R) key = v := by
  have e : L.findSome? (fun x => RTree.invOf key x) = none :=
    List.findSome?_eq_none_iff.mpr fun t ht => RTree.invOf_none_vi (hL t ht)
  simp [headInv, hX, List.reduceOption, e]

section Words

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- **The orientations after the joined crossing**: the old keys keep theirs; the new key and the key of the old
crossing read by the passage. -/
theorem vac_headInv (C : VacCtx K letters r i kb kz ps) (M : Letter) {r' : Record}
    (hs : VacSame (r.vacTrees i M) r') :
    (∀ key, key ≠ r.vacFreshKey → (∀ x ∈ r.vacCross i, key ≠ x.1) → headInv r'.rtrees key = headInv r.rtrees key) ∧
      headInv r'.rtrees r.vacFreshKey = false ∧ (∀ x ∈ r.vacCross i, headInv r.rtrees x.1 = false ∧ x.2.2 = false) := by
  have hS := C.stage
  obtain ⟨L, R, o, T, h₀, h₁, ho, hT, hc⟩ := vac_trees_lists C M
  have hT' : r'.trees = (r.vacTrees i M).trees := by simp only [Record.trees, hs.vertexTrees, hs.stretches]
  have e' : r'.rtrees = L ++ vacWrap o (vacTop r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb) :: R := by
    rw [Record.vac_rtrees_eq_trees, hT', h₁]
  have e : r.rtrees = L ++ vacWrap o T :: R := by rw [Record.vac_rtrees_eq_trees, h₀]
  have hk := hS.keysNodup
  rw [e] at hk
  have hfresh : ∀ t ∈ r.rtrees, r.vacFreshKey ∉ t.keys := fun t ht hm =>
    Nat.lt_irrefl _ (Record.key_lt_vacFreshKey (List.mem_flatMap.mpr ⟨t, ht, hm⟩))
  refine ⟨fun key h₁ h₂ => ?_, ?_, fun x hx => ?_⟩
  · rw [e', e]
    refine headInv_split L R _ _ key ?_
    rw [invOf_wrap, invOf_wrap]
    have hT₁ : T.invOf key = none := RTree.invOf_none_vi (by
      rw [(vacT_facts hT).2.1, ← hc]; intro hm
      rcases hcx : r.vacCross i with _ | x
      · rw [hcx] at hm; simp at hm
      · rw [hcx] at hm; simp at hm; exact h₂ x (by rw [hcx]; rfl) hm)
    have hq : (vacTop r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb).invOf key = none := by
      simp [vacTop, RTree.invOf, Ne.symm h₁]
    rw [hT₁, hq]
  · rw [e']
    refine headInv_unique L R _ _ (fun t ht => hfresh t (by rw [e]; exact List.mem_append_left _ ht)) ?_
    rw [invOf_wrap]; simp [vacTop, RTree.invOf]
  · rw [hc] at hx
    obtain ⟨x1, x2, x3⟩ := x
    rcases hT with rfl | ⟨κ, p, rfl⟩
    · simp [RTree.crossAt] at hx
    · simp [RTree.crossAt, RTree.cornerName?] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      refine ⟨?_, rfl⟩
      rw [e]
      have hLk : ∀ t ∈ L, κ ∉ t.keys := by
        intro t ht hm
        rw [List.flatMap_append, List.flatMap_cons] at hk
        exact (List.nodup_append.mp hk).2.2 κ (List.mem_flatMap.mpr ⟨t, ht, hm⟩) κ
          (List.mem_append_left _ (by rw [(vacWrap_lists o _).1]; simp [RTree.keys])) rfl
      refine headInv_unique L R _ _ hLk ?_
      rw [invOf_wrap]; simp [RTree.invOf]

end Words

end SymPlGH.Paper.Section14Record
