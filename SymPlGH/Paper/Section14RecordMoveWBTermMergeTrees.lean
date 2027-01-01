module

public import SymPlGH.Paper.Section14RecordMoveWBBareMerged

/-!
# The unshaded bigon on records: the trees of the merge (Theorem 14.10)

The merge of the unshaded bigon removes, from the tree of each vertex of the bigon, the chain on the stem of the
deleted corner: the corner leaf of the deleted `P` with its one crossing (or bare), and the bare corner leaf of the
deleted `Q`. On a record tree this is `RTree.dropEq` below the root crossing of the visit (`RTree.dropAt`): the chain
leaves its equality tensor, which becomes its one remaining child, or empty. A record tree with the structure of the
cleaned state tree keeps it when the chain leaves both (`merged_dropEq`, `merged_dropAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## Cleaned trees -/

mutual
/-- **A cleaned tree is no strip through the empty word with no legs.** -/
theorem CTree.clean_strip_ne : ∀ (T : CTree) {W : Word} {a b : List ℕ} {c : CTree}, T.clean = .strip W a b c →
    ¬ (W = [] ∧ a = [] ∧ b = [])
  | .copy cs, W, a, b, c, h => by
      simp only [CTree.clean] at h
      match hc : cs.clean, h with
      | .cons u .nil, h => exact CForest.clean_head_strip_ne cs hc h
      | .nil, h => simp [CForest.collapse] at h
      | .cons _ (.cons _ _), h => simp [CForest.collapse] at h
  | .strip W' a' b' c', W, a, b, c, h => by
      simp only [CTree.clean] at h
      split at h
      · exact CTree.clean_strip_ne c' h
      · rename_i hne
        simp only [CTree.strip.injEq] at h
        obtain ⟨rfl, rfl, rfl, -⟩ := h
        exact hne
  | .decoder _ _, _, _, _, _, h => by simp [CTree.clean] at h
  | .leaf _, _, _, _, _, h => by simp [CTree.clean] at h

theorem CForest.clean_head_strip_ne : ∀ (cs : CForest) {u : CTree} {rest : CForest}, cs.clean = .cons u rest →
    ∀ {W : Word} {a b : List ℕ} {c : CTree}, u = .strip W a b c → ¬ (W = [] ∧ a = [] ∧ b = [])
  | .nil, _, _, h, _, _, _, _, _ => by simp [CForest.clean] at h
  | .cons t rest', u, rest, h, W, a, b, c, hu => by
      simp only [CForest.clean] at h
      split at h
      · exact CForest.clean_head_strip_ne rest' h hu
      · simp only [CForest.cons.injEq] at h
        exact CTree.clean_strip_ne t (h.1.trans hu)
end

mutual
/-- **A cleaned tree that is an equality tensor has no further leg or at least two.** -/
theorem CTree.clean_copy_len : ∀ (T : CTree) {inner : CForest}, T.clean = .copy inner →
    inner = .nil ∨ 2 ≤ inner.toList.length
  | .copy cs, inner, h => by
      simp only [CTree.clean] at h
      match hc : cs.clean, h with
      | .cons u .nil, h => exact CForest.clean_head_copy_len cs hc h
      | .nil, h =>
          simp only [CForest.collapse, CTree.copy.injEq] at h
          exact Or.inl h.symm
      | .cons _ (.cons _ _), h =>
          simp only [CForest.collapse, CTree.copy.injEq] at h
          subst h
          exact Or.inr (by simp [CForest.toList])
  | .strip W' a' b' c', inner, h => by
      simp only [CTree.clean] at h
      split at h
      · exact CTree.clean_copy_len c' h
      · simp at h
  | .decoder _ _, _, h => by simp [CTree.clean] at h
  | .leaf _, _, h => by simp [CTree.clean] at h

theorem CForest.clean_head_copy_len : ∀ (cs : CForest) {u : CTree} {rest : CForest}, cs.clean = .cons u rest →
    ∀ {inner : CForest}, u = .copy inner → inner = .nil ∨ 2 ≤ inner.toList.length
  | .nil, _, _, h, _, _ => by simp [CForest.clean] at h
  | .cons t rest', u, rest, h, inner, hu => by
      simp only [CForest.clean] at h
      split at h
      · exact CForest.clean_head_copy_len rest' h hu
      · simp only [CForest.cons.injEq] at h
        exact CTree.clean_copy_len t (h.1.trans hu)
end

/-- The children of a cleaned forest are not empty equality tensors, and its equality tensors have at least two
further legs. -/
theorem CForest.clean_child_copy : ∀ (cs : CForest) {u : CTree}, u ∈ cs.clean.toList → ∀ {inner : CForest},
    u = .copy inner → 2 ≤ inner.toList.length
  | .nil, u, h, _, _ => by simp [CForest.clean, CForest.toList] at h
  | .cons t rest, u, h, inner, hu => by
      simp only [CForest.clean] at h
      split at h
      · exact CForest.clean_child_copy rest h hu
      · rename_i hne
        simp only [CForest.toList, List.mem_cons] at h
        rcases h with rfl | h
        · rcases CTree.clean_copy_len t hu with h' | h'
          · subst h'
            simp [hu, CTree.isEmptyCopy] at hne
          · exact h'
        · exact CForest.clean_child_copy rest h hu

theorem toList_forestApp : ∀ (a b : CForest), (forestApp a b).toList = a.toList ++ b.toList
  | .nil, _ => rfl
  | .cons t rest, b => by simp [forestApp, CForest.toList, toList_forestApp rest b]

/-- **A forest of a record merged with the children of a COPY vertex of the state is no shorter.** -/
theorem CForest.MergedF.length_le : ∀ {cs CS : CForest}, CForest.MergedF cs CS → CS.toList.length ≤ cs.toList.length
  | _, _, .nil => le_rfl
  | _, _, .cons _ _ _ _ _ h => by simpa [CForest.toList] using (CForest.MergedF.length_le h)
  | _, _, .splice _ inner rest hne h => by
      have := CForest.MergedF.length_le h
      rw [toList_forestApp] at this
      have hi : 1 ≤ inner.toList.length := by
        cases inner with
        | nil => exact absurd rfl hne
        | cons _ _ => simp [CForest.toList]
      simp only [CForest.toList, List.length_cons, List.length_append] at this ⊢
      omega

/-! ## Dropping the chain of a corner -/

/-- **The chain on the stem of the corner `k`**: the corner leaf, bare or under one crossing. -/
def RTree.chainTo (k : ℕ) : RTree → Bool
  | .corner c => decide (c = k)
  | .crossing _ _ _ (.corner c) => decide (c = k)
  | _ => false

/-- An equality tensor with the given further legs, one further leg being that leg. -/
def RForest.collapseR : RForest → RTree
  | .cons t .nil => t
  | cs => .equality cs

/-- **The tree without the chain of the corner `k`** at its first child (or as the whole tree). -/
def RTree.dropEq (k : ℕ) : RTree → RTree
  | .equality (.cons a rest) => if a.chainTo k then rest.collapseR else .equality (.cons a rest)
  | t => if t.chainTo k then .equality .nil else t

/-- **The tree of a vertex without the chain of the corner `k`**, below the root crossing when there is one. -/
def RTree.dropAt (root : Bool) (k : ℕ) (t : RTree) : RTree :=
  if root then
    match t with
    | .crossing κ p i c => .crossing κ p i (c.dropEq k)
    | t => t.dropEq k
  else t.dropEq k

theorem RTree.dropEq_chain {k : ℕ} {Ar : RTree} (h : Ar.chainTo k = true) : Ar.dropEq k = .equality .nil := by
  match Ar, h with
  | .corner c, h => simp only [RTree.dropEq, h, if_true]
  | .crossing _ _ _ (.corner c), h => simp only [RTree.dropEq, h, if_true]

theorem RTree.chainTo_shape {k : ℕ} {Ar : RTree} (h : Ar.chainTo k = true) :
    Ar = .corner k ∨ ∃ κ p i, Ar = .crossing κ p i (.corner k) := by
  match Ar, h with
  | .corner c, h => exact Or.inl (by simpa [RTree.chainTo] using h)
  | .crossing κ p i (.corner c), h => exact Or.inr ⟨κ, p, i, by simpa [RTree.chainTo] using h⟩

/-- A forest merged with children whose first child is no equality tensor matches it child by child there. -/
theorem mergedF_cons_invR {a X : CTree} {as YS : CForest} (hX : ∀ inner, X ≠ .copy inner) :
    CForest.MergedF (.cons a as) (.cons X YS) → CForest.MergedF as YS := by
  intro h
  generalize ha : CForest.cons a as = cs at h
  generalize hb : CForest.cons X YS = CS at h
  cases h with
  | nil => cases ha
  | cons _ _ _ _ _ hs =>
      cases ha; cases hb; exact hs
  | splice _ inner rest _ _ =>
      cases hb
      exact absurd rfl (hX inner)

/-- The tree of a chain is no equality tensor. -/
theorem merged_chain_not_copy {ws : WordProgram} {nm : Naming} {k : ℕ} {Ar : RTree} (h : Ar.chainTo k = true)
    {CS : CForest} (hm : CTree.Merged (Ar.toCTree ws nm) (.copy CS)) : False := by
  rcases RTree.chainTo_shape h with rfl | ⟨κ, p, i, rfl⟩
  · have := merged_leaf_inv hm
    simp at this
  · obtain ⟨P, C, e, -, -, -, hne, -, -⟩ := merged_strip_inv hm
    cases P with
    | nil => exact hne rfl
    | cons x P => simp [stackOn] at e

/-- **The structure survives dropping the chain**: a record tree with the structure of the cleaned COPY vertex whose
first child is the chain `A` keeps it, without the chain, against the COPY vertex without `A`. -/
theorem merged_dropEq {ws : WordProgram} {nm : Naming} {k : ℕ} {A : CTree} {Tg : CForest} {body Ar : RTree}
    {rest : RForest} (hAr : Ar.chainTo k = true) (hbody : body = .equality (.cons Ar rest) ∨ body = Ar)
    (hA : ∀ inner, A.clean ≠ .copy inner)
    (h : CTree.Merged (body.toCTree ws nm) (CTree.copy (.cons A Tg)).clean) :
    CTree.Merged ((body.dropEq k).toCTree ws nm) (CTree.copy Tg).clean := by
  have hAe : A.clean.isEmptyCopy = false := by
    cases hc : A.clean with
    | copy cs => exact absurd hc (hA cs)
    | _ => rfl
  have hX : (CTree.copy (.cons A Tg)).clean = (CForest.cons A.clean Tg.clean).collapse := by
    rw [CTree.clean_copy]
    simp only [CForest.clean, hAe, Bool.false_eq_true, if_false]
  rw [hX] at h
  rw [CTree.clean_copy]
  rcases hbody with rfl | rfl
  · -- the chain below an equality tensor with further children
    simp only [RTree.dropEq, hAr, if_true]
    simp only [RTree.toCTree, RForest.toCForest] at h
    obtain ⟨CS, hCS, hmf⟩ := merged_copy_inv h
    -- the children of the cleaned state vertex
    match hT : Tg.clean, hCS with
    | .nil, hCS =>
        simp only [CForest.collapse] at hCS
        exact absurd hCS (hA _)
    | .cons U TS, hCS =>
        have hCS' : CS = .cons A.clean (.cons U TS) := by
          simp only [CForest.collapse] at hCS
          exact (CTree.copy.inj hCS).symm
        subst hCS'
        have hrest : CForest.MergedF (rest.toCForest ws nm) (.cons U TS) := mergedF_cons_invR hA hmf
        have hUc : ∀ inner, U = .copy inner → 2 ≤ inner.toList.length := fun inner hu =>
          CForest.clean_child_copy Tg (u := U) (by rw [hT]; exact List.mem_cons_self) hu
        match rest, hrest with
        | .nil, hrest => exact absurd (mergedF_nil_left hrest) (by simp)
        | .cons t₁ .nil, hrest =>
            simp only [RForest.collapseR]
            simp only [RForest.toCForest] at hrest
            cases hrest with
            | cons _ _ _ _ h₁ hs =>
                rw [mergedF_nil_left hs]
                exact h₁
            | splice _ inner rest' hne hs =>
                have hl := CForest.MergedF.length_le hs
                rw [toList_forestApp] at hl
                have h2 := hUc inner rfl
                simp [CForest.toList] at hl
                omega
        | .cons t₁ (.cons t₂ rr), hrest =>
            simp only [RForest.collapseR, RTree.toCTree]
            match TS, hrest with
            | .nil, hrest =>
                simp only [CForest.collapse]
                cases hrest with
                | cons _ _ _ _ _ hs =>
                    have := mergedF_nil_right hs
                    simp [RForest.toCForest] at this
                | splice _ inner _ _ hs =>
                    rw [forestApp_nil] at hs
                    exact .copy _ _ hs
            | .cons V TS', hrest =>
                simp only [CForest.collapse]
                exact .copy _ _ hrest
  · -- the chain is the whole tree: the vertex has no other child
    rw [RTree.dropEq_chain hAr]
    match hT : Tg.clean, h with
    | .nil, _ => exact .copy _ _ .nil
    | .cons U TS, h =>
        simp only [CForest.collapse] at h
        exact (merged_chain_not_copy hAr h).elim

/-- **The structure survives dropping the chain below the root crossing**: the root crossing of the record tree stands
for the root strip `W, a, b` of the state tree (nonempty), above a COPY vertex whose first child is the chain. -/
theorem merged_dropEq_root {ws : WordProgram} {nm : Naming} {k κ p : ℕ} {inv : Bool} {W : Word} {a b : List ℕ}
    {A : CTree} {Tg : CForest} {body Ar : RTree} {rest : RForest}
    (hW : crossWord ws p inv = W) (ha : names nm κ nearSide 0 W.length = a) (hb : names nm κ farSide 0 W.length = b)
    (hne : ¬ (W = [] ∧ a = [] ∧ b = []))
    (hAr : Ar.chainTo k = true) (hbody : body = .equality (.cons Ar rest) ∨ body = Ar)
    (hA : ∀ inner, A.clean ≠ .copy inner)
    (h : CTree.Merged ((RTree.crossing κ p inv body).toCTree ws nm) (CTree.strip W a b (.copy (.cons A Tg))).clean) :
    CTree.Merged ((RTree.crossing κ p inv (body.dropEq k)).toCTree ws nm) (CTree.strip W a b (.copy Tg)).clean := by
  simp only [RTree.toCTree, hW, ha, hb] at h ⊢
  rw [CTree.clean_strip _ hne] at h ⊢
  obtain ⟨P, C, e, eW, ea, eb, hP, hs, hm⟩ := merged_strip_inv h
  obtain ⟨⟨W₁, a₁, b₁⟩, P', rfl⟩ : ∃ x P', P = x :: P' := by
    cases P with
    | nil => exact absurd rfl hP
    | cons x P' => exact ⟨x, P', rfl⟩
  simp only [stackOn, CTree.strip.injEq] at e
  obtain ⟨rfl, rfl, rfl, e⟩ := e
  -- the rest of the stack is empty: it would be strips through the empty word over a cleaned tree
  have hP' : P' = [] := by
    cases P' with
    | nil => rfl
    | cons y P'' =>
        exfalso
        obtain ⟨W₂, a₂, b₂⟩ := y
        have hw : stackWord ((W₂, a₂, b₂) :: P'') ++ W = W := by simpa [stackWord] using eW.symm
        have hW₂ : W₂ = [] := by
          have := congrArg List.length hw
          simp [stackWord] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        obtain ⟨h₁, h₂⟩ := hs (W₂, a₂, b₂) (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hW₂] at h₁ h₂
        have ha₂ : a₂ = [] := List.eq_nil_of_length_eq_zero h₁
        have hb₂ : b₂ = [] := List.eq_nil_of_length_eq_zero h₂
        simp only [stackOn] at e
        exact CTree.clean_strip_ne _ e ⟨hW₂, ha₂, hb₂⟩
  subst hP'
  simp only [stackOn] at e
  subst e
  have hm' := merged_dropEq hAr hbody hA hm
  have := CTree.Merged.strip [(W, a, b)] _ _ (List.cons_ne_nil _ _) hs hm'
  simpa [stackWord, stackA, stackB, stackOn] using this

end SymPlGH.Paper.Section14Record
