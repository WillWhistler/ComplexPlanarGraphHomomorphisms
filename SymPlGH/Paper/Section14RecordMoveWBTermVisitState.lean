module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSubst
public import SymPlGH.Paper.Section14OpenUnmarkedCleanCanon

/-!
# The unshaded bigon on records: the cleaned trees after the visit (Theorem 14.10, `The diagram`)

A vertex tree after the host visit is its tree with the strips of the visits on the legs of its visited corner leaves
and the strip of the visit of its root corner above the root (`OState.visTree`). Cleaned (the marks made trivial, the
ghosts removed, `OState.canon`), it is the cleaned old tree with the same strips (`clean_visTree`): the strips put in
read no mark and are no ghosts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- Leaves, the marks made trivial and the ghosts removed, of a strip above a tree. -/
theorem stripMarks_strip (W : Word) (a b : List ℕ) (t : CTree) :
    CTree.stripMarks (.strip W a b t) = .strip W a b (CTree.stripMarks t) := rfl

/-- The strip of the visit of a root corner, cleaned. -/
theorem clean_rootVisit (W : Word) (cv : Option (List ℕ × List ℕ)) (t : CTree) :
    (CTree.stripMarks (rootVisit W cv t)).gclean = rootVisit W cv (CTree.stripMarks t).gclean := by
  cases cv with
  | none => rfl
  | some xy => rfl

/-- An entry found by `List.lookup` lies in the list. -/
theorem lookup_some_mem {β : Type} : ∀ (σ : List (ℕ × β)) {j : ℕ} {T : β}, σ.lookup j = some T →
    ∃ p ∈ σ, p.1 = j ∧ p.2 = T
  | [], _, _, h => by simp at h
  | q :: σ, j, T, h => by
    unfold List.lookup at h
    split at h
    · next hq =>
      cases h
      have hq' : q.1 = j := (eq_of_beq hq).symm
      exact ⟨q, List.mem_cons_self, hq', rfl⟩
    · obtain ⟨p, hp, h₁, h₂⟩ := lookup_some_mem σ h
      exact ⟨p, List.mem_cons_of_mem _ hp, h₁, h₂⟩

/-- **A tree with trees in place of some leaves, cleaned**: the cleaned tree with the same trees in place, when each
tree put in has its own key as its only leaf, reads no mark, has no ghost and is none. -/
theorem clean_substMany (σ : List (ℕ × CTree)) (t : CTree) (hnd : (σ.map Prod.fst).Nodup)
    (hl : ∀ p ∈ σ, p.2.leaves = [p.1]) (hm : ∀ p ∈ σ, p.1 ≠ markOne ∧ p.1 ≠ markTwo)
    (hg : ∀ p ∈ σ, p.2.gclean = p.2 ∧ p.2.isGhost = false) :
    (CTree.stripMarks (t.substMany σ)).gclean = CTree.substFn (lookupFn σ) (CTree.stripMarks t).gclean := by
  have e : t.substMany σ = CTree.substFn (lookupFn σ) t := by
    have := CTree.substMany_eq_substFn σ (fun _ => none) t hnd hl (fun _ _ => rfl) (fun _ _ h => by cases h)
    rw [CTree.substFn_of_none _ t (fun _ _ => rfl)] at this
    rw [this]; rfl
  have hlk : ∀ j T, lookupFn σ j = some T → ∃ p ∈ σ, p.1 = j ∧ p.2 = T := fun j T h => lookup_some_mem σ h
  have hnone : ∀ k, (k = markOne ∨ k = markTwo) → lookupFn σ k = none := by
    intro k hk
    cases h : lookupFn σ k with
    | none => rfl
    | some T =>
      obtain ⟨p, hp, rfl, -⟩ := hlk _ T h
      rcases hk with hk | hk
      · exact absurd hk (hm p hp).1
      · exact absurd hk (hm p hp).2
  rw [e, CTree.stripMarks_substFn _ (hnone _ (.inl rfl)) (hnone _ (.inr rfl)) (fun j T h => by
      obtain ⟨p, hp, rfl, rfl⟩ := hlk j T h
      rw [hl p hp, List.mem_singleton, List.mem_singleton]
      exact ⟨fun e => (hm p hp).1 e.symm, fun e => (hm p hp).2 e.symm⟩),
    CTree.gclean_substFn _ (fun j T h => by obtain ⟨p, hp, rfl, rfl⟩ := hlk j T h; exact hg p hp)]

/-- **A vertex tree after the visit, cleaned**: the cleaned old tree with the strips of the visits of its corner
leaves in place and the strip of its root corner above it. -/
theorem clean_visTree {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (W : Word)
    (csd : D → Option (List ℕ × List ℕ)) (v : VRec D)
    (hnd : ((st.leafVisits W csd v.ds).map Prod.fst).Nodup)
    (hm : ∀ d ∈ v.ds, (csd d).isSome = true → st.cname d ≠ markOne ∧ st.cname d ≠ markTwo) :
    (CTree.stripMarks (st.visTree W csd v)).gclean =
      rootVisit W (csd v.root) (CTree.substFn (lookupFn (st.leafVisits W csd v.ds)) (CTree.stripMarks v.tree).gclean) := by
  unfold OState.visTree
  rw [clean_rootVisit]
  congr 1
  refine clean_substMany _ _ hnd ?_ ?_ ?_
  · intro p hp
    obtain ⟨d, -, xy, -, rfl⟩ := mem_leafVisits st _ csd hp
    rfl
  · intro p hp
    obtain ⟨d, hd, xy, hc, rfl⟩ := mem_leafVisits st _ csd hp
    exact hm d hd (by rw [hc]; rfl)
  · intro p hp
    obtain ⟨d, -, xy, -, rfl⟩ := mem_leafVisits st _ csd hp
    exact ⟨rfl, rfl⟩

/-! ## The record trees after the visit -/

/-- The strip of a visit on a corner leaf, read from the crossing with the key `κ`: leaving at its near side, entering
at its far side. -/
def visitAt (ws : WordProgram) (nm : Naming) (P κ c : ℕ) : CTree :=
  visitStrip (ws.word P) (names nm κ farSide 0 (ws.word P).length) (names nm κ nearSide 0 (ws.word P).length) c

/-- **The crossing by the dual of a string on a corner leaf is the strip of a visit.** -/
theorem toCTree_crossing_corner (ws : WordProgram) (nm : Naming) (κ P c : ℕ) :
    (RTree.crossing κ P true (.corner c)).toCTree ws nm = visitAt ws nm P κ c := by
  simp only [RTree.toCTree, crossWord, if_true, visitAt, visitStrip, length_dualWord']

/-- The strip of a visit with a nonempty word is its own cleaning and no empty tensor, and has itself as its
structure. -/
theorem visitAt_facts (ws : WordProgram) (nm : Naming) (P κ c : ℕ) (hW : ws.word P ≠ []) :
    (visitAt ws nm P κ c).clean = visitAt ws nm P κ c ∧ (visitAt ws nm P κ c).isEmptyCopy = false ∧
      CTree.Merged (visitAt ws nm P κ c) (visitAt ws nm P κ c) := by
  have hd : WordNode.dualWord (ws.word P) ≠ [] := fun h => hW (by
    have := congrArg List.length h; rw [length_dualWord'] at this; exact List.length_eq_zero_iff.mp this)
  have hm := merged_strip_leaf (WordNode.dualWord (ws.word P)) (names nm κ nearSide 0 (ws.word P).length)
    (names nm κ farSide 0 (ws.word P).length) c hd (by simp [length_names, length_dualWord'])
    (by simp [length_names, length_dualWord'])
  have hc : (visitAt ws nm P κ c).clean = visitAt ws nm P κ c := by
    simp only [visitAt, visitStrip]
    rw [CTree.clean_strip _ (fun h => hd h.1)]; rfl
  refine ⟨hc, rfl, ?_⟩
  have e : visitAt ws nm P κ c = .strip (WordNode.dualWord (ws.word P)) (names nm κ nearSide 0 (ws.word P).length)
      (names nm κ farSide 0 (ws.word P).length) (.leaf c) := rfl
  rw [e] at hc ⊢
  rw [hc] at hm
  exact hm

/-- **A vertex tree of the record after the visit has the structure of the cleaned state tree after the visit**:
the crossings on the legs of the visited corner leaves (keys `g`) stand for the strips put in their place (`F`), and
the crossing above the root for the strip of the visit of the root corner. -/
theorem visit_merged {ws : WordProgram} {nm nm' : Naming} {t : RTree} {T : CTree} {P : ℕ}
    (hold : CTree.Merged (t.toCTree ws nm) T.clean) (hnm : ∀ κ ∈ t.keys, nm' κ = nm κ) (hW : ws.word P ≠ [])
    (g : ℕ → Option ℕ) (ρ : Option ℕ) (cv : Option (List ℕ × List ℕ))
    (hρ : ∀ κ, ρ = some κ → ∃ xy, cv = some xy ∧ xy.1 = names nm' κ nearSide 0 (ws.word P).length ∧
      xy.2 = names nm' κ farSide 0 (ws.word P).length)
    (hρn : ρ = none ↔ cv = none) :
    CTree.Merged ((match ρ with
        | some κ => RTree.crossing κ P false (RTree.visitLeaves g P t)
        | none => RTree.visitLeaves g P t).toCTree ws nm')
      (rootVisit (ws.word P) cv (CTree.substFn (fun c => (g c).map fun κ => visitAt ws nm' P κ c) T)).clean := by
  set F : ℕ → Option CTree := fun c => (g c).map fun κ => visitAt ws nm' P κ c with hF
  have hFf : ∀ j S, F j = some S → S.clean = S ∧ S.isEmptyCopy = false := by
    intro j S h
    simp only [hF, Option.map_eq_some_iff] at h
    obtain ⟨κ, -, rfl⟩ := h
    exact ⟨(visitAt_facts ws nm' P κ j hW).1, (visitAt_facts ws nm' P κ j hW).2.1⟩
  have inner : CTree.Merged ((RTree.visitLeaves g P t).toCTree ws nm') (CTree.substFn F T).clean := by
    rw [RTree.toCTree_visitLeaves, RTree.toCTree_congr ws nm nm' t hnm, CTree.clean_substFn F hFf]
    have hfun : (fun c => (g c).map fun κ => (RTree.crossing κ P true (.corner c)).toCTree ws nm') = F := by
      funext c; simp only [hF, toCTree_crossing_corner]
    rw [hfun]
    refine CTree.Merged.substFn F F (fun _ => Iff.rfl) (fun j S S' h h' => ?_) hold
    rw [h] at h'; cases h'
    simp only [hF, Option.map_eq_some_iff] at h
    obtain ⟨κ, -, rfl⟩ := h
    exact (visitAt_facts ws nm' P κ j hW).2.2
  cases hρc : ρ with
  | none =>
    have hcv : cv = none := hρn.mp hρc
    subst hcv
    simpa [rootVisit] using inner
  | some κ =>
    obtain ⟨xy, hcv, hx, hy⟩ := hρ κ hρc
    subst hcv
    show CTree.Merged (CTree.strip (crossWord ws P false) _ _ _) (CTree.strip (ws.word P) xy.1 xy.2 _).clean
    rw [CTree.clean_strip _ (fun h => hW h.1)]
    have := CTree.Merged.strip [(ws.word P, xy.1, xy.2)] _ _ (List.cons_ne_nil _ _)
      (fun z hz => by
        rw [List.mem_singleton] at hz; subst hz
        exact ⟨by rw [hx, length_names], by rw [hy, length_names]⟩) inner
    simpa [stackWord, stackA, stackB, stackOn, crossWord, hx, hy] using this

/-! ## The stack taken off the leg of the deleted corner -/

theorem chainTo_mem_leaves (k : ℕ) : ∀ {c : CTree}, CTree.chainTo k c = true → k ∈ c.leaves
  | .leaf j, h => by simp [CTree.chainTo] at h; subst h; simp [CTree.leaves]
  | .strip _ _ _ c, h => by simp only [CTree.chainTo] at h; simpa [CTree.leaves] using chainTo_mem_leaves k h
  | .copy _, h => by simp [CTree.chainTo] at h
  | .decoder _ _, h => by simp [CTree.chainTo] at h

mutual
theorem unstackAt_of_not_mem (k : ℕ) : ∀ t : CTree, k ∉ t.leaves → CTree.unstackAt k t = t
  | .copy cs, h => by
    simp only [CTree.unstackAt]; rw [unstackAt_of_not_mem_forest k cs (by simpa [CTree.leaves] using h)]
  | .strip W a b c, h => by
    have h' : k ∉ c.leaves := by simpa [CTree.leaves] using h
    have hc : CTree.chainTo k c = false := by
      cases e : CTree.chainTo k c
      · rfl
      · exact absurd (chainTo_mem_leaves k e) h'
    simp only [CTree.unstackAt, hc, Bool.false_eq_true, if_false]
    rw [unstackAt_of_not_mem k c h']
  | .decoder _ _, _ => rfl
  | .leaf _, _ => rfl

theorem unstackAt_of_not_mem_forest (k : ℕ) : ∀ cs : CForest, k ∉ cs.leaves → CForest.unstackAt k cs = cs
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.leaves, List.mem_append, not_or] at h
    simp only [CForest.unstackAt]
    rw [unstackAt_of_not_mem k t h.1, unstackAt_of_not_mem_forest k rest h.2]
end

/-- A cleaned stack on a leaf is a chain at the leaf, and no equality tensor. -/
theorem clean_stack_chain (k : ℕ) : ∀ ps : StripStack,
    CTree.chainTo k (stackOn ps (.leaf k)).clean = true ∧ (stackOn ps (.leaf k)).clean.isEmptyCopy = false
  | [] => by simp [stackOn, CTree.clean, CTree.chainTo, CTree.isEmptyCopy]
  | (W, a, b) :: ps => by
    obtain ⟨h₁, h₂⟩ := clean_stack_chain k ps
    simp only [stackOn, CTree.clean]
    split
    · exact ⟨h₁, h₂⟩
    · exact ⟨by simpa [CTree.chainTo] using h₁, rfl⟩

theorem CForest.leaves_clean' : ∀ cs : CForest, cs.clean.leaves = cs.leaves := by
  intro cs
  have := CTree.leaves_clean (.copy cs)
  simp only [CTree.clean_copy, CTree.leaves] at this
  rw [← this]
  match cs.clean with
  | .nil => rfl
  | .cons t .nil => simp [CForest.collapse, CForest.leaves]
  | .cons t (.cons u rest) => rfl

/-- **The cleaned tree with the stack taken off the leaf `k`**: an equality tensor whose first child is the stack
on `k`, the others without the leaf `k`, cut at `k`, is the cleaned tree with the bare leaf. -/
theorem unstack_clean_copy (k : ℕ) (ps : StripStack) (R : CForest) (hR : k ∉ R.leaves) :
    CTree.unstackAt k (CTree.copy (.cons (stackOn ps (.leaf k)) R)).clean = (CTree.copy (.cons (.leaf k) R)).clean := by
  obtain ⟨hc, he⟩ := clean_stack_chain k ps
  have hR' : k ∉ R.clean.leaves := by rw [CForest.leaves_clean']; exact hR
  have e₁ : (CForest.cons (stackOn ps (.leaf k)) R).clean = .cons (stackOn ps (.leaf k)).clean R.clean := by
    simp only [CForest.clean, he, Bool.false_eq_true, if_false]
  have e₂ : (CForest.cons (.leaf k) R).clean = .cons (.leaf k) R.clean := by
    simp only [CForest.clean]; rfl
  rw [CTree.clean_copy, CTree.clean_copy, e₁, e₂]
  cases hRc : R.clean with
  | nil => simp only [CForest.collapse]; exact unstackAt_of_chainTo k hc
  | cons u rest =>
    rw [hRc] at hR'
    simp only [CForest.collapse, CTree.unstackAt, CForest.unstackAt, unstackAt_of_chainTo k hc]
    rw [unstackAt_of_not_mem k u (fun h => hR' (by simp [CForest.leaves, h])),
      unstackAt_of_not_mem_forest k rest (fun h => hR' (by simp [CForest.leaves, h]))]

mutual
theorem RTree.dropKey_of_not_mem (κ : ℕ) : ∀ t : RTree, κ ∉ t.keys → RTree.dropKey κ t = t
  | .equality cs, h => by
    simp only [RTree.dropKey]; rw [RForest.dropKey_of_not_mem κ cs (by simpa [RTree.keys] using h)]
  | .crossing key p inv c, h => by
    simp only [RTree.keys, List.mem_cons, not_or] at h
    simp only [RTree.dropKey, if_neg (Ne.symm h.1)]
    rw [RTree.dropKey_of_not_mem κ c h.2]
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.dropKey_of_not_mem (κ : ℕ) : ∀ cs : RForest, κ ∉ cs.keys → RForest.dropKey κ cs = cs
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.keys, List.mem_append, not_or] at h
    simp only [RForest.dropKey]
    rw [RTree.dropKey_of_not_mem κ t h.1, RForest.dropKey_of_not_mem κ rest h.2]
end

/-- **The record tree of the vertex of `φ d` with the crossing of `Q` dropped has the structure of the cleaned state
tree with the stack taken off.** -/
theorem dropKey_merged {ws : WordProgram} {nm : Naming} {κ p k : ℕ} {rest : RForest} {ps : StripStack}
    {R : CForest} (hk : k ∉ (rest.toCForest ws nm).leaves) (hκ : κ ∉ rest.keys) (hR : k ∉ R.leaves)
    (t : RTree) (ht : t = .equality (.cons (.crossing κ p false (.corner k)) rest) ∨
      (t = .crossing κ p false (.corner k) ∧ rest = .nil))
    (hold : CTree.Merged (t.toCTree ws nm) (CTree.copy (.cons (stackOn ps (.leaf k)) R)).clean) :
    CTree.Merged ((RTree.dropKey κ t).toCTree ws nm) (CTree.copy (.cons (.leaf k) R)).clean := by
  have hm := hold.unstackAt k
  rw [unstack_clean_copy k ps R hR] at hm
  convert hm using 1
  rcases ht with rfl | ⟨rfl, rfl⟩
  · simp only [RTree.dropKey, if_true, RForest.dropKey, RTree.toCTree, RForest.toCForest, CTree.unstackAt,
      CForest.unstackAt, CTree.chainTo]
    rw [RForest.dropKey_of_not_mem κ rest hκ, unstackAt_of_not_mem_forest k _ hk]
    simp
  · simp [RTree.dropKey, RTree.toCTree, CTree.unstackAt, CTree.chainTo]

end SymPlGH.Paper.Section14Record
