module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitTrees
public import SymPlGH.Paper.Section14OpenUnmarkedCleanTrees

/-!
# The unshaded bigon on records: trees in place of several leaves at once (Theorem 14.10, `The diagram`)

The visit puts a strip on the leg of every visited corner leaf. On the trees this is a tree in place of each of
several leaves at once (`CTree.substFn`): the state does it leaf after leaf (`CTree.substMany`,
`CTree.substMany_eq_substFn`), the record by one pass over its corner leaves (`RTree.toCTree_visitLeaves`). The
substitution commutes with everything the cleaning does to the trees: the marks made trivial (`CTree.stripMarks`),
the ghosts removed (`CTree.gclean`) and the empty tensors dropped (`CTree.clean`); and the structure of a cleaned state
tree survives it (`CTree.Merged.substFn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Several leaves at once -/

mutual
/-- **Trees in place of several leaves at once**: the leaf `c` replaced by `F c` when it is given. -/
def CTree.substFn (F : ℕ → Option CTree) : CTree → CTree
  | .copy cs => .copy (CForest.substFn F cs)
  | .strip W a b c => .strip W a b (CTree.substFn F c)
  | .decoder d a => .decoder d a
  | .leaf j => (F j).getD (.leaf j)

/-- Trees in place of several leaves of a forest at once. -/
def CForest.substFn (F : ℕ → Option CTree) : CForest → CForest
  | .nil => .nil
  | .cons t rest => .cons (CTree.substFn F t) (CForest.substFn F rest)
end

mutual
/-- No leaf given: nothing changes. -/
theorem CTree.substFn_of_none (F : ℕ → Option CTree) : ∀ t : CTree, (∀ j ∈ t.leaves, F j = none) →
    CTree.substFn F t = t
  | .copy cs, h => by
    simp only [CTree.substFn]; rw [CForest.substFn_of_none F cs (by simpa [CTree.leaves] using h)]
  | .strip W a b c, h => by
    simp only [CTree.substFn]; rw [CTree.substFn_of_none F c (by simpa [CTree.leaves] using h)]
  | .decoder d a, _ => rfl
  | .leaf j, h => by simp [CTree.substFn, h j (by simp [CTree.leaves])]

theorem CForest.substFn_of_none (F : ℕ → Option CTree) : ∀ cs : CForest, (∀ j ∈ cs.leaves, F j = none) →
    CForest.substFn F cs = cs
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.substFn]
    rw [CTree.substFn_of_none F t (fun j hj => h j (by simp [CForest.leaves, hj])),
      CForest.substFn_of_none F rest (fun j hj => h j (by simp [CForest.leaves, hj]))]
end

/-- The substitution of one more leaf. -/
def updFn (F : ℕ → Option CTree) (k : ℕ) (S : CTree) : ℕ → Option CTree := fun j => if j = k then some S else F j

mutual
/-- **One leaf after the others**: substituting `k` after the leaves of `F`, when the trees of `F` and `F` itself
avoid `k`. -/
theorem CTree.substAt_substFn (F : ℕ → Option CTree) (k : ℕ) (S : CTree) (hk : F k = none)
    (hF : ∀ j T, F j = some T → k ∉ T.leaves) :
    ∀ t : CTree, (CTree.substFn F t).substAt k S = CTree.substFn (updFn F k S) t
  | .copy cs => by
    simp only [CTree.substFn, CTree.substAt]; rw [CForest.substAt_substFn F k S hk hF cs]
  | .strip W a b c => by
    simp only [CTree.substFn, CTree.substAt]; rw [CTree.substAt_substFn F k S hk hF c]
  | .decoder d a => rfl
  | .leaf j => by
    simp only [CTree.substFn, updFn]
    by_cases hj : j = k
    · subst hj; simp [hk, CTree.substAt]
    · rw [if_neg hj]
      cases hF' : F j with
      | none => simp [CTree.substAt, hj]
      | some T => exact CTree.substAt_of_not_mem k S T (hF j T hF')

theorem CForest.substAt_substFn (F : ℕ → Option CTree) (k : ℕ) (S : CTree) (hk : F k = none)
    (hF : ∀ j T, F j = some T → k ∉ T.leaves) :
    ∀ cs : CForest, (CForest.substFn F cs).substAt k S = CForest.substFn (updFn F k S) cs
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.substFn, CForest.substAt]
    rw [CTree.substAt_substFn F k S hk hF t, CForest.substAt_substFn F k S hk hF rest]
end

/-- The substitution of a list of leaves, the first entry for each leaf. -/
def lookupFn (σ : List (ℕ × CTree)) : ℕ → Option CTree := fun j => σ.lookup j

/-- **Leaf after leaf is all at once**: for distinct leaves, each replaced by a tree whose only leaf is itself. -/
theorem CTree.substMany_eq_substFn : ∀ (σ : List (ℕ × CTree)) (F : ℕ → Option CTree) (t : CTree),
    (σ.map Prod.fst).Nodup → (∀ p ∈ σ, p.2.leaves = [p.1]) → (∀ p ∈ σ, F p.1 = none) →
    (∀ j T, F j = some T → ∀ p ∈ σ, p.1 ∉ T.leaves) →
    (CTree.substFn F t).substMany σ = CTree.substFn (fun j => (F j).or (σ.lookup j)) t
  | [], F, t, _, _, _, _ => by
    simp only [CTree.substMany]
    congr 1; funext j; simp
  | p :: σ, F, t, hnd, hl, hF, hT => by
    simp only [CTree.substMany]
    rw [CTree.substAt_substFn F p.1 p.2 (hF p List.mem_cons_self) (fun j T h => hT j T h p List.mem_cons_self)]
    have hnd' : (σ.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hp : p.1 ∉ σ.map Prod.fst := (List.nodup_cons.mp hnd).1
    rw [CTree.substMany_eq_substFn σ (updFn F p.1 p.2) t hnd' (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (fun q hq => by
        simp only [updFn]
        rw [if_neg (by intro e; apply hp; rw [← e]; exact List.mem_map_of_mem hq)]
        exact hF q (List.mem_cons_of_mem _ hq))
      (fun j T h q hq => by
        simp only [updFn] at h
        split at h
        · cases h
          rw [hl p List.mem_cons_self, List.mem_singleton]
          intro e; apply hp; rw [← e]; exact List.mem_map_of_mem hq
        · exact hT j T h q (List.mem_cons_of_mem _ hq))]
    congr 1; funext j
    simp only [updFn]
    by_cases hj : j = p.1
    · subst hj
      rw [hF p List.mem_cons_self]
      simp [List.lookup]
    · have : (j == p.1) = false := by simpa using hj
      simp [hj, List.lookup, this]

/-! ## The substitution and the cleaning -/

theorem CTree.isEmptyCopy_substFn (F : ℕ → Option CTree) (hF : ∀ j T, F j = some T → T.isEmptyCopy = false) :
    ∀ u : CTree, (CTree.substFn F u).isEmptyCopy = u.isEmptyCopy
  | .copy .nil => rfl
  | .copy (.cons _ _) => rfl
  | .strip _ _ _ _ => rfl
  | .decoder _ _ => rfl
  | .leaf j => by
    simp only [CTree.substFn]
    cases h : F j with
    | none => rfl
    | some T => exact hF j T h

theorem CForest.collapse_substFn (F : ℕ → Option CTree) (cs : CForest) :
    CTree.substFn F cs.collapse = (CForest.substFn F cs).collapse := by
  match cs with
  | .nil => rfl
  | .cons t .nil => rfl
  | .cons t (.cons u rest) => rfl

mutual
/-- **Cleaning commutes with trees in place of leaves**, when each tree put in is its own cleaning and is not an
empty equality tensor. -/
theorem CTree.clean_substFn (F : ℕ → Option CTree)
    (hF : ∀ j T, F j = some T → T.clean = T ∧ T.isEmptyCopy = false) :
    ∀ t : CTree, (CTree.substFn F t).clean = CTree.substFn F t.clean
  | .copy cs => by
    simp only [CTree.substFn, CTree.clean_copy]
    rw [CForest.clean_substFn F hF cs, CForest.collapse_substFn]
  | .strip W a b c => by
    simp only [CTree.substFn]
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [CTree.clean_strip_nil, CTree.clean_strip_nil, CTree.clean_substFn F hF c]
    · rw [CTree.clean_strip _ h, CTree.clean_strip _ h, CTree.clean_substFn F hF c]
      rfl
  | .decoder d a => rfl
  | .leaf j => by
    simp only [CTree.substFn, CTree.clean]
    cases h : F j with
    | none => rfl
    | some T => exact (hF j T h).1

theorem CForest.clean_substFn (F : ℕ → Option CTree)
    (hF : ∀ j T, F j = some T → T.clean = T ∧ T.isEmptyCopy = false) :
    ∀ cs : CForest, (CForest.substFn F cs).clean = CForest.substFn F cs.clean
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.substFn, CForest.clean]
    rw [CTree.clean_substFn F hF t, CTree.isEmptyCopy_substFn F (fun j T h => (hF j T h).2),
      CForest.clean_substFn F hF rest]
    split <;> rfl
end

theorem stackOn_substFn (F : ℕ → Option CTree) : ∀ (ps : StripStack) (C : CTree),
    CTree.substFn F (stackOn ps C) = stackOn ps (CTree.substFn F C)
  | [], _ => rfl
  | (W, a, b) :: ps, C => by
    simp only [stackOn, CTree.substFn]
    rw [stackOn_substFn F ps C]

theorem forestApp_substFn (F : ℕ → Option CTree) : ∀ (xs ys : CForest),
    CForest.substFn F (forestApp xs ys) = forestApp (CForest.substFn F xs) (CForest.substFn F ys)
  | .nil, _ => rfl
  | .cons t rest, ys => by
    simp only [forestApp, CForest.substFn]
    rw [forestApp_substFn F rest ys]

theorem CForest.substFn_ne_nil (F : ℕ → Option CTree) : ∀ {cs : CForest}, cs ≠ .nil → CForest.substFn F cs ≠ .nil
  | .nil, h => absurd rfl h
  | .cons _ _, _ => by simp [CForest.substFn]

mutual
/-- **The structure of a cleaned state tree survives trees in place of leaves** on both sides, when the trees put in
have the structure of each other. -/
theorem CTree.Merged.substFn (F G : ℕ → Option CTree)
    (hFG : ∀ j, (F j = none ↔ G j = none)) (hm : ∀ j T T', F j = some T → G j = some T' → CTree.Merged T T') :
    ∀ {t T : CTree}, CTree.Merged t T → CTree.Merged (CTree.substFn F t) (CTree.substFn G T)
  | _, _, .leaf j => by
    simp only [CTree.substFn]
    cases hf : F j with
    | none => rw [(hFG j).mp hf]; exact .leaf j
    | some T =>
      cases hg : G j with
      | none => exact absurd ((hFG j).mpr hg) (by rw [hf]; simp)
      | some T' => exact hm j T T' hf hg
  | _, _, .decoder d a => .decoder d a
  | _, _, .strip ps c C hne hok h => by
    simp only [CTree.substFn]
    rw [stackOn_substFn]
    exact .strip ps _ _ hne hok (CTree.Merged.substFn F G hFG hm h)
  | _, _, .copy cs CS h => by
    simp only [CTree.substFn]
    exact .copy _ _ (CForest.MergedF.substFn F G hFG hm h)

theorem CForest.MergedF.substFn (F G : ℕ → Option CTree)
    (hFG : ∀ j, (F j = none ↔ G j = none)) (hm : ∀ j T T', F j = some T → G j = some T' → CTree.Merged T T') :
    ∀ {cs CS : CForest}, CForest.MergedF cs CS → CForest.MergedF (CForest.substFn F cs) (CForest.substFn G CS)
  | _, _, .nil => .nil
  | _, _, .cons t T ts TS h hr =>
    .cons _ _ _ _ (CTree.Merged.substFn F G hFG hm h) (CForest.MergedF.substFn F G hFG hm hr)
  | _, _, .splice cs inner rest hne h => by
    simp only [CForest.substFn, CTree.substFn]
    refine .splice _ _ _ (CForest.substFn_ne_nil G hne) ?_
    rw [← forestApp_substFn]
    exact CForest.MergedF.substFn F G hFG hm h
end

/-! ## The substitution and the marks and ghosts -/

theorem CTree.isGhost_substFn (F : ℕ → Option CTree) (hF : ∀ j T, F j = some T → T.isGhost = false) :
    ∀ u : CTree, (CTree.substFn F u).isGhost = u.isGhost
  | .copy .nil => rfl
  | .copy (.cons _ _) => rfl
  | .strip _ _ _ c => by simp only [CTree.substFn, CTree.isGhost]; exact CTree.isGhost_substFn F hF c
  | .decoder _ _ => rfl
  | .leaf j => by
    simp only [CTree.substFn]
    cases h : F j with
    | none => rfl
    | some T => exact hF j T h

mutual
/-- **Removing the ghosts commutes with trees in place of leaves** that are no ghosts and have none. -/
theorem CTree.gclean_substFn (F : ℕ → Option CTree)
    (hF : ∀ j T, F j = some T → T.gclean = T ∧ T.isGhost = false) :
    ∀ t : CTree, (CTree.substFn F t).gclean = CTree.substFn F t.gclean
  | .copy cs => by simp only [CTree.substFn, CTree.gclean]; rw [CForest.gclean_substFn F hF cs]
  | .strip W a b c => by simp only [CTree.substFn, CTree.gclean]; rw [CTree.gclean_substFn F hF c]
  | .decoder d a => rfl
  | .leaf j => by
    simp only [CTree.substFn, CTree.gclean]
    cases h : F j with
    | none => rfl
    | some T => exact (hF j T h).1

theorem CForest.gclean_substFn (F : ℕ → Option CTree)
    (hF : ∀ j T, F j = some T → T.gclean = T ∧ T.isGhost = false) :
    ∀ cs : CForest, (CForest.substFn F cs).gclean = CForest.substFn F cs.gclean
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.substFn, CForest.gclean]
    rw [CTree.gclean_substFn F hF t, CTree.isGhost_substFn F (fun j T h => (hF j T h).2),
      CForest.gclean_substFn F hF rest]
    split <;> rfl
end

mutual
/-- **A tree in place of a leaf `m` that none of the given trees reads commutes with them.** -/
theorem CTree.substAt_substFn_comm (F : ℕ → Option CTree) (m : ℕ) (X : CTree) (hm : F m = none)
    (hT : ∀ j T, F j = some T → m ∉ T.leaves) (hX : ∀ j ∈ X.leaves, F j = none) :
    ∀ t : CTree, (CTree.substFn F t).substAt m X = CTree.substFn F (t.substAt m X)
  | .copy cs => by
    simp only [CTree.substFn, CTree.substAt]; rw [CForest.substAt_substFn_comm F m X hm hT hX cs]
  | .strip W a b c => by
    simp only [CTree.substFn, CTree.substAt]; rw [CTree.substAt_substFn_comm F m X hm hT hX c]
  | .decoder d a => rfl
  | .leaf j => by
    by_cases hj : j = m
    · subst hj
      simp only [CTree.substFn, hm, Option.getD_none, CTree.substAt, if_true]
      exact (CTree.substFn_of_none F X hX).symm
    · simp only [CTree.substFn, CTree.substAt, hj, if_false]
      cases h : F j with
      | none => simp [CTree.substAt, hj]
      | some T => exact CTree.substAt_of_not_mem m X T (hT j T h)

theorem CForest.substAt_substFn_comm (F : ℕ → Option CTree) (m : ℕ) (X : CTree) (hm : F m = none)
    (hT : ∀ j T, F j = some T → m ∉ T.leaves) (hX : ∀ j ∈ X.leaves, F j = none) :
    ∀ cs : CForest, (CForest.substFn F cs).substAt m X = CForest.substFn F (cs.substAt m X)
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.substFn, CForest.substAt]
    rw [CTree.substAt_substFn_comm F m X hm hT hX t, CForest.substAt_substFn_comm F m X hm hT hX rest]
end

/-- **The marks made trivial commute with trees in place of other leaves** that read no mark. -/
theorem CTree.stripMarks_substFn (F : ℕ → Option CTree) (h₁ : F markOne = none) (h₂ : F markTwo = none)
    (hT : ∀ j T, F j = some T → markOne ∉ T.leaves ∧ markTwo ∉ T.leaves) (t : CTree) :
    CTree.stripMarks (CTree.substFn F t) = CTree.substFn F (CTree.stripMarks t) := by
  unfold CTree.stripMarks
  have e : ∀ j ∈ (CTree.copy .nil).leaves, F j = none := by simp [CTree.leaves, CForest.leaves]
  rw [CTree.substAt_substFn_comm F markOne _ h₁ (fun j T h => (hT j T h).1) e,
    CTree.substAt_substFn_comm F markTwo _ h₂ (fun j T h => (hT j T h).2) e]

/-! ## The record side -/

mutual
/-- **The crossings on the legs of the visited corners are strips on their leaves**, in the tree of the diagram. -/
theorem RTree.toCTree_visitLeaves (ws : WordProgram) (nm : Naming) (g : ℕ → Option ℕ) (P : ℕ) :
    ∀ t : RTree, (RTree.visitLeaves g P t).toCTree ws nm =
      CTree.substFn (fun c => (g c).map fun κ => (RTree.crossing κ P true (.corner c)).toCTree ws nm) (t.toCTree ws nm)
  | .equality cs => by
    simp only [RTree.visitLeaves, RTree.toCTree, CTree.substFn]
    rw [RForest.toCForest_visitLeaves ws nm g P cs]
    try rfl
  | .crossing key p inv c => by
    simp only [RTree.visitLeaves, RTree.toCTree, CTree.substFn]
    rw [RTree.toCTree_visitLeaves ws nm g P c]
    try rfl
  | .readout key k p dd => by
    simp only [RTree.visitLeaves]
    refine (CTree.substFn_of_none _ _ fun j hj => ?_).symm
    rw [RTree.leaves_toCTree] at hj
    simp [RTree.cornerNames] at hj
  | .corner c => by
    simp only [RTree.visitLeaves, RTree.toCTree, CTree.substFn]
    cases g c <;> rfl

theorem RForest.toCForest_visitLeaves (ws : WordProgram) (nm : Naming) (g : ℕ → Option ℕ) (P : ℕ) :
    ∀ cs : RForest, (RForest.visitLeaves g P cs).toCForest ws nm =
      CForest.substFn (fun c => (g c).map fun κ => (RTree.crossing κ P true (.corner c)).toCTree ws nm)
        (cs.toCForest ws nm)
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.visitLeaves, RForest.toCForest, CForest.substFn]
    rw [RTree.toCTree_visitLeaves ws nm g P t, RForest.toCForest_visitLeaves ws nm g P rest]
end

end SymPlGH.Paper.Section14Record
