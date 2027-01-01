module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesDead

/-!
# Strip pairs through substitutions and cleaning (proof of Lemma 14.23)

The strip pairs of a tree with a leaf replaced by a tree are those of the two trees (`stripPairs_substAt`,
`mem_stripPairs_substAt_left`, `mem_stripPairs_substAt_right`), and cleaning a tree keeps every strip pair with a name
on a side (`mem_stripPairs_clean`, `mem_stripPairs_of_clean`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

variable {q : List ℕ × List ℕ}

mutual
theorem CTree.mem_stripPairs_substAt {k : ℕ} {S : CTree} : ∀ {A : CTree}, q ∈ (A.substAt k S).stripPairs →
    q ∈ A.stripPairs ∨ q ∈ S.stripPairs
  | .copy cs, h => CForest.mem_stripPairs_substAt (cs := cs) h
  | .strip W a b c, h => by
    simp only [CTree.substAt, CTree.stripPairs, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · rcases CTree.mem_stripPairs_substAt h with h | h
      · exact .inl (.inr h)
      · exact .inr h
  | .decoder _ _, h => by simp [CTree.substAt, CTree.stripPairs] at h
  | .leaf j, h => by
    simp only [CTree.substAt] at h
    split at h
    · exact .inr h
    · simp [CTree.stripPairs] at h

theorem CForest.mem_stripPairs_substAt {k : ℕ} {S : CTree} : ∀ {cs : CForest}, q ∈ (cs.substAt k S).stripPairs →
    q ∈ cs.stripPairs ∨ q ∈ S.stripPairs
  | .nil, h => by simp [CForest.substAt, CForest.stripPairs] at h
  | .cons t rest, h => by
    simp only [CForest.substAt, CForest.stripPairs, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases CTree.mem_stripPairs_substAt h with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases CForest.mem_stripPairs_substAt h with h | h
      · exact .inl (.inr h)
      · exact .inr h
end

mutual
theorem CTree.mem_stripPairs_substAt_left {k : ℕ} {S : CTree} : ∀ {A : CTree}, q ∈ A.stripPairs →
    q ∈ (A.substAt k S).stripPairs
  | .copy cs, h => CForest.mem_stripPairs_substAt_left (cs := cs) h
  | .strip W a b c, h => by
    simp only [CTree.substAt, CTree.stripPairs, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl h
    · exact .inr (CTree.mem_stripPairs_substAt_left h)
  | .decoder _ _, h => by simp [CTree.stripPairs] at h
  | .leaf _, h => by simp [CTree.stripPairs] at h

theorem CForest.mem_stripPairs_substAt_left {k : ℕ} {S : CTree} : ∀ {cs : CForest}, q ∈ cs.stripPairs →
    q ∈ (cs.substAt k S).stripPairs
  | .nil, h => by simp [CForest.stripPairs] at h
  | .cons t rest, h => by
    simp only [CForest.substAt, CForest.stripPairs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl (CTree.mem_stripPairs_substAt_left h)
    · exact .inr (CForest.mem_stripPairs_substAt_left h)
end

mutual
theorem CTree.mem_stripPairs_substAt_right {k : ℕ} {S : CTree} (hq : q ∈ S.stripPairs) : ∀ {A : CTree},
    k ∈ A.leaves → q ∈ (A.substAt k S).stripPairs
  | .copy cs, h => CForest.mem_stripPairs_substAt_right hq (cs := cs) h
  | .strip W a b c, h => by
    simp only [CTree.substAt, CTree.stripPairs, List.mem_cons, CTree.leaves] at h ⊢
    exact .inr (CTree.mem_stripPairs_substAt_right hq h)
  | .decoder _ _, h => by simp [CTree.leaves] at h
  | .leaf j, h => by
    simp only [CTree.leaves, List.mem_singleton] at h
    subst h
    simpa [CTree.substAt] using hq

theorem CForest.mem_stripPairs_substAt_right {k : ℕ} {S : CTree} (hq : q ∈ S.stripPairs) : ∀ {cs : CForest},
    k ∈ cs.leaves → q ∈ (cs.substAt k S).stripPairs
  | .nil, h => by simp [CForest.leaves] at h
  | .cons t rest, h => by
    simp only [CForest.substAt, CForest.stripPairs, List.mem_append, CForest.leaves] at h ⊢
    rcases h with h | h
    · exact .inl (CTree.mem_stripPairs_substAt_right hq h)
    · exact .inr (CForest.mem_stripPairs_substAt_right hq h)
end

theorem stripPairs_collapse (cs : CForest) : cs.collapse.stripPairs = cs.stripPairs := by
  match cs with
  | .cons t .nil => simp [CForest.collapse, CForest.stripPairs]
  | .nil => rfl
  | .cons _ (.cons _ _) => rfl

mutual
theorem CTree.mem_stripPairs_of_clean : ∀ {T : CTree}, q ∈ T.clean.stripPairs → q ∈ T.stripPairs
  | .copy cs, h => by
    rw [CTree.clean, stripPairs_collapse] at h
    exact CForest.mem_stripPairs_of_clean (cs := cs) h
  | .strip W a b c, h => by
    simp only [CTree.clean] at h
    split at h
    · exact List.mem_cons_of_mem _ (CTree.mem_stripPairs_of_clean h)
    · simp only [CTree.stripPairs, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact .inl h
      · exact .inr (CTree.mem_stripPairs_of_clean h)
  | .decoder _ _, h => by simp [CTree.clean, CTree.stripPairs] at h
  | .leaf _, h => by simp [CTree.clean, CTree.stripPairs] at h

theorem CForest.mem_stripPairs_of_clean : ∀ {cs : CForest}, q ∈ cs.clean.stripPairs → q ∈ cs.stripPairs
  | .nil, h => by simp [CForest.clean, CForest.stripPairs] at h
  | .cons t rest, h => by
    simp only [CForest.clean] at h
    simp only [CForest.stripPairs, List.mem_append]
    split at h
    · exact .inr (CForest.mem_stripPairs_of_clean h)
    · simp only [CForest.stripPairs, List.mem_append] at h
      rcases h with h | h
      · exact .inl (CTree.mem_stripPairs_of_clean h)
      · exact .inr (CForest.mem_stripPairs_of_clean h)
end

mutual
theorem CTree.mem_stripPairs_clean (hq : pairNe q = true) : ∀ {T : CTree}, q ∈ T.stripPairs →
    q ∈ T.clean.stripPairs
  | .copy cs, h => by
    rw [CTree.clean, stripPairs_collapse]
    exact CForest.mem_stripPairs_clean hq (cs := cs) h
  | .strip W a b c, h => by
    simp only [CTree.stripPairs, List.mem_cons] at h
    simp only [CTree.clean]
    split
    · next he =>
      rcases h with rfl | h
      · simp [pairNe, he.2.1, he.2.2] at hq
      · exact CTree.mem_stripPairs_clean hq h
    · simp only [CTree.stripPairs, List.mem_cons]
      rcases h with h | h
      · exact .inl h
      · exact .inr (CTree.mem_stripPairs_clean hq h)
  | .decoder _ _, h => by simp [CTree.stripPairs] at h
  | .leaf _, h => by simp [CTree.stripPairs] at h

theorem CForest.mem_stripPairs_clean (hq : pairNe q = true) : ∀ {cs : CForest}, q ∈ cs.stripPairs →
    q ∈ cs.clean.stripPairs
  | .nil, h => by simp [CForest.stripPairs] at h
  | .cons t rest, h => by
    simp only [CForest.stripPairs, List.mem_append] at h
    simp only [CForest.clean]
    split
    · next he =>
      rcases h with h | h
      · have h' := CTree.mem_stripPairs_clean hq h
        rw [CTree.eq_of_isEmptyCopy he] at h'
        simp [CTree.stripPairs, CForest.stripPairs] at h'
      · exact CForest.mem_stripPairs_clean hq h
    · simp only [CForest.stripPairs, List.mem_append]
      rcases h with h | h
      · exact .inl (CTree.mem_stripPairs_clean hq h)
      · exact .inr (CForest.mem_stripPairs_clean hq h)
end

theorem mem_stripPairs_stripMarks {T : CTree} : q ∈ T.stripMarks.stripPairs ↔ q ∈ T.stripPairs := by
  unfold CTree.stripMarks
  constructor
  · intro h
    rcases CTree.mem_stripPairs_substAt h with h | h
    · rcases CTree.mem_stripPairs_substAt h with h | h
      · exact h
      · simp [CTree.stripPairs, CForest.stripPairs] at h
    · simp [CTree.stripPairs, CForest.stripPairs] at h
  · intro h
    exact CTree.mem_stripPairs_substAt_left (CTree.mem_stripPairs_substAt_left h)

/-- **A transplanted graft keeps its strip pairs**: the strip pairs with a name on a side of a tree `A` cleaned like a
stripped tree `T`, with the leaf `c` replaced by a tree `S` cleaned like `S'`, are strip pairs of `T` with the leaf `c`
replaced by `S'`, stripped. -/
theorem mem_stripPairs_graft {A S T S' : CTree} {c : ℕ} (hA : T.stripMarks.clean = A.clean)
    (hS : S.clean = S'.clean) (hc : c ∈ T.leaves) (hq : pairNe q = true) (h : q ∈ (A.substAt c S).stripPairs) :
    q ∈ ((T.substAt c S').stripMarks).stripPairs := by
  rw [mem_stripPairs_stripMarks]
  rcases CTree.mem_stripPairs_substAt h with h | h
  · have h₁ := CTree.mem_stripPairs_clean hq h
    rw [← hA] at h₁
    exact CTree.mem_stripPairs_substAt_left
      (mem_stripPairs_stripMarks.mp (CTree.mem_stripPairs_of_clean h₁))
  · have h₁ := CTree.mem_stripPairs_clean hq h
    rw [hS] at h₁
    exact CTree.mem_stripPairs_substAt_right (CTree.mem_stripPairs_of_clean h₁) hc

/-! ## The strip pairs of a state -/

mutual
theorem CTree.pairSides_subperm : ∀ T : CTree, (pairSides T.stripPairs).Subperm T.legs
  | .copy cs => CForest.pairSides_subperm cs
  | .strip W a b c => by
    have ih := CTree.pairSides_subperm c
    have e : pairSides (CTree.strip W a b c).stripPairs = a ++ (b ++ pairSides c.stripPairs) := by
      simp [CTree.stripPairs, pairSides]
    rw [e, CTree.legs]
    exact (List.Subperm.refl a).append (List.perm_append_comm.subperm.trans (ih.append (List.Subperm.refl b)))
  | .decoder _ _ => by simp [CTree.stripPairs, pairSides]
  | .leaf _ => by simp [CTree.stripPairs, pairSides]

theorem CForest.pairSides_subperm : ∀ cs : CForest, (pairSides cs.stripPairs).Subperm cs.legs
  | .nil => by simp [CForest.stripPairs, pairSides]
  | .cons t rest => by
    rw [CForest.stripPairs, pairSides_append, CForest.legs]
    exact (CTree.pairSides_subperm t).append (CForest.pairSides_subperm rest)
end

theorem pairSides_flatMap {α : Type} (f : α → List (List ℕ × List ℕ)) :
    ∀ l : List α, pairSides (l.flatMap f) = l.flatMap fun x => pairSides (f x)
  | [] => rfl
  | x :: l => by simp only [List.flatMap_cons, pairSides_append, pairSides_flatMap f l]

theorem subperm_flatMap {α : Type} {f g : α → List ℕ} (h : ∀ x, (f x).Subperm (g x)) :
    ∀ l : List α, (l.flatMap f).Subperm (l.flatMap g)
  | [] => List.Subperm.refl _
  | x :: l => by simpa only [List.flatMap_cons] using (h x).append (subperm_flatMap h l)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The strip pairs of a state**: of its vertex trees, then of the fringe trees along its black faces. -/
def stripFamily (st : OState D) : List (List ℕ × List ℕ) :=
  st.verts.flatMap (fun v => v.tree.stripPairs) ++ st.blacks.flatten.flatMap fun e => (st.fringes e).flatMap fun f => f.2.stripPairs

theorem OState.mem_stripFamily {st : OState D} {p : List ℕ × List ℕ} (h : st.HasStrip p) : p ∈ stripFamily st := by
  unfold stripFamily
  rcases h with ⟨v, hv, hp⟩ | ⟨e, he, f, hf, hp⟩
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hp⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, List.mem_flatMap.mpr ⟨f, hf, hp⟩⟩)

/-- **The strip pairs of a state have distinct names on their sides.** -/
theorem OState.stripFamily_nodup {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {st : OState D}
    (hu : SymPlGH.Paper.Section14OpenUnmarked.UInv Kt letters decs PM st) : (pairSides (stripFamily st)).Nodup := by
  have hobj : st.objLegs.Nodup := hu.legs_obj.nodup_iff.mpr hu.legs_nodup
  have hsub : (pairSides (stripFamily st)).Subperm (st.verts.flatMap (fun v => v.tree.legs) ++
      st.blacks.flatten.flatMap fun e => st.deco.fringeLegs e) := by
    unfold stripFamily
    rw [pairSides_append, pairSides_flatMap, pairSides_flatMap]
    refine (subperm_flatMap (fun (v : VRec D) => CTree.pairSides_subperm v.tree) _).append
      (subperm_flatMap (fun e => ?_) _)
    rw [pairSides_flatMap]
    exact subperm_flatMap (fun (f : Bool × CTree) => CTree.pairSides_subperm f.2) _
  have hX : (st.verts.flatMap (fun v => v.tree.legs) ++
      st.blacks.flatten.flatMap fun e => st.deco.fringeLegs e).Nodup := by
    unfold OState.objLegs at hobj
    exact hobj.sublist (List.sublist_append_left _ _)
  obtain ⟨l, hp, hs⟩ := hsub
  exact hp.nodup_iff.mp (hs.nodup hX)


end SymPlGH.Paper.Section14Record