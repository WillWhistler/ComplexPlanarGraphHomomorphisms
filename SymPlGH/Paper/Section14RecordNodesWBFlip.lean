module

public import SymPlGH.Paper.Section14RecordNodesClearVertex

/-!
# The crossing on the stem read by the passage writes its dual for an intermediate diagram (Lemma 14.39 (b))

The crossing on the stem of the vertex at `j`, by the inverse passage, is read by the passage on a new node for the
dual of its string (`Record.flipStem`): one operation of Table 20 (`dualize`) on the tree of the vertex, which ends at
the tree of the record after it. So the dual is written for the far side of the crossing
(`Record.flipStem_nodesConsecutive`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {W : WordProgram} {N : ℕ}

theorem rtg_legs (f : RTree → RTree) : ∀ (ts l₁ l₂ : List RTree),
    (∀ t ∈ ts, Relation.ReflTransGen (RTree.TableStep W N) t (f t)) →
    Relation.ReflTransGen (RTree.TableStep W N) (.equality (RForest.ofTrees (l₁ ++ ts ++ l₂)))
      (.equality (RForest.ofTrees (l₁ ++ ts.map f ++ l₂)))
  | [], _, _, _ => by simp only [List.append_nil, List.map_nil]; exact .refl
  | t :: ts, l₁, l₂, h => by
    have h₁ := rtg_leg (ws := W) (N := N) l₁ (ts ++ l₂) (h t List.mem_cons_self)
    have h₂ := rtg_legs f ts (l₁ ++ [f t]) l₂ fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [List.cons_append, List.map_cons, List.append_assoc, List.singleton_append] at h₁ h₂ ⊢
    exact h₁.trans h₂

theorem RForest.flipKey_trees (κ q : ℕ) : ∀ cs : RForest, (cs.flipKey κ q).trees = cs.trees.map (RTree.flipKey κ q)
  | .nil => rfl
  | .cons t rest => by simp [RForest.flipKey, RForest.trees, RForest.flipKey_trees κ q rest]

mutual
/-- **Reading the crossing `κ` by the passage on the dual `q` of its node** is a path of operations of Table 20,
when every crossing with the key `κ` is by the node `p`, against its passage. -/
theorem RTree.flipKey_path {κ p q : ℕ} (hq : WReads W N q [(p, true)]) : ∀ t : RTree,
    (∀ c ∈ t.crossT, c.1 = κ → c.2 = (p, true)) →
    Relation.ReflTransGen (RTree.TableStep W N) t (t.flipKey κ q)
  | .equality cs, h => by
    have hf := RForest.flipKey_path hq cs (fun c hc hk => h c (by simpa [RTree.crossT] using hc) hk)
    simp only [RTree.flipKey]
    rw [← RForest.ofTrees_trees' (cs.flipKey κ q), RForest.flipKey_trees]
    conv_lhs => rw [← RForest.ofTrees_trees' cs]
    simpa using rtg_legs (W := W) (N := N) (RTree.flipKey κ q) cs.trees [] [] hf
  | .crossing k p' inv c, h => by
    have hc := RTree.flipKey_path hq c fun c' hc' hk => h c' (by simp [RTree.crossT, hc']) hk
    simp only [RTree.flipKey]
    split
    · next hk =>
      have e := h (k, p', inv) (by simp [RTree.crossT]) hk
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact (rtg_under k p' true hc).tail (.dualize k p' k q _ hq)
    · exact rtg_under k p' inv hc
  | .readout _ _ _ _, _ => by simp only [RTree.flipKey]; exact .refl
  | .corner _, _ => by simp only [RTree.flipKey]; exact .refl

theorem RForest.flipKey_path {κ p q : ℕ} (hq : WReads W N q [(p, true)]) : ∀ cs : RForest,
    (∀ c ∈ cs.crossT, c.1 = κ → c.2 = (p, true)) →
    ∀ t ∈ cs.trees, Relation.ReflTransGen (RTree.TableStep W N) t (t.flipKey κ q)
  | .nil, _ => by simp [RForest.trees]
  | .cons t rest, h => by
    intro u hu
    simp only [RForest.trees, List.mem_cons] at hu
    rcases hu with e | hu
    · rw [e]; exact RTree.flipKey_path hq t fun c hc hk => h c (by simp [RForest.crossT, hc]) hk
    · exact RForest.flipKey_path hq rest (fun c hc hk => h c (by simp [RForest.crossT, hc]) hk) u hu
end

/-- **The stem crossing by the inverse passage** stands in a tree of a vertex of the record, at its top or at the top
of the first leg of its equality tensor. -/
theorem Record.stemInv_spec (r : Record) (j : ℕ) {x : ℕ × ℕ} (h : r.stemInv j = some x) :
    ∃ w ∈ r.vertexTrees, ∃ c, w.2 = .crossing x.1 x.2 true c ∨
      ∃ rest, w.2 = .equality (.cons (.crossing x.1 x.2 true c) rest) := by
  unfold Record.stemInv at h
  split at h
  · next κ p c heq =>
    simp only [Option.some.injEq] at h
    subst h
    unfold Record.stemAt Record.wbTreeAt at heq
    rcases hf : r.vertexTrees.find? (fun w => decide (w.1 = j)) with _ | w
    · simp [hf] at heq
    · have hw := List.mem_of_find?_eq_some hf
      simp only [hf, Option.map_some, Option.getD_some] at heq
      refine ⟨w, hw, c, ?_⟩
      split at heq
      · next T rest e => exact .inr ⟨rest, by rw [e, heq]⟩
      · next T _ => exact .inl heq
  · simp at h

/-- **The crossing on the stem read by the passage writes every node for consecutive items** (Lemma 14.39 (b)): its
dual, for the far side of the crossing, in the operation `dualize` on the tree of its vertex. -/
theorem Record.flipStem_nodesConsecutive {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (r : Record)
    (j : ℕ) (hk : (r.rtrees.flatMap RTree.keys).Nodup) : Record.NodesConsecutive Cat K r (r.flipStem j) := by
  unfold Record.flipStem
  split
  · next x hx =>
    obtain ⟨w, hw, c, hshape⟩ := r.stemInv_spec j hx
    set u := r.flipCrossing x.1 x.2
    have hprog : u.program = r.program ++ [.dual x.2] := rfl
    have hq : WReads u.program r.program.length r.program.length [(x.2, true)] := by
      have hg : u.program.getD r.program.length .empty = .dual x.2 := by
        rw [hprog]; simp [List.getD_eq_getElem?_getD]
      have := WReads.dual le_rfl hg (WReads.atom x.2); simpa [wlpDualPairs] using this
    have hwt : w.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw)
    have hstem : (x.1, x.2, true) ∈ w.2.crossT := by
      rcases hshape with e | ⟨rest, e⟩ <;> rw [e] <;> simp [RTree.crossT, RForest.crossT]
    have hnd : (w.2.crossT.map Prod.fst).Nodup :=
      (List.nodup_append.mp ((RTree.keys_perm_parts w.2).nodup_iff.mp ((List.nodup_flatMap.mp hk).1 _ hwt))).1
    have huniq : ∀ c' ∈ w.2.crossT, c'.1 = x.1 → c'.2 = (x.2, true) := fun c' hc' he => by
      have := List.inj_on_of_nodup_map hnd hc' hstem he
      rw [this]
    have hpath := RTree.flipKey_path hq w.2 huniq
    have hrun : InRun w.2 [(x.2, true)] := by
      refine InRun.of_contour ?_
      rcases hshape with e | ⟨rest, e⟩ <;> rw [e]
      · exact ⟨Sum.inl (x.2, false) :: c.contourPairs, [], by simp [RTree.contourPairs]⟩
      · exact ⟨Sum.inl (x.2, false) :: c.contourPairs, rest.contourPairs,
          by simp [RTree.contourPairs, RForest.contourPairs]⟩
    have hmem : w.2.flipKey x.1 r.program.length ∈ u.rtrees :=
      List.mem_append_left _ (List.mem_map.mpr ⟨(w.1, w.2.flipKey x.1 r.program.length),
        List.mem_map.mpr ⟨w, hw, rfl⟩, rfl⟩)
    refine ⟨⟨[.dual x.2], hprog.symm⟩, [], by simp, fun q hq₁ hq₂ _ => ?_⟩
    have : q = r.program.length := by rw [hprog] at hq₂; simp at hq₂; omega
    subst this
    refine .inl ⟨[(x.2, true)], .inr ⟨x.2, [(x.2, false)], by rw [hprog]; simp [List.getD_eq_getElem?_getD],
      .atom _, by simp [wlpDualPairs]⟩, .inr ⟨r, u, by simp, w.2, .tree hwt, w.2, _, .refl, hpath,
        .inl ⟨[w.2.flipKey x.1 r.program.length], by simpa using hmem, by simp⟩, hrun⟩⟩
  · exact Record.NodesConsecutive.of_program_eq rfl

end SymPlGH.Paper.Section14Record
