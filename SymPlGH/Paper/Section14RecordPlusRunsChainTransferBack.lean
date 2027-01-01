module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSeedWalk

/-!
# From `D⁺` back to the expansion with markers (Section 14.10, Lemmas 14.40 and 14.47)

A join of the second of two expressions that agree except at their legs is the image of a join of the first
(`runJoins_legMap_rev`): inside a leaf that both write for themselves it is the same join; at a reader or a selection
of one letter it is the join of the marker; at a composite it joins the images of the letters at the same place.
So two letters joined in `D⁺` lie on one run of the expansion with markers (`runLinked_of_joinD`): a letter of a leg
that is an identity in `D⁺` is joined to the letter of its marker that it stands for.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram) {R : CExpr S → CExpr S → Prop} (hS : LegShapes ws R)
include hS

/-- **A join of the second expression is the image of a join of the first.** -/
theorem runJoins_legMap_rev {Q : ℕ → Prop} : ∀ {c d : CExpr S}, LegRel R c d → ∀ o, LegsQ Q c d o →
    ∀ {x y : ℕ × ℕ} {φ : Bool}, RunJoins ws d o x y φ →
      ∃ x' y' φ', RunJoins ws c o x' y' φ' ∧ legLetterMap Q x' = x ∧ legLetterMap Q y' = y
  | _, _, .plain (c := c) hc, o, hQ, x, y, φ, h => by
      have hn : ¬ Q o := fun h' => ((hQ o c c (by
        rw [(leavesFrom_leaf (by cases c <;> simp_all [PlainLeaf, IsLeaf]) o).1]; simp)
        (by rw [(leavesFrom_leaf (by cases c <;> simp_all [PlainLeaf, IsLeaf]) o).1]; simp)).mp h').1 hc
      have hx := leaf_join_fst ws (by cases c <;> simp_all [PlainLeaf, IsLeaf]) h
      exact ⟨x, y, φ, h, legMap_of_not (by rw [hx.1]; exact hn), legMap_of_not (by rw [hx.2]; exact hn)⟩
  | _, _, .leg (c := c) (d := d) hcd, o, hQ, x, y, φ, h => by
      obtain ⟨hc, hd⟩ := legShapes_leaf ws hS hcd
      have hq := hQ o c d (by rw [(leavesFrom_leaf hc o).1]; simp) (by rw [(leavesFrom_leaf hd o).1]; simp)
      obtain ⟨⟨l, q, rfl, hqq⟩, hd'⟩ := hS _ d hcd
      have hp : (portWordAt ws (q, true)).length = 1 := by rw [length_portWordAt]; exact hqq
      have hjoin : RunJoins ws (CExpr.table (S := S) l (q, true) (q, true)) o (o, 1) (o, 0) false :=
        ⟨0, by rw [hp]; exact Nat.one_pos, by rw [hp], by simp [tableCont], rfl⟩
      rcases hd' with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨w, rfl, -⟩
      · have hn : ¬ Q o := fun h' => by obtain ⟨-, w, hw⟩ := hq.mp h'; cases hw
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨_, _, _, hjoin, legMap_of_not hn, legMap_of_not hn⟩
      · have hn : ¬ Q o := fun h' => by obtain ⟨-, w, hw⟩ := hq.mp h'; cases hw
        obtain ⟨j, hj, rfl, rfl, -⟩ := h
        simp only [List.length_singleton, Nat.lt_one_iff] at hj
        subst hj
        exact ⟨_, _, _, hjoin, legMap_of_not hn, legMap_of_not hn⟩
      · simp [RunJoins] at h
  | _, _, .comp (f := f) (g := g) (f' := f') (g' := g') hf hg, o, hQ, x, y, φ, h => by
      have hQf := LegsQ.left false hQ
      have hQg := LegsQ.right (fun _ _ h => legShapes_leaf ws hS h) false hf hQ
      have hlc := leafCount_legRel (fun _ _ h => legShapes_leaf ws hS h) hf
      rcases h with h | h | ⟨k, a, b, hx, hy, rfl⟩
      · obtain ⟨x', y', φ', h', e1, e2⟩ := runJoins_legMap_rev hf o hQf h
        exact ⟨x', y', φ', Or.inl h', e1, e2⟩
      · rw [← hlc] at h
        obtain ⟨x', y', φ', h', e1, e2⟩ := runJoins_legMap_rev hg _ hQg h
        exact ⟨x', y', φ', Or.inr (Or.inl h'), e1, e2⟩
      · rw [(sides_legMap ws hS hf o hQf).2, List.getElem?_map] at hx
        rw [← hlc, (sides_legMap ws hS hg _ hQg).1, List.getElem?_map] at hy
        obtain ⟨⟨x', a'⟩, hx', he⟩ := Option.map_eq_some_iff.mp hx
        obtain ⟨⟨y', b'⟩, hy', he'⟩ := Option.map_eq_some_iff.mp hy
        simp only [Prod.mk.injEq] at he he'
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨rfl, rfl⟩ := he'
        exact ⟨x', y', a' != b', Or.inr (Or.inr ⟨k, a', b', hx', hy', rfl⟩), rfl, rfl⟩
  | _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') hf hg, o, hQ, x, y, φ, h => by
      have hQf := LegsQ.left true hQ
      have hQg := LegsQ.right (fun _ _ h => legShapes_leaf ws hS h) true hf hQ
      have hlc := leafCount_legRel (fun _ _ h => legShapes_leaf ws hS h) hf
      rcases h with h | h
      · obtain ⟨x', y', φ', h', e1, e2⟩ := runJoins_legMap_rev hf o hQf h
        exact ⟨x', y', φ', Or.inl h', e1, e2⟩
      · rw [← hlc] at h
        obtain ⟨x', y', φ', h', e1, e2⟩ := runJoins_legMap_rev hg _ hQg h
        exact ⟨x', y', φ', Or.inr h', e1, e2⟩

end Generic

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  (htr : Cat.TransColour) (hcov : r.Covered Cat K)
include htr hcov

/-- **A letter of a join of the expansion with markers is on one run with its image in `D⁺`.** -/
theorem runLinked_legMap_self {z y : ℕ × ℕ} {φ : Bool}
    (h : RunJoins (Record.tws Cat K r) (Record.plusTagged Cat K r).2 0 z y φ ∨
      RunJoins (Record.tws Cat K r) (Record.plusTagged Cat K r).2 0 y z φ) :
    RunLinked (Record.tws Cat K r) (Record.plusTagged Cat K r).2 z (legLetterMap (Record.IdLegD Cat K r) z) := by
  by_cases hq : Record.IdLegD Cat K r z.1
  · rw [legMap_of_pos hq]
    obtain ⟨c, d, hc, hd, hnp, w, rfl⟩ := hq
    have hpair : LegPairD Cat K r c (.identity w) := by
      rcases leafPair_plusD htr hcov hc hd with ⟨-, hp⟩ | hp
      · exact absurd hp hnp
      · exact hp
    obtain ⟨⟨l, q, rfl, hqq⟩, -⟩ := legShapes_plusD c _ hpair
    have hp : (portWordAt (Record.tws Cat K r) (q, true)).length = 1 := by rw [length_portWordAt]; exact hqq
    have hjoin : RunJoins (Record.tws Cat K r) (Record.plusTagged Cat K r).2 0 (z.1, 1) (z.1, 0) false :=
      runJoins_of_mem_leaf _ _ 0 hc ⟨0, by rw [hp]; exact Nat.one_pos, by rw [hp], by simp [tableCont], rfl⟩
    -- the letter `z` is a letter of the marker
    have hz : z = (z.1, 0) ∨ z = (z.1, 1) := by
      have key : ∀ a b φ', RunJoins (Record.tws Cat K r) (Record.plusTagged Cat K r).2 0 a b φ' → (a = z ∨ b = z) →
          z = (z.1, 0) ∨ z = (z.1, 1) := by
        intro a b φ' hj hab
        rcases runJoins_sides (Record.tws Cat K r) _ 0 hj with ⟨e, he, h'⟩ | ⟨⟨e, he, h1, h2⟩, ⟨e', he', h1', h2'⟩⟩
        · have hfst := leaf_join_fst (Record.tws Cat K r) (leavesFrom_isLeaf _ 0 _ he) h'
          have hz1 : z.1 = e.1 := by rcases hab with rfl | rfl; exact hfst.1; exact hfst.2
          have hee : e = (z.1, CExpr.table l (q, true) (q, true)) := leaf_unique_of he hc hz1.symm
          subst hee
          obtain ⟨j, hj, h1, h2, -⟩ := h'
          rw [hp] at hj
          have hj0 : j = 0 := by omega
          subst hj0
          rcases hab with rfl | rfl
          · right; rw [h1]; simp [hp]
          · left; rw [h2]; simp [tableCont]
        · rcases hab with rfl | rfl
          · have hee : e = (a.1, CExpr.table l (q, true) (q, true)) := leaf_unique_of he hc h1
            subst hee
            right
            simp [runTgt, hp] at h2
            rw [h2]
          · have hee : e' = (b.1, CExpr.table l (q, true) (q, true)) := leaf_unique_of he' hc h1'
            subst hee
            left
            simp [runSrc, lettersAt, hp] at h2'
            rw [h2']
      rcases h with h | h
      · exact key z y φ h (Or.inl rfl)
      · exact key y z φ h (Or.inr rfl)
    rcases hz with h0 | h1
    · rw [← h0]; exact Relation.EqvGen.refl _
    · rw [h1]; exact Relation.EqvGen.rel _ _ ⟨false, hjoin⟩
  · rw [legMap_of_not hq]; exact Relation.EqvGen.refl _

/-- **Two letters joined in `D⁺` lie on one run of the expansion with markers.** -/
theorem runLinked_of_joinD {u v : ℕ × ℕ} {φ : Bool}
    (h : RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 u v φ) :
    RunLinked (Record.tws Cat K r) (Record.plusTagged Cat K r).2 u v := by
  obtain ⟨x', y', φ', h', rfl, rfl⟩ := runJoins_legMap_rev (Record.tws Cat K r) legShapes_plusD
    (legRel_plusD Cat K r htr hcov) 0 legsQ_plusD h
  have h1 := runLinked_legMap_self htr hcov (Or.inl h')
  have h2 := runLinked_legMap_self htr hcov (Or.inr h')
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨φ', h'⟩) h2)

/-- **Letters joined by good joins of `D⁺` lie on one run of the expansion with markers.** -/
theorem runLinked_of_goodD {u v : ℕ × ℕ} (h : Relation.ReflTransGen (Record.GoodAdjD Cat K r) u v) :
    RunLinked (Record.tws Cat K r) (Record.plusTagged Cat K r).2 u v := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hbc ih =>
      rcases hbc with ⟨⟨φ, hj⟩, -⟩ | ⟨⟨φ, hj⟩, -⟩
      · exact Relation.EqvGen.trans _ _ _ ih (runLinked_of_joinD htr hcov hj)
      · exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ (runLinked_of_joinD htr hcov hj))

end SymPlGH.Paper.Section14Record
