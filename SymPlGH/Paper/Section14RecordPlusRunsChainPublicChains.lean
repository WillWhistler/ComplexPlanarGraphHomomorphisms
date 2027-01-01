module

public import SymPlGH.Paper.Section14RecordPlusRunsChainPublicStarts

/-!
# Chains from the public starts of `D⁺` (Section 14.10, Lemmas 14.40 and 14.47; Lemma 14.23)

From a letter `x` of an auxiliary run of `D⁺`, the good joins lead to a reader, a selection or a cut start
(`Record.goodStartD_exists`), and a first one is reached by a path without repeated letters (`first_exit`). Before its
last letter the path meets no reader, selection or cut start, so each of its joins is a band or a passing letter of a
crossing (`stepAdj_of_good`): at a crossing the through current is cut, the other letters pass. Read backwards the path
is a chain from a public start to `x` (`Record.cutStart_exists`): from the target of the reader or of the selection, or
from the cut start, with the passage of the reader first when the path ends at the source of a reader or of a free
selection. A selection that is not free is a reader layer of a local tensor; at its source it is joined only to a letter
of the local tensor, and a letter of a local tensor has one join only (`occ_nbrs_le_one`), so the path ends there only
when it starts at that letter, which the hypothesis on `x` excludes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

/-! ## Paths read as chains -/

section Paths

variable {α : Type} {R R' : α → α → Prop} {Q : α → Prop}

theorem reach_of_chain (hRR : ∀ u v, R u v → Q u → R' u v) :
    ∀ (A : List α) (z : α), (A ++ [z]).IsChain R → (∀ v ∈ A, Q v) →
      Relation.ReflTransGen R' ((A ++ [z]).head (by simp)) z
  | [], z, _, _ => Relation.ReflTransGen.refl
  | a :: A, z, hch, hQ => by
      have hne : A ++ [z] ≠ [] := by simp
      have e : a :: A ++ [z] = a :: (A ++ [z]) := rfl
      rw [e, List.isChain_cons] at hch
      have ih := reach_of_chain hRR A z hch.2 (fun v hv => hQ v (List.mem_cons_of_mem _ hv))
      refine Relation.ReflTransGen.head (hRR _ _ (hch.1 _ (List.head?_eq_some_head hne)) (hQ a (by simp))) ?_
      exact ih

theorem reach_of_cons (hRR : ∀ u v, R u v → Q v → R' u v) :
    ∀ (a : α) (l : List α), (a :: l).IsChain R → (∀ v ∈ l, Q v) →
      Relation.ReflTransGen R' a ((a :: l).getLast (List.cons_ne_nil a l))
  | a, [], _, _ => Relation.ReflTransGen.refl
  | a, b :: l, hch, hQ => by
      rw [List.isChain_cons_cons] at hch
      have ih := reach_of_cons hRR b l hch.2 (fun v hv => hQ v (List.mem_cons_of_mem _ hv))
      refine Relation.ReflTransGen.head (hRR _ _ hch.1 (hQ b (by simp))) ?_
      simpa using ih

theorem reflTransGen_swap {S : α → α → Prop} (hs : ∀ a b, S a b → S b a) {a b : α}
    (h : Relation.ReflTransGen S a b) : Relation.ReflTransGen S b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hs _ _ hbc) ih

end Paths

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-! ## The joins of `D⁺` -/

section Joins

variable (htr : Cat.TransColour) (hcov : r.Covered Cat K)
include htr hcov

/-- **A join of `D⁺` joins two letters of `D⁺`.** -/
theorem runLetter_of_joinsD {a b : ℕ × ℕ} {φ : Bool}
    (h : RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 a b φ) :
    RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) a ∧ RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) b := by
  rcases runJoins_sides (Record.tws Cat K r) _ 0 h with ⟨e, he, h'⟩ | ⟨⟨e, he, h1, h2⟩, ⟨e', he', h1', h2'⟩⟩
  · obtain ⟨o, d⟩ := e
    have hfst := leaf_join_fst (Record.tws Cat K r) (leavesFrom_isLeaf _ 0 _ he) h'
    simp only at hfst h'
    cases d with
    | read _ =>
        obtain ⟨rfl, rfl, -⟩ := h'
        exact ⟨⟨_, he, rfl, Or.inr (by simp [runTgt])⟩, ⟨_, he, rfl, Or.inl (by simp [runSrc, lettersAt])⟩⟩
    | select ls =>
        obtain ⟨j, hj, rfl, rfl, -⟩ := h'
        exact ⟨⟨_, he, rfl, Or.inr (by simp [runTgt]; exact hj)⟩,
          ⟨_, he, rfl, Or.inl (by simp [runSrc, lettersAt]; exact hj)⟩⟩
    | table l s t =>
        obtain ⟨j, hj, rfl, rfl, -⟩ := h'
        obtain ⟨Y, A, B, hsY, htY, hcont, -⟩ := goodTable_cutShape (table_plusD_good htr hcov he)
        refine ⟨⟨_, he, rfl, Or.inr (by simp [runTgt]; exact hj)⟩,
          ⟨_, he, rfl, Or.inl ?_⟩⟩
        have hm : (portWordAt (Record.tws Cat K r) s).length = Y.length + 1 := by
          show (portWordAt (Cat.plusProgram r.program) s).length = Y.length + 1
          rw [hsY]; simp
        simp only [runSrc, lettersAt, List.map_map, List.mem_map, List.mem_range, Function.comp_apply, Prod.mk.injEq,
          true_and]
        refine ⟨_, ?_, rfl⟩
        have : tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j =
            (j + Y.length) % (Y.length + 1) := by
          rw [hm]; exact hcont j
        rw [this, hm]
        exact Nat.mod_lt _ (by omega)
    | comp _ _ => exact (leavesFrom_isLeaf _ 0 _ he).elim
    | tensor _ _ => exact (leavesFrom_isLeaf _ 0 _ he).elim
    | _ => simp [RunJoins] at h'
  · exact ⟨⟨e, he, h1, Or.inr h2⟩, ⟨e', he', h1', Or.inl h2'⟩⟩

/-- **A join inside a leaf of `D⁺` away from the readers, the selections and the through currents is a passing
letter of a crossing.** -/
theorem leafJoin_passes {a b w : ℕ × ℕ} {φ : Bool}
    (hnc : ¬ CutPair Cat r (leavesFrom (Record.plusD Cat K r) 0) a b) (hw : w = a ∨ w = b)
    (hn : ¬ Record.SeedPtD Cat K r w) :
    ∀ o' e, (o', e) ∈ leavesFrom (Record.plusD Cat K r) 0 → RunJoins (Record.tws Cat K r) e o' a b φ →
      ∃ l s t, e = .table l s t ∧ ∀ j < (portWordAt (Record.tws Cat K r) t).length,
        a = (o', (portWordAt (Record.tws Cat K r) s).length + j) → plusPasses (Record.tws Cat K r) l s t j := by
  intro o' e he hj
  have hfst := leaf_join_fst (Record.tws Cat K r) (leavesFrom_isLeaf _ 0 _ he) hj
  have hw1 : w.1 = o' := by rcases hw with rfl | rfl; exact hfst.1; exact hfst.2
  cases e with
  | read a' => exact absurd (Or.inl ⟨a', by rw [hw1]; exact he⟩) hn
  | select ls => exact absurd (Or.inr (Or.inl ⟨ls, by rw [hw1]; exact he⟩)) hn
  | table l s t =>
      refine ⟨l, s, t, rfl, fun j hjt ha => ?_⟩
      obtain ⟨j', hj', ha', hb', -⟩ := hj
      have hjj : j' = j := by rw [ha] at ha'; simp only [Prod.mk.injEq] at ha'; omega
      subst hjj
      obtain ⟨Y, A, B, hsY, htY, hcont, -⟩ := goodTable_cutShape (table_plusD_good htr hcov he)
      have hs2 := (table_plusD_tagged htr hcov he).2
      have hm : (portWordAt (Record.tws Cat K r) s).length = Y.length + 1 := by
        show (portWordAt (Cat.plusProgram r.program) s).length = Y.length + 1
        rw [hsY]; simp
      have ht : (portWordAt (Record.tws Cat K r) t).length = Y.length + 1 := by
        show (portWordAt (Cat.plusProgram r.program) t).length = Y.length + 1
        rw [htY]; simp
      rcases Nat.eq_zero_or_pos j' with h0 | hpos
      · subst h0
        exact absurd ⟨(o', .table l s t), he, l, s, t, rfl, hs2, by rw [ha']; rfl, hb'⟩ hnc
      · refine ⟨hpos, ?_⟩
        have hc' : tableCont (Record.tws Cat K r) s (Y.length + 1) j' = (j' + Y.length) % (Y.length + 1) := hcont j'
        rw [hm, hc']
        rw [ht] at hjt
        rw [show j' + Y.length = (j' - 1) + (Y.length + 1) by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
  | comp _ _ => exact (leavesFrom_isLeaf _ 0 _ he).elim
  | tensor _ _ => exact (leavesFrom_isLeaf _ 0 _ he).elim
  | _ => simp [RunJoins] at hj

/-- **A good join of `D⁺` away from the readers, the selections and the cut starts is a step of a chain of
letters**, in one direction or the other. -/
theorem stepAdj_of_good {u v : ℕ × ℕ} (h : Record.GoodAdjD Cat K r u v) (hu : ¬ Record.SeedPtD Cat K r u) :
    (∃ st, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) st u v) ∨
      (∃ st, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) st v u) := by
  rcases h with ⟨⟨φ, hj⟩, hnc⟩ | ⟨⟨φ, hj⟩, hnc⟩
  · exact stepJoins_of_runJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) hj
      (leafJoin_passes htr hcov hnc (Or.inl rfl) hu)
  · exact (stepJoins_of_runJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) hj
      (leafJoin_passes htr hcov hnc (Or.inr rfl) hu)).symm

/-- **A good join of `D⁺` into a letter away from the readers, the selections and the cut starts is a step of a chain
of letters**, in one direction or the other. -/
theorem stepAdj_of_good_right {u v : ℕ × ℕ} (h : Record.GoodAdjD Cat K r u v) (hv : ¬ Record.SeedPtD Cat K r v) :
    (∃ st, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) st u v) ∨
      (∃ st, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) st v u) := by
  rcases h with ⟨⟨φ, hj⟩, hnc⟩ | ⟨⟨φ, hj⟩, hnc⟩
  · exact stepJoins_of_runJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) hj
      (leafJoin_passes htr hcov hnc (Or.inr rfl) hv)
  · exact (stepJoins_of_runJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) hj
      (leafJoin_passes htr hcov hnc (Or.inl rfl) hv)).symm

end Joins

/-! ## The public start of a run -/

section Start

variable (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
  (hroot : r.rootNode < r.exprs.length)
  (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
include hinj htr hl hold hwt hcov hroot hwords

/-- **Every auxiliary run of `D⁺` reaches a reader, a selection or a cut start along good joins.** -/
theorem Record.goodStartD_exists {x : ℕ × ℕ} (hx : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) x)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a) :
    ∃ z, Record.SeedPtD Cat K r z ∧ Relation.ReflTransGen (Record.GoodAdjD Cat K r) x z := by
  obtain ⟨p, hp, hreach⟩ := Record.goodStart_exists hinj htr hl hold hwt hcov hroot hwords haux
  have h := reach_plusD htr hcov hreach
  rw [legMap_plusD_letter htr hcov hx] at h
  rcases hp with hp | hp
  · obtain ⟨e, hs⟩ := runStart_plusD hp
    rw [e] at h
    exact ⟨p, hs, h⟩
  · obtain ⟨e, hs⟩ := cutStart_plusD htr hcov hp
    rw [e] at h
    exact ⟨p, Or.inr (Or.inr hs), h⟩

/-- **A path from a first reader, selection or cut start**: from a letter `x` of `D⁺` on a run with an auxiliary end,
not at the source of a selection and not a letter of a local tensor joined to it, there is a path of good joins without repeated letters from a
reader, a selection or a cut start `z` to `x`, meeting no reader, selection or cut start after `z`; `z` is a letter
of `D⁺`, not at the source of a selection that is not free. -/
theorem Record.seedPathD_exists {x : ℕ × ℕ} (hx : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) x)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0 →
      x ≠ (o, 0) ∧ ((¬ ∃ k, (x.1, CExpr.occ k) ∈ leavesFrom (Record.plusD Cat K r) 0) ∨
        ∀ φ, ¬ RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 x (o, 0) φ)) :
    ∃ (z : ℕ × ℕ) (path : List (ℕ × ℕ)), Record.SeedPtD Cat K r z ∧ (z :: path).Nodup ∧
      (z :: path).IsChain (Record.GoodAdjD Cat K r) ∧ (∀ v ∈ path, ¬ Record.SeedPtD Cat K r v) ∧
      (z :: path).getLast (List.cons_ne_nil z path) = x ∧ RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) z ∧
      ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0 →
        (o, CExpr.select ls) ∉ freeSelects (Record.plusD Cat K r) 0 → z ≠ (o, 0) := by
  obtain ⟨z₀, hz₀, hreach⟩ := Record.goodStartD_exists hinj htr hl hold hwt hcov hroot hwords hx haux
  obtain ⟨l, hnd, hch, hlast, hpre⟩ := first_exit (Record.GoodAdjD Cat K r) (Record.SeedPtD Cat K r) hreach hz₀
  -- the path `x :: l = A ++ [z]`
  obtain ⟨A, z, hP⟩ : ∃ A z, x :: l = A ++ [z] :=
    ⟨_, _, (List.dropLast_concat_getLast (List.cons_ne_nil x l)).symm⟩
  have hz : Record.SeedPtD Cat K r z := by
    rw [hP] at hlast; simpa using hlast
  have hA : ∀ v ∈ A, ¬ Record.SeedPtD Cat K r v := by
    intro v hv; apply hpre; rw [hP]; simpa using hv
  have hch' : (A ++ [z]).IsChain (Record.GoodAdjD Cat K r) := by rw [← hP]; exact hch
  have hnd' : (A ++ [z]).Nodup := by rw [← hP]; exact hnd
  have hhead : (A ++ [z]).head (by simp) = x := by
    have : (x :: l).head (by simp) = x := rfl
    simp only [hP] at this; exact this
  -- the letter `z` is a letter of `D⁺`; its neighbour on the path, if any
  have hzL : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) z ∧
      (A = [] ∨ ∃ B u, A = B ++ [u] ∧ Record.GoodAdjD Cat K r u z) := by
    rcases List.eq_nil_or_concat A with rfl | ⟨B, u, rfl⟩
    · have : x = z := by simpa using hhead.symm
      subst this
      exact ⟨hx, Or.inl rfl⟩
    · have hc : (B ++ [u, z]).IsChain (Record.GoodAdjD Cat K r) := by simpa using hch'
      have huz : Record.GoodAdjD Cat K r u z := (List.isChain_cons_cons.mp (List.isChain_append.mp hc).2.1).1
      refine ⟨?_, Or.inr ⟨B, u, by simp, huz⟩⟩
      rcases huz with ⟨⟨φ, hj⟩, -⟩ | ⟨⟨φ, hj⟩, -⟩
      · exact (runLetter_of_joinsD htr hcov hj).2
      · exact (runLetter_of_joinsD htr hcov hj).1
  obtain ⟨hzR, hnb⟩ := hzL
  refine ⟨z, A.reverse, hz, ?_, ?_, fun v hv => hA v (List.mem_reverse.mp hv), ?_, hzR, ?_⟩
  · have : (A ++ [z]).reverse = z :: A.reverse := by simp
    rw [← this]; exact List.nodup_reverse.mpr hnd'
  · have : (A ++ [z]).reverse = z :: A.reverse := by simp
    rw [← this, List.isChain_reverse]
    exact hch'.imp (fun a b h => h.symm)
  · have e : z :: A.reverse = (A ++ [z]).reverse := by simp
    have h1 : (z :: A.reverse).getLast? = some x := by
      rw [e, List.getLast?_reverse, List.head?_eq_some_head (by simp), hhead]
    rw [List.getLast?_eq_getLast (List.cons_ne_nil _ _)] at h1
    exact Option.some.inj h1
  · intro o ls hls hfree h0
    obtain ⟨a, rfl⟩ := select_plusD htr hcov hls
    rcases hnb with rfl | ⟨B, u, rfl, huz⟩
    · have : x = z := by simpa using hhead.symm
      exact (hsel _ _ hls).1 (this.trans h0)
    · -- the neighbour of `z` is a letter of the local tensor
      have hnu : ¬ Record.SeedPtD Cat K r u := hA u (by simp)
      have hjoin : ∃ φ, RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 u z φ := by
        rcases huz with ⟨hj, -⟩ | ⟨⟨φ, hj⟩, -⟩
        · exact hj
        · rw [h0] at hj
          exact absurd hj (not_runJoins_select_src (Record.tws Cat K r) hls (j := 0) (by simp))
      obtain ⟨φ, hj⟩ := hjoin
      obtain ⟨-, hnf⟩ := runJoins_nonfree_select (Record.tws Cat K r) _ 0 hls hfree
      rcases hnf u z φ hj (by rw [h0]) with hu1 | ⟨k, hk⟩
      · exact hnu (Or.inr (Or.inl ⟨_, by rw [hu1]; exact hls⟩))
      · rcases List.eq_nil_or_concat B with rfl | ⟨B', w, rfl⟩
        · have : x = u := by simpa using hhead.symm
          subst this
          rcases (hsel _ _ hls).2 with hno | hno
          · exact hno ⟨k, hk⟩
          · exact hno φ (by rw [← h0]; exact hj)
        · have hc : (B' ++ [w, u, z]).IsChain (Record.GoodAdjD Cat K r) := by simpa using hch'
          have hwu : Record.GoodAdjD Cat K r w u := (List.isChain_cons_cons.mp (List.isChain_append.mp hc).2.1).1
          have hndw : (B' ++ [w, u, z]).Nodup := by simpa using hnd'
          have hwz : w ≠ z := by
            intro h; subst h
            simp [List.nodup_append] at hndw
          have hwu' : w ≠ u := by
            intro h; subst h
            simp [List.nodup_append] at hndw
          have hzu : z ≠ u := by
            intro h; subst h
            simp [List.nodup_append] at hndw
          have h1 : (u, z) ∈ joinsL (Record.tws Cat K r) (Record.plusD Cat K r) 0 ∨
              (z, u) ∈ joinsL (Record.tws Cat K r) (Record.plusD Cat K r) 0 :=
            Or.inl (runJoins_mem _ _ 0 hj)
          have h2 : (u, w) ∈ joinsL (Record.tws Cat K r) (Record.plusD Cat K r) 0 ∨
              (w, u) ∈ joinsL (Record.tws Cat K r) (Record.plusD Cat K r) 0 := by
            rcases hwu with ⟨⟨φ', hj'⟩, -⟩ | ⟨⟨φ', hj'⟩, -⟩
            · exact Or.inr (runJoins_mem _ _ 0 hj')
            · exact Or.inl (runJoins_mem _ _ 0 hj')
          exact hwz (occ_nbrs_le_one (Record.tws Cat K r) ⟨k, hk⟩ h2 h1 hwu' hzu)

/-- **A public start for every auxiliary run of `D⁺`**: from a letter `x` of `D⁺` on a run with an auxiliary end,
not at the source of a selection or joined to it, a chain of steps leads from a public start (a letter carrying a
variable, or a cut start) to `x`; its steps are steps of letters and passages of readers. -/
theorem Record.cutStart_exists {x : ℕ × ℕ} (hx : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) x)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0 →
      x ≠ (o, 0) ∧ ∀ φ, ¬ RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 x (o, 0) φ) :
    ∃ (x₀ : ℕ × ℕ) (steps : List StartStep), Record.StartSeedAt Cat r (Record.plusD Cat K r) x₀ ∧
      (∀ s ∈ steps, ∀ X p d, s ≠ .ribbon X p d) ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀ steps x := by
  obtain ⟨z, path, hz, -, hch, hnon, hlast, hzR, hnf⟩ :=
    Record.seedPathD_exists hinj htr hl hold hwt hcov hroot hwords hx haux fun o ls h =>
      ⟨(hsel o ls h).1, Or.inr (hsel o ls h).2⟩
  let SA : ℕ × ℕ → ℕ × ℕ → Prop := fun a b =>
    (∃ st, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) st a b) ∨
      (∃ st, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) st b a)
  have hreach : Relation.ReflTransGen SA z x := by
    have := reach_of_cons (R' := SA) (fun u v huv hv => stepAdj_of_good_right htr hcov huv hv) z path hch hnon
    rwa [hlast] at this
  obtain ⟨steps, hsteps⟩ := letterChainOK_of_reach (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) hreach
  have hchain := startChainOK_of_letterChain (Cat := Cat) (K := K) (r := r) hsteps
  have hnorib : ∀ s ∈ steps.map (fun p => StartStep.step p.1 p.2), ∀ X p d, s ≠ .ribbon X p d := by
    intro s hs X p d he
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs
    cases he
  have hnorib' : ∀ s ∈ StartStep.read z.1 :: steps.map (fun p => StartStep.step p.1 p.2), ∀ X p d,
      s ≠ .ribbon X p d := by
    intro s hs X p d' hsd
    rcases List.mem_cons.mp hs with rfl | hs
    · cases hsd
    · exact hnorib s hs X p d' hsd
  obtain ⟨e, he, he1, hzmem⟩ := hzR
  obtain ⟨o, d⟩ := e
  simp only at he1 hzmem
  rcases hz with ⟨a, ha⟩ | ⟨ls, hls⟩ | hcut
  · -- a reader
    have hd : d = .read a := by
      have := leaf_unique_of he ha he1; simp only [Prod.mk.injEq] at this; exact this.2
    subst hd
    have hz' : z = (z.1, 0) ∨ z = (z.1, 1) := by
      simp [runSrc, runTgt, lettersAt] at hzmem
      rcases hzmem with h | h <;> [left; right] <;> rw [h]
    rcases hz' with h0 | h1
    · exact ⟨(z.1, 1), _, Or.inl ⟨_, mem_varLetters_read ha⟩, hnorib', ⟨⟨a, Or.inl ha⟩, rfl, by rw [← h0]; exact hchain⟩⟩
    · exact ⟨z, _, Or.inl ⟨_, by rw [h1]; exact mem_varLetters_read ha⟩, hnorib, hchain⟩
  · -- a selection
    have hd : d = .select ls := by
      have := leaf_unique_of he hls he1; simp only [Prod.mk.injEq] at this; exact this.2
    subst hd
    obtain ⟨a, rfl⟩ := select_plusD htr hcov hls
    have hz' : z = (z.1, 0) ∨ z = (z.1, 1) := by
      simp [runSrc, runTgt, lettersAt] at hzmem
      rcases hzmem with h | h <;> [left; right] <;> rw [h]
    rcases hz' with h0 | h1
    · by_cases hfree : (z.1, CExpr.select [a]) ∈ freeSelects (Record.plusD Cat K r) 0
      · exact ⟨(z.1, 1), _, Or.inl ⟨_, by simpa using mem_varLetters_select hls (j := 0) (by simp)⟩, hnorib',
          ⟨⟨a, Or.inr hfree⟩, rfl, by rw [← h0]; exact hchain⟩⟩
      · exact absurd h0 (hnf _ _ hls hfree)
    · exact ⟨z, _, Or.inl ⟨_, by rw [h1]; simpa using mem_varLetters_select hls (j := 0) (by simp)⟩, hnorib,
        hchain⟩
  · -- a cut start
    exact ⟨z, _, Or.inr hcut, hnorib, hchain⟩

end Start

end SymPlGH.Paper.Section14Record
