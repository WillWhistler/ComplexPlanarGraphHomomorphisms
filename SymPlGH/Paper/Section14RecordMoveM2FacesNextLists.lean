module

public import SymPlGH.Paper.Section14RecordMoveM2FacesNextDart

/-!
# The lists of the faces after the contraction (Lemma 14.8)

A white face of the state after the contraction is listed by its surviving darts in the order of the old list, from
some dart: the normal form lists a face of `z` from `rc`, M2 drops `rc` and `z`, and the darts that survive are those
the record keeps, renumbered by rank (`M2Run.pullList_dartsOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **Keeping some entries of a rotated list** keeps them from some place of the list. -/
theorem filterMap_rotate_exists {α β : Type} (g : α → Option β) (l : List α) (k : ℕ) :
    ∃ k', (l.rotate k).filterMap g = (l.filterMap g).rotate k' := by
  rw [List.rotate_eq_drop_append_take_mod]
  refine ⟨((l.take (k % l.length)).filterMap g).length, ?_⟩
  have e : l.filterMap g = (l.take (k % l.length)).filterMap g ++ (l.drop (k % l.length)).filterMap g := by
    rw [← List.filterMap_append, List.take_append_drop]
  rw [List.filterMap_append, e, List.rotate_append_length_eq]

theorem pullList_rotate {E D : Type} (f : E ↪ D) (l : List D) (k : ℕ) :
    ∃ k', pullList f (l.rotate k) = (pullList f l).rotate k' := filterMap_rotate_exists _ l k

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r' : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The surviving darts of a list of the record, renumbered**, are the darts of the state after the contraction
that the old darts become. -/
theorem M2Run.pullList_dartsOf (R : M2Run Kt K letters decs PM r nm d st) {m : ℕ}
    (e' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he' : ∀ y, (e' y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) :
    ∀ l : List ℕ, (∀ i ∈ l, i < r.graph.count) →
      pullList (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag (dartsOf R.e l) =
        dartsOf e' ((l.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))
  | [], _ => rfl
  | i :: l, h => by
    have hi : i < r.graph.count := h i List.mem_cons_self
    have ih := M2Run.pullList_dartsOf R e' he' l fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hflag := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
    rw [dartsOf_cons_lt R.e hi]
    unfold pullList at ih ⊢
    rw [List.filterMap_cons, ih]
    have hx : (R.e (R.e.symm ⟨i, hi⟩)).val = i := by simp
    by_cases hk : r.graph.m2Keep (r.m2z d) i = true
    · obtain ⟨y, hy⟩ := (hflag (R.e.symm ⟨i, hi⟩)).2 (by rw [hx, R.hx]; exact hk)
      rw [← hy, partialInv_apply]
      simp only [List.filter_cons, hk, if_true, List.map_cons]
      have hlt : rankBelow (r.graph.m2Keep (r.m2z d)) i < m := by
        rw [← hx, ← hy, ← he']; exact (e' y).isLt
      rw [dartsOf_cons_lt e' hlt]
      congr 1
      apply e'.injective
      apply Fin.ext
      rw [he', hy, hx, Equiv.apply_symm_apply]
    · have hnone : Function.partialInv (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag (R.e.symm ⟨i, hi⟩) = none :=
        partialInv_eq_none _ fun y hy => hk (by
          have := (hflag (R.e.symm ⟨i, hi⟩)).1 ⟨y, hy⟩
          rw [hx, R.hx] at this; exact this)
      rw [hnone]
      simp only [List.filter_cons, Bool.not_eq_true] at hk ⊢
      simp [hk]

/-- **A white list of the state after the contraction** is the list of the surviving darts of the record's face,
renumbered, from some dart. -/
theorem M2Run.white_ds (R : M2Run Kt K letters decs PM r nm d st) {m : ℕ}
    (e' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he' : ∀ y, (e' y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {w : WRec Dt} {f : List ℕ × List (List RItem) × ℕ} (hds : ∃ j, w.ds = (dartsOf R.e f.1).rotate j)
    (hcyc : IsCycleList (facePerm st.S) w.ds) (hlt : ∀ i ∈ f.1, i < r.graph.count) :
    ∃ j', (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds =
      (dartsOf e' ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate j' := by
  obtain ⟨j, hj⟩ := hds
  set k := m2Turn st.S R.x₀ w.ds with hk
  have hkl : k ≤ w.ds.length := by
    rw [hk]; unfold m2Turn; split
    · exact List.idxOf_le_length
    · exact Nat.zero_le _
  have hrot : (w.rotate (st.liftAt R.c).deco k).ds = w.ds.rotate k := by
    show w.ds.drop k ++ w.ds.take k = _
    rw [List.rotate_eq_drop_append_take hkl]
  have walks := M2At.face_walks st.C R.move
  have hnone : ∀ x, (x = R.x₀ ∨ x = st.S.right (st.S.left R.x₀)) →
      Function.partialInv (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag x = none := by
    intro x hx
    refine partialInv_eq_none _ fun o e => ?_
    have := (R.move₁.cut_flag_iff ((st.liftAt R.c).m2Norm R.x₀).C x).1 ⟨o, e⟩
    rcases hx with rfl | rfl
    · exact this.1 rfl
    · exact this.2.2.2 rfl
  have htr : pullList (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag (OState.m2Tr R.x₀ (w.ds.rotate k)) =
      pullList (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag (w.ds.rotate k) := by
    unfold OState.m2Tr
    split_ifs with hx
    · have hx' : R.x₀ ∈ w.ds := (List.mem_rotate).mp hx
      have hrc : st.S.right (st.S.left R.x₀) ∈ w.ds := by
        have := hcyc.inv_apply_mem hx'
        rwa [show (facePerm st.S)⁻¹ R.x₀ = st.S.right (st.S.left R.x₀) by
          rw [Equiv.Perm.inv_eq_iff_eq]; exact walks.2.2.1.symm] at this
      have hk' : k = w.ds.idxOf (st.S.right (st.S.left R.x₀)) := by rw [hk]; unfold m2Turn; rw [if_pos hrc]
      have hcr := hcyc.rotate k
      have hlt' : w.ds.idxOf (st.S.right (st.S.left R.x₀)) < w.ds.length := List.idxOf_lt_length_iff.mpr hrc
      have h0 : (w.ds.rotate k)[0]'(by rw [List.length_rotate]; omega) = st.S.right (st.S.left R.x₀) := by
        rw [List.getElem_rotate]
        simp only [Nat.zero_add, hk', Nat.mod_eq_of_lt hlt']
        exact List.getElem_idxOf hlt'
      have hne : st.S.right (st.S.left R.x₀) ≠ R.x₀ := fun e =>
        st.C.mate_at_differentVertex (st.S.left R.x₀) (by rw [e]; exact ⟨-1, by simp⟩)
      have hlen2 : 2 ≤ (w.ds.rotate k).length := by
        rw [List.length_rotate]
        by_contra hc
        have hl1 : w.ds.length ≤ 1 := by omega
        have key : ∀ (L : List Dt), L.length ≤ 1 → ∀ x ∈ L, ∀ y ∈ L, x = y := by
          intro L hL x hx y hy
          rcases L with _ | ⟨a, _ | ⟨b, l⟩⟩
          · simp at hx
          · simp only [List.mem_singleton] at hx hy; rw [hx, hy]
          · simp at hL
        exact hne (key _ hl1 _ hrc _ hx')
      obtain ⟨a, b, rest, hab⟩ : ∃ a b rest, w.ds.rotate k = a :: b :: rest := by
        rcases hq : w.ds.rotate k with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · rw [hq] at hlen2; simp at hlen2
        · rw [hq] at hlen2; simp at hlen2
        · exact ⟨a, b, rest, rfl⟩
      have ha : a = st.S.right (st.S.left R.x₀) := by
        have := h0; simp only [hab, List.getElem_cons_zero] at this; exact this
      have hb : b = R.x₀ := by
        rw [hab] at hcr
        have := IsCycleList.consec (A := []) (B := rest) hcr
        rw [← this, ha, walks.2.2.1]
      rw [hab]
      unfold pullList
      simp only [List.drop_succ_cons, List.drop_zero, List.filterMap_cons, hnone a (Or.inr ha), hnone b (Or.inl hb)]
    · rfl
  show ∃ j', pullList _ (OState.m2Tr R.x₀ (w.rotate (st.liftAt R.c).deco k).ds) = _
  rw [hrot, htr]
  obtain ⟨k₁, h₁⟩ := pullList_rotate (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag w.ds k
  rw [h₁, hj]
  obtain ⟨k₂, h₂⟩ := pullList_rotate (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag (dartsOf R.e f.1) j
  rw [h₂, R.pullList_dartsOf e' he' f.1 hlt, List.rotate_rotate]
  exact ⟨_, rfl⟩

end SymPlGH.Paper.Section14Record
