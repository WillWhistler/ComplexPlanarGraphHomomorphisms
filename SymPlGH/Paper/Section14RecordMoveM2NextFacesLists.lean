module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesDart

/-!
# The list of the outer face after the contraction (Lemma 14.8)

The outer face of the state after the contraction is listed, like a white face, by its surviving darts in the order
of the old list, from some dart (`M2Run.list_ds`, `M2Run.next_pieces`, `M2Run.outer_ds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r' : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **A face list of the state, turned for the normal form and contracted**, is the list of the surviving darts of the
record's face, renumbered, from some dart. -/
theorem M2Run.list_ds (R : M2Run Kt K letters decs PM r nm d st) {m : ℕ}
    (e' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he' : ∀ y, (e' y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {L : List Dt} {f : List ℕ × List (List RItem) × ℕ} (hds : ∃ j, L = (dartsOf R.e f.1).rotate j)
    (hcyc : IsCycleList (facePerm st.S) L) (hlt : ∀ i ∈ f.1, i < r.graph.count) :
    ∃ j', pullList (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag
        (OState.m2Tr R.x₀ (L.drop (m2Turn st.S R.x₀ L) ++ L.take (m2Turn st.S R.x₀ L))) =
      (dartsOf e' ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate j' := by
  obtain ⟨j, hj⟩ := hds
  set k := m2Turn st.S R.x₀ L with hk
  have hkl : k ≤ L.length := by
    rw [hk]; unfold m2Turn; split
    · exact List.idxOf_le_length
    · exact Nat.zero_le _
  have hrot : L.drop k ++ L.take k = L.rotate k := (List.rotate_eq_drop_append_take hkl).symm
  have walks := M2At.face_walks st.C R.move
  have hnone : ∀ x, (x = R.x₀ ∨ x = st.S.right (st.S.left R.x₀)) →
      Function.partialInv (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag x = none := by
    intro x hx
    refine partialInv_eq_none _ fun o e => ?_
    have := (R.move₁.cut_flag_iff ((st.liftAt R.c).m2Norm R.x₀).C x).1 ⟨o, e⟩
    rcases hx with rfl | rfl
    · exact this.1 rfl
    · exact this.2.2.2 rfl
  have htr : pullList (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag (OState.m2Tr R.x₀ (L.rotate k)) =
      pullList (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag (L.rotate k) := by
    unfold OState.m2Tr
    split_ifs with hx
    · have hx' : R.x₀ ∈ L := (List.mem_rotate).mp hx
      have hrc : st.S.right (st.S.left R.x₀) ∈ L := by
        have := hcyc.inv_apply_mem hx'
        rwa [show (facePerm st.S)⁻¹ R.x₀ = st.S.right (st.S.left R.x₀) by
          rw [Equiv.Perm.inv_eq_iff_eq]; exact walks.2.2.1.symm] at this
      have hk' : k = L.idxOf (st.S.right (st.S.left R.x₀)) := by rw [hk]; unfold m2Turn; rw [if_pos hrc]
      have hcr := hcyc.rotate k
      have hlt' : L.idxOf (st.S.right (st.S.left R.x₀)) < L.length := List.idxOf_lt_length_iff.mpr hrc
      have h0 : (L.rotate k)[0]'(by rw [List.length_rotate]; omega) = st.S.right (st.S.left R.x₀) := by
        rw [List.getElem_rotate]
        simp only [Nat.zero_add, hk', Nat.mod_eq_of_lt hlt']
        exact List.getElem_idxOf hlt'
      have hne : st.S.right (st.S.left R.x₀) ≠ R.x₀ := fun e =>
        st.C.mate_at_differentVertex (st.S.left R.x₀) (by rw [e]; exact ⟨-1, by simp⟩)
      have hlen2 : 2 ≤ (L.rotate k).length := by
        rw [List.length_rotate]
        by_contra hc
        have hl1 : L.length ≤ 1 := by omega
        have key : ∀ (L : List Dt), L.length ≤ 1 → ∀ x ∈ L, ∀ y ∈ L, x = y := by
          intro L hL x hx y hy
          rcases L with _ | ⟨a, _ | ⟨b, l⟩⟩
          · simp at hx
          · simp only [List.mem_singleton] at hx hy; rw [hx, hy]
          · simp at hL
        exact hne (key _ hl1 _ hrc _ hx')
      obtain ⟨a, b, rest, hab⟩ : ∃ a b rest, L.rotate k = a :: b :: rest := by
        rcases hq : L.rotate k with _ | ⟨a, _ | ⟨b, rest⟩⟩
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
  rw [hrot, htr]
  obtain ⟨k₁, h₁⟩ := pullList_rotate (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag L k
  rw [h₁, hj]
  obtain ⟨k₂, h₂⟩ := pullList_rotate (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag (dartsOf R.e f.1) j
  rw [h₂, R.pullList_dartsOf e' he' f.1 hlt, List.rotate_rotate]
  exact ⟨_, rfl⟩

/-- **The pieces of the state after the contraction**: the outer list, turned for the normal form and contracted, on
the surviving darts. -/
theorem M2Run.next_pieces (R : M2Run Kt K letters decs PM r nm d st) :
    R.next.pieces = [.face (pullList (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag
      (OState.m2Tr R.x₀ (R.ds.drop (m2Turn st.S R.x₀ R.ds) ++ R.ds.take (m2Turn st.S R.x₀ R.ds))))] := by
  show (((st.liftAt R.c).m2Norm R.x₀).m2PiecesD R.x₀).map (Piece.pullTo _) = _
  unfold OState.m2PiecesD
  show ((((st.liftAt R.c).m2Mid R.x₀).pieces.map (Piece.rotateBy (m2Turn (st.liftAt R.c).S R.x₀))).map
    (Piece.mapFace (OState.m2Tr R.x₀))).map (Piece.pullTo _) = _
  have e' : ((st.liftAt R.c).m2Mid R.x₀).pieces = st.pieces := rfl
  rw [e', R.pieces]
  rfl

/-- **The outer list of the state after the contraction** is the list of the surviving darts of the record's outer
face, renumbered, from some dart. -/
theorem M2Run.outer_ds (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) {m : ℕ}
    (e' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he' : ∀ y, (e' y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {f : List ℕ × List (List RItem) × ℕ} (hds : ∃ j, R.ds = (dartsOf R.e f.1).rotate j)
    (hlt : ∀ i ∈ f.1, i < r.graph.count) :
    ∃ ds', R.next.pieces = [.face ds'] ∧ ∃ j', ds' =
      (dartsOf e' ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate j' := by
  have hcyc : IsCycleList (facePerm st.S) R.ds :=
    (hu.records.outerCycle R.ds (by rw [R.pieces]; exact List.mem_singleton_self _)).1
  exact ⟨_, R.next_pieces, R.list_ds e' he' hds hcyc hlt⟩

end SymPlGH.Paper.Section14Record
