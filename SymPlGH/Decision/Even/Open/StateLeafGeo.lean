module

public import SymPlGH.Decision.Even.Open.StateLeaf

/-!
# The darts of the move of a folded white petal

Lemma 14.11 (the unshaded leaf with repeated host), on the open state, with
the data of the move (`LeafData`): the petal `[r₂, d]` (`r₂ = right (left d)`), the vertex `u` of `d` with the darts
`d`, `left d`, the hub rooted at `r₂` with the darts `r₁ = right d` (the corner of the petal), `P_i` at `left⁻¹ r₁`,
the white corner `left⁻¹ P_i` after its stem, and the black face `F` listed from `right d`. The colours of the corners,
the cycles of the records and of the petal, and the corner contents at the hub (`LeafData.split_hub`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Geo

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : LeafPlan D} (dat : LeafData Kt decs st pl)

include dat in
/-- The host vertex of the leaf move is a vertex of the state. -/
theorem LeafData.mem_h : st.lpH pl ∈ st.verts := by rw [dat.verts]; exact List.mem_cons_self

include dat in
/-- The upper vertex of the leaf move is a vertex of the state. -/
theorem LeafData.memU : st.lpU pl ∈ st.verts := by
  rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self

include dat in
/-- Every remaining vertex record is a vertex of the state. -/
theorem LeafData.memRest {v : VRec D} (hv : v ∈ pl.restV) : v ∈ st.verts := by
  rw [dat.verts]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)

include dat in
/-- The black face of the leaf is a black face. -/
theorem LeafData.memF : (st.S.right pl.d :: st.S.left pl.d :: pl.Fr) ∈ st.blacks := by
  rw [dat.blacks]; exact List.mem_cons_self

include dat in
/-- The white bigon of the leaf is a white face. -/
theorem LeafData.memP : [st.lpR₂ pl, pl.d] ∈ st.whites.map (·.ds) := by
  rw [dat.whites]; exact List.mem_cons_self

include inv dat in
/-- **The petal is a white face of two darts.** -/
theorem LeafData.petalCycle : IsCycleList (facePerm st.S) [st.lpR₂ pl, pl.d] ∧
    st.C.faceColour (st.lpR₂ pl) = false ∧ st.C.faceColour pl.d = false := by
  obtain ⟨cyc, col⟩ := inv.records.whiteCycle _ dat.memP
  exact ⟨cyc, col _ List.mem_cons_self, col _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

include inv dat in
/-- The face permutation sends the leaf dart to the second return dart. -/
theorem LeafData.phi_d : facePerm st.S pl.d = st.lpR₂ pl := by
  have h := (dat.petalCycle inv).1.2.2 1 (by simp)
  simpa using h

include inv dat in
/-- The record of the hub is a cycle of `left⁻¹` from `r₂`. -/
theorem LeafData.cyc_h : IsCycleList st.S.left⁻¹ (st.lpR₂ pl :: st.lpR₁ pl :: st.lpKi pl :: pl.dsH) :=
  inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.mem_h, rfl⟩)

include inv dat in
/-- The record of `u` is the cycle `[d, left d]`. -/
theorem LeafData.cycU : IsCycleList st.S.left⁻¹ [pl.d, st.S.left pl.d] :=
  inv.records.vertCycle _ (List.mem_map.mpr ⟨_, dat.memU, rfl⟩)

include inv dat in
/-- The leaf dart is fixed by two left moves. -/
theorem LeafData.left_left : st.S.left (st.S.left pl.d) = pl.d := by
  have h := (dat.cycU inv).2.2 0 (by simp)
  have h' : st.S.left⁻¹ pl.d = st.S.left pl.d := by simpa using h
  have := congrArg st.S.left h'
  rwa [WBAt.left_left_inv, eq_comm] at this

include inv dat in
/-- The second return dart is black. -/
theorem LeafData.black_r₂ : st.black (st.lpR₂ pl) = true := inv.root_black dat.mem_h

include inv dat in
/-- The leaf dart is black. -/
theorem LeafData.black_d : st.black pl.d = true := inv.root_black dat.memU

include inv dat in
/-- The host darts alternate in colour. -/
theorem LeafData.alt_h : AltDarts st.black (st.lpR₁ pl :: st.lpKi pl :: pl.dsH) := inv.alt_darts dat.mem_h

include inv dat in
/-- The first return dart is white. -/
theorem LeafData.white_r₁ : st.black (st.lpR₁ pl) = false := (dat.alt_h inv).1

include inv dat in
/-- The inner corner dart is black. -/
theorem LeafData.black_ki : st.black (st.lpKi pl) = true := (dat.alt_h inv).2.1

include inv dat in
/-- The left neighbour of the leaf dart is white. -/
theorem LeafData.white_left : st.black (st.S.left pl.d) = false := by
  have h := inv.alt_darts dat.memU
  exact h

include inv dat in
/-- The darts of the hub after `P_i` start with the white corner after its stem. -/
theorem LeafData.dsH_head : ∃ rest, pl.dsH = st.lpKb pl :: rest := by
  have halt := (dat.alt_h inv).2.2
  have hstep := inv.step_chain dat.mem_h
  cases h : pl.dsH with
  | nil => rw [h] at halt; exact absurd halt id
  | cons w rest =>
      refine ⟨rest, ?_⟩
      have h' : StepChain (⇑st.S.left⁻¹) (st.lpR₂ pl :: st.lpR₁ pl :: st.lpKi pl :: w :: rest) := by
        have := hstep
        unfold OState.lpH at this
        rw [h] at this
        exact this
      rw [h'.2.2.1.symm]
      rfl

include inv dat in
/-- The base corner dart is white. -/
theorem LeafData.white_kb : st.black (st.lpKb pl) = false := by
  obtain ⟨rest, hrest⟩ := dat.dsH_head inv
  have halt := (dat.alt_h inv).2.2
  rw [hrest] at halt
  cases rest with
  | nil => exact halt
  | cons _ _ => exact halt.1

include inv dat in
/-- The corner of the petal at the hub holds only legs: the petal is an inner face, which reads no mark. -/
theorem LeafData.r₁_legs : ∀ x ∈ st.seg (st.lpR₁ pl), ∃ n, x = Sum.inl n := by
  have hw : (⟨[st.lpR₂ pl, pl.d], pl.petal⟩ : WRec D) ∈ st.whites := by rw [dat.whites]; exact List.mem_cons_self
  have hm := inv.inner_marks _ hw
  have hin : ∀ x ∈ st.seg (st.lpR₁ pl), x ∈ st.deco.reading [st.lpR₂ pl, pl.d] := by
    intro x hx
    rw [Deco.reading_pair]
    have e : st.deco.right pl.d = st.lpR₁ pl := rfl
    rw [e]
    simp only [List.mem_append]
    tauto
  intro x hx
  rcases inv.seg_items _ (dat.white_r₁ inv) x hx with hl | rfl | rfl
  · exact hl
  · exact absurd (hin _ hx) hm.1
  · exact absurd (hin _ hx) hm.2

include inv dat in
/-- **The corner of the petal at the hub reads the first sides of the stack of `P_i`.** -/
theorem LeafData.seg_r₁ : st.seg (st.lpR₁ pl) = (stackFirst pl.ps).map Sum.inl :=
  inv.seg_of_stack dat.mem_h (dat.white_r₁ inv) (dat.black_ki inv) (dat.r₁_legs inv)

include inv dat in
/-- **The corner after the stem of `P_i` reads the second sides of the stack first.** -/
theorem LeafData.seg_kb : ∃ S, st.seg (st.lpKb pl) = (stackSecond pl.ps).map Sum.inl ++ S := by
  obtain ⟨rest, hrest⟩ := dat.dsH_head inv
  have h := inv.items _ dat.mem_h
  have halt := (dat.alt_h inv).2.2
  rw [hrest] at halt
  change (CTree.copy (CForest.ofList (stackOn pl.ps (.leaf (st.cname (st.lpKi pl))) :: pl.Th))).items =
    ((st.lpR₁ pl :: st.lpKi pl :: pl.dsH).map st.cornerItems).flatten at h
  rw [hrest] at h
  have hw : st.black (st.lpKb pl) = false := by
    cases rest with
    | nil => exact halt
    | cons _ _ => exact halt.1
  simp only [CTree.items, CForest.ofList, CForest.items, items_stackOn, List.map_cons, List.flatten_cons,
    OState.cornerItems, dat.white_r₁ inv, dat.black_ki inv, hw, Bool.false_eq_true, ↓reduceIte, dat.seg_r₁ inv,
    ← stackA_eq, List.append_assoc] at h
  have h' := List.append_cancel_left h
  simp only [List.cons_append, List.cons.injEq, true_and, List.nil_append] at h'
  rw [stackB_eq] at h'
  refine legs_prefix h' (fun x hx => by obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact ⟨n, rfl⟩) ?_
  cases rest with
  | nil => exact .inl rfl
  | cons b' rest' =>
      refine .inr ⟨(rest'.map st.cornerItems).flatten, st.cname b', ?_⟩
      have hb : st.black b' = true := halt.2.1
      simp only [List.map_cons, List.flatten_cons]
      unfold OState.cornerItems
      rw [ite_eq_left hb]
      rfl

end Geo

end SymPlGH.Decision.Even.Open
