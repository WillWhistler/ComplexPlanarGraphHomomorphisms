module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafOtherNames
public import SymPlGH.Paper.Section14RecordMoveShadedLeafVerts

/-!
# The corners of the faces away from `W` (Lemma 14.9(b), proof of Lemma 14.23)

The white corner at a dart `c` belongs to the face of `left c`. At a shaded doubled leaf the white corners next to
the black corner of the hub in the bigon, and the white corner of the leaf, belong to the face `W`. So a white corner
of a face other than `W` is no corner of the leaf, and its black neighbours in the record of its vertex, and the root
when it has no neighbour on one side, are not the black corner of the hub in the bigon (`sl_other_corner`). The
vertex entry of such a corner is the hub's when its vertex holds the hub's darts, and otherwise neither end's
(`sl_other_vertex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem cycle_step_sl {α : Type} {p : Equiv.Perm α} {X Y : List α} {a b : α} (h : IsCycleList p (X ++ a :: b :: Y)) :
    p a = b := by
  have h1 := h.2.2 X.length (by simp)
  have hlt : X.length + 1 < (X ++ a :: b :: Y).length := by simp
  simp only [Nat.mod_eq_of_lt hlt] at h1
  simpa [List.getElem_append_right] using h1

theorem cycle_wrap_sl {α : Type} {p : Equiv.Perm α} {Y : List α} {a z : α} (h : IsCycleList p (a :: (Y ++ [z]))) :
    p z = a := by
  have h1 := h.2.2 (Y.length + 1) (by simp)
  have he : (Y.length + 1 + 1) % (a :: (Y ++ [z])).length = 0 := by simp
  simp only [he] at h1
  simpa [List.getElem_append_right] using h1

section Corners

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **The dart after `L d` on the walk of the faces lies in `W`.** -/
theorem sl_FL_mem (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) {d : ℕ}
    (hFS : SLFaceShape r d) : r.graph.F (r.graph.L d) ∈ (r.slW d).1 := by
  obtain ⟨M, hM0, hM⟩ := hFS.ends
  set rl := (endAt r.program (r.slW d) (r.graph.L d)).1 with hrl
  have hs : ∀ (i : ℕ) (hi : i < rl.length), r.graph.F rl[i] = rl[(i + 1) % rl.length]'(Nat.mod_lt _ (by omega)) :=
    face_succ_of_denotes hd hu hI hFS.W_mem ((r.slW d).1.idxOf (r.graph.L d) + 1)
  have hn : rl.length = M.length + 2 := by rw [hM]; simp
  have hlast : rl[M.length + 1]'(by omega) = r.graph.L d := by simp [hM]
  have h := hs (M.length + 1) (by omega)
  rw [hlast] at h
  rw [h]
  have hmem : rl[(M.length + 1 + 1) % rl.length]'(Nat.mod_lt _ (by omega)) ∈ rl := List.getElem_mem _
  exact List.mem_rotate.mp hmem

/-- **A white corner of a face other than `W`**: it is no corner of the leaf, and neither its black neighbours in the
record of its vertex nor the root next to it is the hub's black corner in the bigon. -/
theorem sl_other_corner (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) {d : ℕ}
    (ha : Applies r .shadedLeaf d) (hFS : SLFaceShape r d) {y : Dt} (hy : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcol : st.C.faceColour y = true) (hyd : (e y).val = d) {u : VRec Dt} (hu' : u ∈ st.verts) {A B : List Dt} {c : Dt}
    (hAB : u.ds = A ++ c :: B) (hcw : st.black c = false) (hnot : (e (st.S.left c)).val ∉ (r.slW d).1) :
    y ∉ u.root :: u.ds ∧ (∀ a, A.getLast? = some a → a ≠ st.S.right y) ∧ (A = [] → u.root ≠ st.S.right y) ∧
      (∀ b, B.head? = some b → b ≠ st.S.right y) ∧ (B = [] → u.root ≠ st.S.right y) := by
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  have hcyc : IsCycleList st.S.left⁻¹ (u.root :: u.ds) := hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')
  rw [hAB] at hcyc
  have hRW : r.graph.R d ∈ (r.slW d).1 := by
    obtain ⟨M, -, hM⟩ := hFS.ends
    have : r.graph.R d ∈ (endAt r.program (r.slW d) (r.graph.L d)).1 := by rw [hM]; simp
    exact List.mem_rotate.mp this
  have hFL := sl_FL_mem hd hu hI hFS
  have hLR := ha.2.2.2.1
  -- the left corner of the hub's corner in the bigon is in `W`
  have hA : st.S.left c = st.S.right y → False := fun h => by
    apply hnot; rw [h, eR, hyd]; exact hRW
  have hB : c = st.S.left (st.S.right y) → False := fun h => by
    apply hnot
    rw [h, eL, eL, eR, hyd]
    have : r.graph.L (r.graph.L (r.graph.R d)) = r.graph.F (r.graph.L d) := by
      show _ = r.graph.L (r.graph.R (r.graph.L d))
      rw [← hLR]
    rw [this]; exact hFL
  refine ⟨fun hyu => ?_, fun a ha' e₁ => ?_, fun hA0 e₁ => ?_, fun b hb e₁ => ?_, fun hB0 e₁ => ?_⟩
  · -- the leaf's corners
    have hLL : st.S.left (st.S.left y) = y := hy.1.second_to_first
    have hcu : c ∈ u.root :: u.ds := by rw [hAB]; simp
    have hcyc' : IsCycleList st.S.left⁻¹ (u.root :: u.ds) := hu.records.vertCycle (u.root, u.ds)
      (List.mem_map_of_mem hu')
    have hs := Equiv.Perm.sameCycle_inv.mp (hcyc'.sameCycle_of_mem hyu hcu)
    rcases sameCycle_two_sl hLL hs with rfl | rfl
    · apply hnot; rw [eL, hyd]; exact hFS.L_mem
    · have hb : st.black (st.S.left y) = true := by
        show st.C.faceColour (st.S.left (st.S.left y)) = true
        rw [hLL]; exact hcol
      rw [hb] at hcw; cases hcw
  · obtain ⟨A₀, rfl⟩ : ∃ A₀, A = A₀ ++ [a] := by
      rcases List.eq_nil_or_concat A with rfl | ⟨A₀, a', rfl⟩
      · simp at ha'
      · obtain rfl : a' = a := by simpa using ha'
        exact ⟨A₀, List.concat_eq_append⟩
    have h := cycle_step_sl (X := u.root :: A₀) (a := a) (b := c) (Y := B) (by simpa using hcyc)
    apply hA
    rw [← h, ← e₁]; simp
  · subst hA0
    have h := cycle_step_sl (X := []) (a := u.root) (b := c) (Y := B) (by simpa using hcyc)
    apply hA
    rw [← h, ← e₁]; simp
  · obtain ⟨B₀, rfl⟩ : ∃ B₀, B = b :: B₀ := by
      cases B with
      | nil => simp at hb
      | cons b' B₀ =>
        obtain rfl : b' = b := by simpa using hb
        exact ⟨B₀, rfl⟩
    have h := cycle_step_sl (X := u.root :: A) (a := c) (b := b) (Y := B₀) (by simpa using hcyc)
    apply hB
    rw [← e₁, ← h]; simp
  · subst hB0
    have h := cycle_wrap_sl (a := u.root) (Y := A) (z := c) (by simpa using hcyc)
    apply hB
    rw [← e₁, ← h]; simp

end Corners

end SymPlGH.Paper.Section14Record
