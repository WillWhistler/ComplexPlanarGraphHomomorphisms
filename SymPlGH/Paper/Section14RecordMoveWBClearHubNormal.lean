module

public import SymPlGH.Paper.Section14RecordMoveWBClearEmptyStretch
public import SymPlGH.Paper.Section14RecordMoveWBTermVacCodes
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvSpot

/-!
# The tree of a vertex of a white bigon is in normal form (proof of Theorem 14.10, `Clearing`)

At the place of a clearing the tree of the vertex is in normal form or the dead equality tensor; the dead one has no
corner leaf, so its vertex has one black corner and two darts, and `L⁻¹ (L⁻¹ x) = x` (`ClearSpot.hub_normal`). A
vertex of a white bigon has at least three darts (`WBAt.left_left_ne`), so its tree is in normal form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **At the place of a clearing at a vertex with more than two darts, the tree of the vertex is in normal form.** -/
theorem ClearSpot.hub_normal {r : Record} {x : ℕ} (h : ClearSpot r x)
    (hL2 : r.graph.Linv (r.graph.Linv x) ≠ x) : (r.hubTree x).Normal := by
  rcases h.hubNormal with hn | hdead
  · exact hn
  exfalso
  have hc := h.corners
  rw [hdead] at hc
  have hn : (r.hubSecs x).length - 1 = 0 := by
    have := congrArg List.length hc
    simpa [RTree.cornerNames, RForest.cornerNames] using this.symm
  obtain ⟨m, hm, hx⟩ := h.x_at
  have hm0 : m = 0 := by omega
  have hlen : (r.hubSecs x).length = 1 := by omega
  subst hm0
  set ρ := r.hubRoot x with hρ
  have ho := h.orbit 0
  rw [hlen, ← hρ] at ho
  have ho' : r.graph.Linv (r.graph.Linv ρ) = ρ := ho
  have hx' : x = ρ := hx
  apply hL2
  rw [hx']
  exact ho'

/-- The tree found at the place of a clearing at a vertex with more than two darts is in normal form. -/
theorem ClearSpot.hub_normal_at {r : Record} {x : ℕ} (h : ClearSpot r x)
    (hL2 : r.graph.Linv (r.graph.Linv x) ≠ x) :
    ∀ hi : r.hubIndex x < r.vertexTrees.length, (r.vertexTrees[r.hubIndex x]'hi).2.Normal := by
  intro hi
  have := h.hub_normal hL2
  simpa [Record.hubTree, Record.hubRec, List.getD_eq_getElem?_getD, hi] using this

/-- **A dart of a vertex with more than two darts**, read on the dart code that follows the state. -/
theorem linv_linv_ne {Dt : Type} [Fintype Dt] {S : PermutationSystem Dt} {c : DartCode} {e : Dt ≃ Fin c.count}
    (hL : ∀ x, (e (S.left x)).val = c.L (e x).val) {y : Dt} (hy : S.left (S.left y) ≠ y) :
    c.Linv (c.Linv (e y).val) ≠ (e y).val := by
  rw [vac_Linv_e hL, vac_Linv_e hL]
  intro h
  have h' : S.left⁻¹ (S.left⁻¹ y) = y := e.injective (Fin.ext h)
  apply hy
  calc S.left (S.left y) = S.left (S.left (S.left⁻¹ (S.left⁻¹ y))) := by rw [h']
    _ = y := by simp

end SymPlGH.Paper.Section14Record
