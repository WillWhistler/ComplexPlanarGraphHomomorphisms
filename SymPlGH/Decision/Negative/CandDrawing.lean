module

public import SymPlGH.Decision.Negative.Candidate
public import SymPlGH.Bridge.RotationRowsFromOrbits
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity

/-!
# The drawing of a valid candidate

The negative search enumerates graphs with two marks; it succeeds exactly at infinite type
(Theorem 7.1). On a valid candidate the rotation table gives rotation rows of the apex
graph (`RotationRows.ofHostOrbits`, its orbits being the darts at each vertex). Its rotation
system is isomorphic to the planar map of the rotation table and the pairing, so it has Euler
measure zero. The apex has exactly the two apex darts, so the marks lie in order on one face:
the graph without the apex has an ordered-boundary drawing
(`orderedBoundaryDrawing_of_apexRows_sublist`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Negative

open SymPlGH.Source SymPlGH.Decision.MapTables PlanarHom PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour
open scoped Classical

namespace Cand

variable {c : Cand}

/-- Darts as numbers and as edge ends. -/
def dartEquiv (c : Cand) : Fin c.D ≃ Fin (c.m + 2) × Bool where
  toFun d := (⟨d.val / 2, by have := d.isLt; unfold D at this; omega⟩, decide (d.val % 2 = 0))
  invFun a := ⟨2 * a.1.val + (if a.2 then 0 else 1), by
    have := a.1.isLt; unfold D; split <;> omega⟩
  left_inv d := by
    apply Fin.ext
    by_cases h : d.val % 2 = 0 <;> simp [h] <;> omega
  right_inv a := by
    obtain ⟨e, b⟩ := a
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
      exact ⟨Fin.ext (show (2 * e.val + 1) / 2 = e.val by omega), by simp⟩
    · simp

/-- The dart of `(i, b)` is numbered `2i` for `b = true` and `2i + 1` otherwise. -/
theorem dartEquiv_symm_val (a : Fin (c.m + 2) × Bool) :
    (c.dartEquiv.symm a).val = 2 * a.1.val + (if a.2 then 0 else 1) := rfl

/-- The host of every dart of a candidate is the vertex of its host number. -/
theorem host_dart (d : Fin c.D) :
    (c.graph.dartPair (c.dartEquiv d)).1 = c.vtx (c.hostN d.val) := by
  simp only [dartPair, dartEquiv, Equiv.coe_fn_mk, graph]
  by_cases h : d.val % 2 = 0
  · simp only [h, decide_true, ↓reduceIte]
    congr 2
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    congr 2
    omega

variable (hv : c.Valid)
include hv

/-- The rotation permutation of the map. -/
def rotPerm : Equiv.Perm (Fin c.D) := c.map.rotationPermutation (map_wellFormed hv)

/-- Powers of the rotation permutation iterate the rotation table. -/
theorem rotPerm_pow_val (n : ℕ) (d : Fin c.D) :
    ((rotPerm hv ^ n) d).val = (entry c.rot)^[n] d.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
      exact map_rotation_val hv _

/-- Two darts lie in the same rotation cycle exactly when they have the same host. -/
theorem rotPerm_sameCycle_iff (a b : Fin c.D) :
    (rotPerm hv).SameCycle a b ↔ c.hostN a.val = c.hostN b.val := by
  rw [← hv.2.2.2.2.1 a.val a.isLt b.val b.isLt]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have pos := Function.minimalPeriod_pos_of_mem_periodicPts
      ((rotPerm hv).injective.mem_periodicPts a)
    have le : Function.minimalPeriod (rotPerm hv) a ≤ c.D := by
      have := Function.minimalPeriod_le_card (f := rotPerm hv) (x := a)
      simpa using this
    refine List.mem_map.mpr ⟨n % Function.minimalPeriod (rotPerm hv) a,
      List.mem_range.mpr (by have := Nat.mod_lt n pos; omega), ?_⟩
    rw [← rotPerm_pow_val hv, ← Equiv.Perm.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq,
      Equiv.Perm.iterate_eq_pow, hn]
  · intro h
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    refine ⟨(i : ℤ), ?_⟩
    rw [zpow_natCast]
    apply Fin.ext
    rw [rotPerm_pow_val hv, hi]

/-- The rotation on edge ends. -/
def turn : Equiv.Perm (Fin (c.m + 2) × Bool) := c.dartEquiv.permCongr (rotPerm hv)

/-- Powers of the turn are the transported powers of the rotation permutation. -/
theorem turn_pow_apply (n : ℕ) (a : Fin (c.m + 2) × Bool) :
    (turn hv ^ n) a = c.dartEquiv ((rotPerm hv ^ n) (c.dartEquiv.symm a)) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      simp [turn, Equiv.permCongr_apply]

/-- Two darts lie on the same cycle of the turn exactly when they have the same host vertex. -/
theorem turn_sameCycle_iff (a b : Fin (c.m + 2) × Bool) :
    (turn hv).SameCycle a b ↔ (c.graph.dartPair a).1 = (c.graph.dartPair b).1 := by
  have key : (turn hv).SameCycle a b ↔ (rotPerm hv).SameCycle (c.dartEquiv.symm a)
      (c.dartEquiv.symm b) := by
    constructor
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      refine ⟨(n : ℤ), ?_⟩
      rw [zpow_natCast]
      rw [turn_pow_apply] at hn
      rw [← hn, Equiv.symm_apply_apply]
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      refine ⟨(n : ℤ), ?_⟩
      rw [zpow_natCast, turn_pow_apply, hn, Equiv.apply_symm_apply]
  rw [key, rotPerm_sameCycle_iff hv, ← c.dartEquiv.apply_symm_apply a,
    ← c.dartEquiv.apply_symm_apply b, host_dart, host_dart, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  constructor
  · intro h; rw [h]
  · exact vtx_injective (hostN_lt hv (c.dartEquiv.symm a).isLt)
      (hostN_lt hv (c.dartEquiv.symm b).isLt)

/-- **The rotation rows** of the apex graph. -/
def rows : RotationRows c.graph :=
  RotationRows.ofHostOrbits c.graph (turn hv) (turn_sameCycle_iff hv)

/-- The rotation system of the rows is the map of the rotation table. -/
def rowsIso : (rotationSystem (rows hv)).Isomorphism (c.map.componentPermutationSystem
    (map_wellFormed hv)) where
  pointEquiv := c.dartEquiv.symm
  left_commutes p := by
    change c.dartEquiv.symm ((rows hv).rotation p) = rotPerm hv (c.dartEquiv.symm p)
    rw [rows, RotationRows.ofHostOrbits_rotation]
    simp [turn, Equiv.permCongr_apply]
  right_commutes p := by
    apply Fin.ext
    change (c.dartEquiv.symm (reversePerm _ p)).val = pairN (c.dartEquiv.symm p).val
    obtain ⟨e, b⟩ := p
    rw [dartEquiv_symm_val, dartEquiv_symm_val]
    simp only [reversePerm, Equiv.coe_fn_mk, pairN]
    cases b <;> simp

/-- The rotation system of the rows has Euler measure zero. -/
theorem rows_plane : (rotationSystem (rows hv)).planarEulerMeasure = 0 :=
  (rowsIso hv).planarEulerMeasure_eq.trans
    (c.map.componentPermutationSystem_planarEulerMeasure_zero (map_wellFormed hv)
      (map_isPlanar hv))

/-- The two apex edges. -/
def outerEdge (c : Cand) (i : Fin 2) : Fin (c.m + 2) := ⟨c.m + i.val, by omega⟩

omit hv in
/-- The second end of each outer edge is the corresponding mark. -/
theorem hostN_outer_dst (i : Fin 2) : c.hostN (2 * (c.outerEdge i).val + 1) = i.val := by
  have h1 : ¬ (2 * (c.m + i.val) + 1) / 2 < c.m := by omega
  have h2 : ¬ (2 * (c.m + i.val) + 1) % 2 = 0 := by omega
  simp only [hostN, outerEdge, h1, h2, ↓reduceIte]
  omega

omit hv in
/-- The `i`-th outer edge of the candidate graph ends at the boundary vertex `i`. -/
theorem outer_dst (i : Fin 2) : c.graph.dst (c.outerEdge i) = some (.inl i) := by
  simp only [graph]
  rw [hostN_outer_dst]
  simp [vtx, i.isLt]

omit hv in
/-- A code is no vertex exactly when it is at least `k + 2`. -/
theorem vtx_eq_none_iff {v : ℕ} : c.vtx v = none ↔ c.k + 2 ≤ v := by
  unfold vtx
  split_ifs <;> simp <;> omega

/-- A dart is hosted at the apex exactly when it is the first end of an apex edge. -/
theorem hostN_apex_iff {d : ℕ} (hd : d < c.D) :
    c.k + 2 ≤ c.hostN d ↔ c.m ≤ d / 2 ∧ d % 2 = 0 := by
  have hD : d / 2 < c.m + 2 := by unfold D at hd; omega
  unfold hostN
  split_ifs with h1 h2 h3
  · have := (hv.1 _ (getD_mem_edges h1)).1
    omega
  · have := (hv.1 _ (getD_mem_edges h1)).2
    omega
  · omega
  · omega

/-- The darts without host are the first ends of the two outer edges. -/
theorem host_none_iff (a : Fin (c.m + 2) × Bool) :
    (c.graph.dartPair a).1 = none ↔ a = (c.outerEdge 0, true) ∨ a = (c.outerEdge 1, true) := by
  rw [← c.dartEquiv.apply_symm_apply a, host_dart, vtx_eq_none_iff,
    hostN_apex_iff hv (c.dartEquiv.symm a).isLt, dartEquiv_symm_val, Equiv.apply_symm_apply]
  obtain ⟨e, b⟩ := a
  have he := e.isLt
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_false, or_self, iff_false]
    omega
  · simp only [↓reduceIte, Nat.add_zero, Prod.mk.injEq, and_true]
    constructor
    · intro h
      by_cases h5 : e.val = c.m
      · left; exact Fin.ext (by simp [outerEdge]; omega)
      · right; exact Fin.ext (by simp [outerEdge]; omega)
    · rintro (h | h) <;> (subst h; simp [outerEdge])

omit hv in
/-- A list without duplicates whose members are exactly `p` and `q` is `[p, q]` or `[q, p]`. -/
theorem list_pair_of_mem_iff {α : Type} {l : List α} {p q : α} (hpq : p ≠ q) (nd : l.Nodup)
    (h : ∀ x, x ∈ l ↔ x = p ∨ x = q) : l = [p, q] ∨ l = [q, p] := by
  have hp : p ∈ l := (h p).mpr (.inl rfl)
  have hq : q ∈ l := (h q).mpr (.inr rfl)
  have hperm : l.Perm [p, q] := by
    rw [List.perm_ext_iff_of_nodup nd (by simp [hpq])]
    intro x
    rw [h x]
    simp
  have hlen := hperm.length_eq
  match l, hlen with
  | [a, b], _ =>
      have ha := (h a).mp (by simp)
      have hb := (h b).mp (by simp)
      have hab : a ≠ b := by simpa using nd
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd rfl hab

/-- **The drawing of a valid candidate**: the graph without the apex has its two marks in order
on one face. -/
theorem drawing : Nonempty (SymPlGH.OrderedBoundaryDrawing (SymPlGH.apexFreeGraph c.graph)) := by
  have hpq : ((c.outerEdge 0, true) : Fin (c.m + 2) × Bool) ≠ (c.outerEdge 1, true) := by
    intro h
    have := congrArg (fun a => a.1.val) h
    simp [outerEdge] at this
  have hrow := list_pair_of_mem_iff hpq ((rows hv).nodup none) (fun x => by
    rw [(rows hv).mem]
    exact host_none_iff hv x)
  have sub : ∃ s, (List.ofFn fun i : Fin 2 => (c.outerEdge i, true)).Sublist
      (((rows hv).row none).rotate s) := by
    rcases hrow with h | h
    · exact ⟨0, by rw [h]; simp⟩
    · exact ⟨1, by rw [h]; simp⟩
  obtain ⟨s, hs⟩ := sub
  exact SymPlGH.orderedBoundaryDrawing_of_apexRows_sublist c.graph (rows hv) (rows_plane hv)
    c.outerEdge s hs outer_dst

end Cand

end SymPlGH.Decision.Negative
