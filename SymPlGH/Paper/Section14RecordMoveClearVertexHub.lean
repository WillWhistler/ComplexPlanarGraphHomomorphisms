module

public import SymPlGH.Paper.Section14RecordMoveClearVertex
public import SymPlGH.Paper.Section14RecordMoveWBPieces
public import SymPlGH.Paper.Section14RecordMoveWBDarts

/-!
# The vertex of a dart in a record (proof of Lemma 14.23)

The clearing of a vertex (`Record.clearVertex`) finds the tree of the vertex of a dart `x` as the first vertex tree
whose root dart lies on the rotation cycle of `x` (`Record.hubIndex`). For a record that describes an open state, two
darts of the code are at one vertex exactly when they are on one cycle of the rotation of the state
(`sameVertex_iff`), and the tree found is that of the record of the vertex of `x` in the state (`hub_lookup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **Two darts are at one vertex of the code** exactly when they are on one cycle of the rotation of the state. -/
theorem sameVertex_iff {r : Record} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hL : ∀ d, (e (st.S.left d)).val = r.graph.left.getD (e d) 0) (a b : Dt) :
    r.graph.sameVertex (e a).val (e b).val = true ↔ st.S.left.SameCycle a b := by
  have hP : ∀ (k : ℕ) (z : Dt), (e ((st.S.left ^ k) z)).val = r.graph.L^[k] (e z) :=
    enum_pow e st.S.left r.graph.L hL
  unfold DartCode.sameVertex
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, -, hk⟩
    have hk' : r.graph.L^[k] (e a) = (e b).val := by simpa using hk
    rw [← hP] at hk'
    have : (st.S.left ^ k) a = b := e.injective (Fin.ext hk')
    exact ⟨k, by simpa using this⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have hcard : Fintype.card Dt = r.graph.count := by simpa using Fintype.card_congr e
    set p := Function.minimalPeriod st.S.left a
    have hp : p ≤ r.graph.count := hcard ▸ Function.minimalPeriod_le_card
    have hper : Function.IsPeriodicPt st.S.left (orderOf st.S.left) a := by
      show (⇑st.S.left)^[orderOf st.S.left] a = a
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
      rfl
    have hp0 : 0 < p := hper.minimalPeriod_pos (orderOf_pos _)
    have hkm : (st.S.left ^ (k % p)) a = b := by
      rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hk]
    refine ⟨k % p, List.mem_range.mpr (by have := Nat.mod_lt k hp0; omega), ?_⟩
    rw [← hP, hkm]
    simp

/-- **The tree that the clearing finds at the dart `x`** is the tree of the record of the vertex of `x` in the state
the record describes. -/
theorem hub_lookup {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (x : Dt) :
    ∃ v ∈ st.verts, x ∈ v.root :: v.ds ∧ ∃ h : r.hubIndex (e x).val < r.vertexTrees.length,
      (r.vertexTrees[r.hubIndex (e x).val]).1 = (e v.root).val ∧
      CTree.Matches Kt (st.C.shore v.root) v.tree ((r.vertexTrees[r.hubIndex (e x).val]).2.toCTree r.program nm) := by
  obtain ⟨-, ⟨hL, -, -, -, -, ⟨vs, hvp, hvF⟩, -⟩, -⟩ := hd
  have hcov := hu.records.vertCover x
  obtain ⟨⟨ρ, dsρ⟩, hm, hx⟩ := List.mem_flatMap.mp hcov
  obtain ⟨v, hv, hve⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at hve
  obtain ⟨rfl, rfl⟩ := hve
  have hvs : v ∈ vs := hvp.mem_iff.mpr hv
  obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hvs
  have hlen := hvF.length_eq
  have hi' : i < r.vertexTrees.length := hlen ▸ hi
  have hF := List.forall₂_iff_get.mp hvF
  have hFi := hF.2 i hi hi'
  simp only [List.get_eq_getElem] at hFi
  rw [hvi] at hFi
  -- the vertices of the state have disjoint darts
  have hpw₀ : st.verts.Pairwise fun a b => List.Disjoint (a.root :: a.ds) (b.root :: b.ds) := by
    have h := hu.records.vertNodup
    rw [List.flatMap_map] at h
    exact (List.nodup_flatMap.mp h).2
  have hpw : vs.Pairwise fun a b => List.Disjoint (a.root :: a.ds) (b.root :: b.ds) :=
    (hvp.pairwise_iff fun h => List.Disjoint.symm h).mpr hpw₀
  have hsame : ∀ u ∈ st.verts, ∀ y, (st.S.left.SameCycle u.root y ↔ y ∈ u.root :: u.ds) := by
    intro u hu' y
    have cyc := hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')
    constructor
    · intro h
      exact cyc.mem_of_sameCycle List.mem_cons_self (Equiv.Perm.sameCycle_inv.mpr h)
    · intro h
      exact Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self h)
  have hidx : r.hubIndex (e x).val = i := by
    unfold Record.hubIndex
    rw [List.findIdx_eq hi']
    refine ⟨?_, fun j hj => ?_⟩
    · rw [← hFi.1, sameVertex_iff hL]
      exact (hsame v hv x).mpr hx
    · have hFj := hF.2 j (by omega) (by omega)
      simp only [List.get_eq_getElem] at hFj
      cases hc : r.graph.sameVertex (r.vertexTrees[j]).1 (e x).val
      · rfl
      · exfalso
        rw [← hFj.1, sameVertex_iff hL] at hc
        have hmj : vs[j] ∈ st.verts := hvp.mem_iff.mp (List.getElem_mem _)
        have hxj := (hsame _ hmj x).mp hc
        have hdis := List.pairwise_iff_getElem.mp hpw j i (by omega) hi hj
        rw [hvi] at hdis
        exact List.disjoint_left.mp hdis hxj hx
  refine ⟨v, hv, hx, hidx ▸ hi', ?_, ?_⟩
  · simp only [hidx]; exact hFi.1.symm
  · simp only [hidx]; exact hFi.2

/-- **The place of the tree that the clearing finds at `x`**: the place in the list of vertex trees of the record of
the vertex of `x`, for any listing of the records of the state matched with the vertex trees. -/
theorem hub_index {r : Record} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hL : ∀ d, (e (st.S.left d)).val = r.graph.left.getD (e d) 0) (hu : UInv Kt letters decs PM st)
    {P : VRec Dt → ℕ × RTree → Prop} (hP : ∀ v w, P v w → (e v.root).val = w.1) {vs : List (VRec Dt)}
    (hvp : vs.Perm st.verts) (hvF : List.Forall₂ P vs r.vertexTrees) {x : Dt} {v : VRec Dt} (hv : v ∈ st.verts)
    (hx : x ∈ v.root :: v.ds) {i : ℕ} (hi : i < vs.length) (hvi : vs[i] = v) : r.hubIndex (e x).val = i := by
  have hlen := hvF.length_eq
  have hi' : i < r.vertexTrees.length := hlen ▸ hi
  have hF := List.forall₂_iff_get.mp hvF
  have hpw₀ : st.verts.Pairwise fun a b => List.Disjoint (a.root :: a.ds) (b.root :: b.ds) := by
    have h := hu.records.vertNodup
    rw [List.flatMap_map] at h
    exact (List.nodup_flatMap.mp h).2
  have hpw : vs.Pairwise fun a b => List.Disjoint (a.root :: a.ds) (b.root :: b.ds) :=
    (hvp.pairwise_iff fun h => List.Disjoint.symm h).mpr hpw₀
  have hsame : ∀ u ∈ st.verts, ∀ y, (st.S.left.SameCycle u.root y ↔ y ∈ u.root :: u.ds) := by
    intro u hu' y
    have cyc := hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')
    constructor
    · intro h
      exact cyc.mem_of_sameCycle List.mem_cons_self (Equiv.Perm.sameCycle_inv.mpr h)
    · intro h
      exact Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self h)
  unfold Record.hubIndex
  rw [List.findIdx_eq hi']
  refine ⟨?_, fun j hj => ?_⟩
  · have hFi := hP _ _ (hF.2 i hi hi')
    simp only [List.get_eq_getElem, hvi] at hFi
    rw [← hFi, sameVertex_iff hL]
    exact (hsame v hv x).mpr hx
  · have hFj := hP _ _ (hF.2 j (by omega) (by omega))
    simp only [List.get_eq_getElem] at hFj
    cases hc : r.graph.sameVertex (r.vertexTrees[j]).1 (e x).val
    · rfl
    · exfalso
      rw [← hFj, sameVertex_iff hL] at hc
      have hmj : vs[j] ∈ st.verts := hvp.mem_iff.mp (List.getElem_mem _)
      have hxj := (hsame _ hmj x).mp hc
      have hdis := List.pairwise_iff_getElem.mp hpw j i (by omega) hi hj
      rw [hvi] at hdis
      exact List.disjoint_left.mp hdis hxj hx

/-- Two records of the state that hold one dart are one. -/
theorem vert_unique {st : OState Dt} (hu : UInv Kt letters decs PM st) {u v : VRec Dt} (hu' : u ∈ st.verts)
    (hv : v ∈ st.verts) {x : Dt} (hxu : x ∈ u.root :: u.ds) (hxv : x ∈ v.root :: v.ds) : u = v := by
  have h := hu.records.vertNodup
  rw [List.flatMap_map] at h
  have hpw := (List.nodup_flatMap.mp h).2
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hu'
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hv
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd hxv (List.disjoint_left.mp (List.pairwise_iff_getElem.mp hpw a b ha hb hab) hxu)
  · subst hab; rfl
  · exact absurd hxu (List.disjoint_left.mp (List.pairwise_iff_getElem.mp hpw b a hb ha hab) hxv)

end SymPlGH.Paper.Section14Record
