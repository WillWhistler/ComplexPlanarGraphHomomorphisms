module

public import SymPlGH.Paper.Census.CoreInterfaces
public import SymPlGH.Paper.Census.OperationsBasic

/-!
# Added edges along an isomorphism

Section 50.4. An isomorphism of codes is read off as a renaming `vnum` of the vertex numbers and
a bijection of the edge occurrences under which every occurrence keeps its renamed ends, in
either order (`iso_of_renaming`, `renaming_of_iso`). An edge added between two vertices that are
not joined is renamed to an edge between their images, which are not joined either, and the isomorphism extends by sending
the new occurrence to the new occurrence (`addEdgeTransport`).
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The renaming of vertex numbers by a bijection of the vertices (`0` outside the range). -/
def vnum {n m : ℕ} (v : Fin n ≃ Fin m) (a : ℕ) : ℕ :=
  if ha : a < n then (v ⟨a, ha⟩).val else 0

theorem renaming_of_lt {n m : ℕ} (v : Fin n ≃ Fin m) {a : ℕ} (ha : a < n) :
    vnum v a = (v ⟨a, ha⟩).val := dite_eq_left_of_eq_true (eq_true ha)

theorem renaming_lt {n m : ℕ} (v : Fin n ≃ Fin m) {a : ℕ} (ha : a < n) : vnum v a < m := by
  rw [renaming_of_lt v ha]; exact (v _).isLt

theorem renaming_inj {n m : ℕ} (v : Fin n ≃ Fin m) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : vnum v a = vnum v b) : a = b := by
  rw [renaming_of_lt v ha, renaming_of_lt v hb] at h
  have := v.injective (Fin.ext h)
  simpa using this

/-- Renamed ends of an occurrence, in either order. -/
abbrev Renamed {n m : ℕ} (v : Fin n ≃ Fin m) (p q : ℕ × ℕ) : Prop :=
  q = (vnum v p.1, vnum v p.2) ∨ q = (vnum v p.2, vnum v p.1)

/-- **An isomorphism of codes, as a renaming.** -/
theorem iso_of_renaming (g h : GraphCode) (hg : g.Valid) (hh : h.Valid)
    (v : Fin g.vertices ≃ Fin h.vertices) (σ : Fin g.edges.length ≃ Fin h.edges.length)
    (hσ : ∀ k : Fin g.edges.length, Renamed v (g.edges[k.val]) (h.edges[(σ k).val])) :
    MultiGraph.Iso (g.toGraph hg) (h.toGraph hh) := by
  refine ⟨v, σ, fun k => ?_⟩
  have hk := (valid_iff_mem g).mp hg _ (List.getElem_mem k.isLt)
  rcases hσ k with h1 | h1
  · left
    constructor <;> refine Fin.ext ?_ <;>
      simp [GraphCode.toGraph, h1, renaming_of_lt v hk.1, renaming_of_lt v hk.2]
  · right
    constructor <;> refine Fin.ext ?_ <;>
      simp [GraphCode.toGraph, h1, renaming_of_lt v hk.1, renaming_of_lt v hk.2]

theorem renaming_of_iso (g h : GraphCode) (hg : g.Valid) (hh : h.Valid)
    (hiso : MultiGraph.Iso (g.toGraph hg) (h.toGraph hh)) :
    ∃ (v : Fin g.vertices ≃ Fin h.vertices) (σ : Fin g.edges.length ≃ Fin h.edges.length),
      ∀ k : Fin g.edges.length, Renamed v (g.edges[k.val]) (h.edges[(σ k).val]) := by
  obtain ⟨v, σ, he⟩ := hiso
  refine ⟨v, σ, fun k => ?_⟩
  have hk := (valid_iff_mem g).mp hg _ (List.getElem_mem k.isLt)
  rcases he k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    simp only [GraphCode.toGraph, Fin.ext_iff, List.get_eq_getElem] at h1 h2
    rw [renaming_of_lt v hk.1, renaming_of_lt v hk.2, ← h1, ← h2]
  · right
    simp only [GraphCode.toGraph, Fin.ext_iff, List.get_eq_getElem] at h1 h2
    rw [renaming_of_lt v hk.1, renaming_of_lt v hk.2, ← h1, ← h2]

/-- The occurrences of two codes with one added edge each, matched along a matching of the old
ones: the added occurrence goes to the added occurrence. -/
def addEdgeEquiv (g h : GraphCode) (u w u' w' : ℕ) (σ : Fin g.edges.length ≃ Fin h.edges.length) :
    Fin (addEdge g u w).edges.length ≃ Fin (addEdge h u' w').edges.length where
  toFun k := if hk : k.val < g.edges.length then ⟨(σ ⟨k.val, hk⟩).val, by simp [addEdge]⟩
    else ⟨h.edges.length, by simp [addEdge]⟩
  invFun k := if hk : k.val < h.edges.length then
      ⟨(σ.symm ⟨k.val, hk⟩).val, by simp [addEdge]⟩
    else ⟨g.edges.length, by simp [addEdge]⟩
  left_inv k := by
    by_cases hk : k.val < g.edges.length
    · simp [hk]
    · have := k.isLt
      simp only [addEdge, List.length_append, List.length_singleton] at this
      apply Fin.ext
      simp [hk]
      omega
  right_inv k := by
    by_cases hk : k.val < h.edges.length
    · simp [hk]
    · have := k.isLt
      simp only [addEdge, List.length_append, List.length_singleton] at this
      apply Fin.ext
      simp [hk]
      omega

theorem addEdgeEquiv_old (g h : GraphCode) (u w u' w' : ℕ)
    (σ : Fin g.edges.length ≃ Fin h.edges.length) (k : Fin (addEdge g u w).edges.length)
    (hk : k.val < g.edges.length) :
    (addEdgeEquiv g h u w u' w' σ k).val = (σ ⟨k.val, hk⟩).val := by
  simp [addEdgeEquiv, hk]

theorem addEdgeEquiv_new (g h : GraphCode) (u w u' w' : ℕ)
    (σ : Fin g.edges.length ≃ Fin h.edges.length) (k : Fin (addEdge g u w).edges.length)
    (hk : ¬ k.val < g.edges.length) :
    (addEdgeEquiv g h u w u' w' σ k).val = h.edges.length := by
  simp [addEdgeEquiv, hk]

/-- **Added edges along an isomorphism** (Section 50.4). -/
theorem addEdgeTransport : AddEdgeTransportStatement := by
  intro g h u w ⟨hg, hh, hiso⟩ hu hw huw hnot
  obtain ⟨v, σ, hσ⟩ := renaming_of_iso g h hg hh hiso
  have hgm := (valid_iff_mem g).mp hg
  set a := vnum v u
  set b := vnum v w
  have hab : a ≠ b := fun e => huw (renaming_inj v hu hw e)
  have ha := renaming_lt v hu
  have hb := renaming_lt v hw
  refine ⟨min a b, max a b, by omega, by omega, ?_, ?_⟩
  · rintro (hp | hp) <;>
    · obtain ⟨k', hk', hkp⟩ := List.mem_iff_getElem.mp hp
      let k := σ.symm ⟨k', hk'⟩
      have hr := hσ k
      simp only [k, Equiv.apply_symm_apply] at hr
      rw [hkp] at hr
      have hm := hgm _ (List.getElem_mem k.isLt)
      apply hnot
      have hmem : g.edges[k.val] ∈ g.edges := List.getElem_mem _
      set q := g.edges[k.val]
      have hset : (vnum v q.1 = a ∧ vnum v q.2 = b) ∨
          (vnum v q.1 = b ∧ vnum v q.2 = a) := by
        unfold Renamed at hr
        rcases hr with hr | hr <;> simp only [Prod.mk.injEq] at hr <;> omega
      rcases hset with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left
        rw [show (u, w) = q from
          Prod.ext (renaming_inj v hu hm.1 e1.symm) (renaming_inj v hw hm.2 e2.symm)]
        exact hmem
      · right
        rw [show (w, u) = q from
          Prod.ext (renaming_inj v hw hm.1 e1.symm) (renaming_inj v hu hm.2 e2.symm)]
        exact hmem
  · have hg' : (addEdge g u w).Valid := by
      rw [valid_iff_mem]
      intro p hp
      simp only [addEdge, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hgm p hp
      · exact ⟨hu, hw⟩
    have hh' : (addEdge h (min a b) (max a b)).Valid := by
      rw [valid_iff_mem]
      intro p hp
      simp only [addEdge, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact (valid_iff_mem h).mp hh p hp
      · exact ⟨by simp only [addEdge]; omega, by simp only [addEdge]; omega⟩
    refine ⟨hg', hh', iso_of_renaming _ _ hg' hh' v
      (addEdgeEquiv g h u w (min a b) (max a b) σ) fun k => ?_⟩
    by_cases hk : k.val < g.edges.length
    · have hσk := hσ ⟨k.val, hk⟩
      have hk' := (σ ⟨k.val, hk⟩).isLt
      have e := addEdgeEquiv_old g h u w (min a b) (max a b) σ k hk
      simp only [e]
      simp only [addEdge, List.getElem_append_left hk, List.getElem_append_left hk']
      exact hσk
    · have hk2 : k.val = g.edges.length := by
        have := k.isLt
        simp only [addEdge, List.length_append, List.length_singleton] at this
        omega
      have e := addEdgeEquiv_new g h u w (min a b) (max a b) σ k hk
      simp only [e]
      simp only [addEdge, hk2, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_singleton]
      rcases Nat.lt_or_ge a b with hlt | hge
      · left; simp [min_eq_left hlt.le, max_eq_right hlt.le, a, b]
      · right; simp [min_eq_right hge, max_eq_left hge, a, b]

end SymPlGH.Paper.Census
