module

public import SymPlGH.Decision.Run.Support
public import SymPlGH.Problem.SupportEntrance

/-!
# The support plan computes the support components

Lemma 45.3: on a zero pattern that agrees
with a symmetric matrix `M`, the computed nearness is reachability in the
loopless support graph `colorSupport M` once it is transitive
(`reachable_iff_nearB`); if it is not transitive, some support component
has no basic shape (`exists_nonbasic_of_transB_false`), since in a basic
component any two colours are equal, adjacent, or have a common neighbour.
Every component has a least colour, which is a representative
(`exists_rep`). The class of a representative is the list of colours of its
component (`mem_compOf`), and its classification is read off
(`classify_none`, `classify_omit`, `classify_ordinary`, `classify_sorted`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open PlanarHom.RootedRestriction SymPlGH.GHStatement

variable {K : Type} [Field K] {q : ℕ} (M : Fin q → Fin q → K) (hs : ∀ i j, M i j = M j i)
  {Z : List (List Bool)} (hlen : Z.length = q) (hz : ∀ a b : Fin q, zget Z a b = true ↔ M a b = 0)

/-- The loopless support graph. -/
abbrev graph : SimpleGraph (Fin q) := colorSupport (M : Matrix (Fin q) (Fin q) K) hs

include hz in
/-- The adjacency check holds exactly when the colours are adjacent in the support graph. -/
theorem adjB_iff (a b : Fin q) : adjB Z a b = true ↔ (graph M hs).Adj a b := by
  simp only [adjB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, graph,
    colorSupport]
  rw [Fin.val_eq_val, ← Bool.not_eq_true, hz]

include hz hlen in
/-- Near colours are reachable in the support graph. -/
theorem reachable_of_nearB {a b : Fin q} (h : nearB Z a b = true) : (graph M hs).Reachable a b := by
  simp only [nearB, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨k, hk, h1, h2⟩
  · rw [Fin.val_eq_val] at h; subst h; rfl
  · exact ((adjB_iff M hs hz a b).1 h).reachable
  · rw [hlen] at hk
    exact ((adjB_iff M hs hz a ⟨k, hk⟩).1 h1).reachable.trans
      ((adjB_iff M hs hz ⟨k, hk⟩ b).1 h2).reachable

/-- Every colour is near itself. -/
theorem nearB_refl (a : ℕ) : nearB Z a a = true := by simp [nearB]

include hz in
/-- Adjacent colours are near. -/
theorem nearB_of_adj {a b : Fin q} (h : (graph M hs).Adj a b) : nearB Z a b = true := by
  simp [nearB, (adjB_iff M hs hz a b).2 h]

include hz hlen in
/-- Colours with a common neighbour are near. -/
theorem nearB_of_common {a b m : Fin q} (h1 : (graph M hs).Adj a m) (h2 : (graph M hs).Adj m b) :
    nearB Z a b = true := by
  simp only [nearB, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact Or.inr ⟨m, hlen ▸ m.isLt, (adjB_iff M hs hz a m).2 h1, (adjB_iff M hs hz m b).2 h2⟩

/-- The transitivity check holds exactly when nearness is transitive. -/
theorem transB_iff : transB Z = true ↔ ∀ i < Z.length, ∀ j < Z.length, ∀ k < Z.length,
    nearB Z i j = true → nearB Z j k = true → nearB Z i k = true := by
  simp only [transB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  constructor
  · intro h i hi j hj k hk h1 h2
    rcases h i hi j hj k hk with (h' | h') | h'
    · rw [h1] at h'; cases h'
    · rw [h2] at h'; cases h'
    · exact h'
  · intro h i hi j hj k hk
    by_cases h1 : nearB Z i j = true
    · by_cases h2 : nearB Z j k = true
      · exact Or.inr (h i hi j hj k hk h1 h2)
      · exact Or.inl (Or.inr (by simpa using h2))
    · exact Or.inl (Or.inl (by simpa using h1))

include hz hlen in
/-- With transitive nearness, nearness is reachability. -/
theorem reachable_iff_nearB (ht : transB Z = true) (a b : Fin q) :
    (graph M hs).Reachable a b ↔ nearB Z a b = true := by
  refine ⟨fun h => ?_, reachable_of_nearB M hs hlen hz⟩
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact nearB_refl _
  | @cons u v w hadj _ ih =>
    exact (transB_iff.1 ht) u (hlen ▸ u.isLt) v (hlen ▸ v.isLt) w (hlen ▸ w.isLt)
      (nearB_of_adj M hs hz hadj) ih

/-- The restriction of `M` to a component. -/
def restrictComp (c : (graph M hs).ConnectedComponent) : c.supp → c.supp → K :=
  fun i j => M i.val j.val

include hz hlen in
/-- In a basic component any two colours are near. -/
theorem nearB_of_basic (c : (graph M hs).ConnectedComponent)
    (basic : BasicSupportShape (restrictComp M hs c)) (a b : Fin q) (ha : a ∈ c.supp)
    (hb : b ∈ c.supp) : nearB Z a b = true := by
  by_cases hab : a = b
  · subst hab; exact nearB_refl _
  rcases basic with ⟨_, nz⟩ | ⟨side, onto, hside⟩ | ⟨_, sub, _⟩
  · exact nearB_of_adj M hs hz ⟨hab, nz ⟨a, ha⟩ ⟨b, hb⟩⟩
  · by_cases same : side ⟨a, ha⟩ = side ⟨b, hb⟩
    · obtain ⟨⟨m, hm⟩, hmside⟩ := onto (!side ⟨a, ha⟩)
      have h1 : side ⟨a, ha⟩ ≠ side ⟨m, hm⟩ := by rw [hmside]; cases side ⟨a, ha⟩ <;> simp
      have h2 : side ⟨m, hm⟩ ≠ side ⟨b, hb⟩ := by rw [← same]; exact fun h => h1 h.symm
      refine nearB_of_common M hs hlen hz (m := m) ⟨fun e => h1 (by subst e; rfl), ?_⟩
        ⟨fun e => h2 (by subst e; rfl), ?_⟩
      · exact fun h0 => h1 ((hside ⟨a, ha⟩ ⟨m, hm⟩).1 h0)
      · exact fun h0 => h2 ((hside ⟨m, hm⟩ ⟨b, hb⟩).1 h0)
    · exact nearB_of_adj M hs hz ⟨hab, fun h0 => same ((hside ⟨a, ha⟩ ⟨b, hb⟩).1 h0)⟩
  · exact absurd (congrArg Subtype.val (sub.elim ⟨a, ha⟩ ⟨b, hb⟩)) hab

include hz hlen in
/-- If nearness is not transitive, some component is not basic. -/
theorem exists_nonbasic_of_transB_false (ht : transB Z = false) :
    ∃ c : (graph M hs).ConnectedComponent, ¬ BasicSupportShape (restrictComp M hs c) := by
  have : ¬ transB Z = true := by rw [ht]; simp
  rw [transB_iff] at this
  push Not at this
  obtain ⟨i, hi, j, hj, k, hk, h1, h2, h3⟩ := this
  rw [hlen] at hi hj hk
  refine ⟨(graph M hs).connectedComponentMk ⟨i, hi⟩, fun basic => ?_⟩
  have rj : (graph M hs).Reachable ⟨i, hi⟩ ⟨j, hj⟩ := reachable_of_nearB M hs hlen hz h1
  have rk : (graph M hs).Reachable ⟨i, hi⟩ ⟨k, hk⟩ :=
    rj.trans (reachable_of_nearB M hs hlen hz (a := ⟨j, hj⟩) (b := ⟨k, hk⟩) h2)
  have := nearB_of_basic M hs hlen hz _ basic ⟨i, hi⟩ ⟨k, hk⟩ rfl
    (SimpleGraph.ConnectedComponent.eq.2 rk.symm)
  exact h3 this

include hz hlen in
/-- The class of `a` lists the colours of its component. -/
theorem mem_compOf (ht : transB Z = true) (a : Fin q) (j : ℕ) :
    j ∈ compOf Z a ↔ ∃ h : j < q, (⟨j, h⟩ : Fin q) ∈ ((graph M hs).connectedComponentMk a).supp := by
  simp only [compOf, List.mem_filter, List.mem_range, hlen,
    SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  constructor
  · rintro ⟨hj, hn⟩
    exact ⟨hj, ((reachable_iff_nearB M hs hlen hz ht a ⟨j, hj⟩).2 hn).symm⟩
  · rintro ⟨hj, hr⟩
    exact ⟨hj, (reachable_iff_nearB M hs hlen hz ht a ⟨j, hj⟩).1 hr.symm⟩

/-- A colour is a representative exactly when no earlier colour is near it. -/
theorem isRep_iff (i : ℕ) : isRep Z i = true ↔ ∀ j < i, nearB Z j i = false := by
  simp [isRep, List.all_eq_true]

include hz hlen in
/-- Every component has a representative: its least colour. -/
theorem exists_rep (c : (graph M hs).ConnectedComponent) :
    ∃ i : Fin q, isRep Z i = true ∧ (graph M hs).connectedComponentMk i = c := by
  classical
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    let S := Finset.univ.filter fun w => (graph M hs).connectedComponentMk w =
      (graph M hs).connectedComponentMk v
    have hS : S.Nonempty := ⟨v, by simp [S]⟩
    have hmin := S.min'_mem hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmin
    refine ⟨S.min' hS, (isRep_iff _).2 fun j hj => ?_, hmin⟩
    by_contra hn
    have hjq : j < q := lt_trans hj (S.min' hS).isLt
    have hr := reachable_of_nearB M hs hlen hz (a := ⟨j, hjq⟩) (b := S.min' hS) (by simpa using hn)
    have hmem : (⟨j, hjq⟩ : Fin q) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hmin]
      exact SimpleGraph.ConnectedComponent.eq.2 hr
    exact absurd (S.min'_le _ hmem) (not_le.2 hj)

/-- The component of a vertex has no duplicates. -/
theorem compOf_nodup (a : ℕ) : (compOf Z a).Nodup := (List.nodup_range).filter _

/-- Every vertex in range lies in its component. -/
theorem self_mem_compOf {a : ℕ} (ha : a < Z.length) : a ∈ compOf Z a := by
  simp [compOf, ha, nearB_refl]

/-- Every member of a component is a vertex in range. -/
theorem lt_of_mem_compOf {a j : ℕ} (h : j ∈ compOf Z a) : j < Z.length := by
  simp only [compOf, List.mem_filter, List.mem_range] at h
  exact h.1

/-! ### Classification -/

/-- A component is classified, by testing its zero pattern, as a zero block, as trivial when it has
    one vertex, as a split block along the zero pattern of the row of `a`, or as none of these. -/
theorem classify_eq (a : ℕ) : classify Z a =
    if (compOf Z a).all (fun u => (compOf Z a).all fun v => !zget Z u v) then
      some (some (true, compOf Z a, compOf Z a))
    else if (compOf Z a).length = 1 then some none
    else if ((compOf Z a).filter fun j => !zget Z a j) ≠ [] ∧
        (compOf Z a).all (fun u => (compOf Z a).all fun v =>
          zget Z u v == (zget Z a u == zget Z a v)) then
      some (some (false, (compOf Z a).filter (fun j => zget Z a j),
        (compOf Z a).filter fun j => !zget Z a j))
    else none := by
  unfold classify
  by_cases h1 : (compOf Z a).all (fun u => (compOf Z a).all fun v => !zget Z u v) = true
  · rw [h1]; simp
  · rw [Bool.not_eq_true] at h1
    rw [h1]
    by_cases h2 : (compOf Z a).length = 1
    · simp [h2]
    · simp only [h2, decide_false, Bool.cond_false, ite_false]
      simp [List.length_eq_zero_iff]

include hz hlen in
/-- A rejected class is a nonbasic component. -/
theorem classify_none (ht : transB Z = true) (a : Fin q) (h : classify Z a = none) :
    ¬ BasicSupportShape (restrictComp M hs ((graph M hs).connectedComponentMk a)) := by
  classical
  set c := (graph M hs).connectedComponentMk a
  have memC : ∀ j, j ∈ compOf Z a ↔ ∃ h : j < q, (⟨j, h⟩ : Fin q) ∈ c.supp :=
    mem_compOf M hs hlen hz ht a
  have toFin : ∀ u ∈ compOf Z a, ∃ w : Fin q, w ∈ c.supp ∧ (w : ℕ) = u := fun u hu => by
    obtain ⟨hu', hm⟩ := (memC u).1 hu; exact ⟨_, hm, rfl⟩
  have zf : ∀ (u v : Fin q), zget Z u v = true ↔ M u v = 0 := hz
  rw [classify_eq] at h
  intro basic
  rcases basic with ⟨_, nz⟩ | ⟨side, onto, hside⟩ | ⟨_, sub, _⟩
  · rw [ite_eq_left_iff.mpr] at h
    · cases h
    intro hn; exfalso; apply hn
    simp only [List.all_eq_true, Bool.not_eq_true']
    intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := toFin u hu
    obtain ⟨v', hv', rfl⟩ := toFin v hv
    rw [← Bool.not_eq_true, zf]
    exact nz ⟨u', hu'⟩ ⟨v', hv'⟩
  · have ha : a ∈ c.supp := rfl
    have key : ∀ (u v : Fin q) (hu : u ∈ c.supp) (hv : v ∈ c.supp),
        zget Z u v = true ↔ side ⟨u, hu⟩ = side ⟨v, hv⟩ := fun u v hu v' =>
      (zf u v).trans (hside ⟨u, hu⟩ ⟨v, v'⟩)
    obtain ⟨⟨m, hm⟩, hmside⟩ := onto (!side ⟨a, ha⟩)
    have hmne : side ⟨a, ha⟩ ≠ side ⟨m, hm⟩ := by rw [hmside]; cases side ⟨a, ha⟩ <;> simp
    split_ifs at h with h1 h2 h3
    apply h3
    refine ⟨?_, ?_⟩
    · rw [← List.length_pos_iff_ne_nil, List.length_pos_iff_exists_mem]
      refine ⟨m, List.mem_filter.2 ⟨(memC m).2 ⟨m.isLt, hm⟩, ?_⟩⟩
      rw [Bool.not_eq_true', ← Bool.not_eq_true, key a m ha hm]
      exact hmne
    · simp only [List.all_eq_true, beq_iff_eq]
      intro u hu v hv
      obtain ⟨u', hu', rfl⟩ := toFin u hu
      obtain ⟨v', hv', rfl⟩ := toFin v hv
      have e1 := key u' v' hu' hv'
      have e2 := key a u' ha hu'
      have e3 := key a v' ha hv'
      revert e1 e2 e3
      cases zget Z u' v' <;> cases zget Z a u' <;> cases zget Z a v' <;>
        cases side ⟨u', hu'⟩ <;> cases side ⟨v', hv'⟩ <;> cases side ⟨a, ha⟩ <;> simp
  · split_ifs at h with h1 h2 h3
    apply h2
    have ha : a ∈ c.supp := rfl
    have hsub : ∀ u ∈ compOf Z a, u = a := fun u hu => by
      obtain ⟨u', hu', rfl⟩ := toFin u hu
      exact congrArg Fin.val (congrArg Subtype.val (sub.elim ⟨u', hu'⟩ ⟨a, ha⟩))
    have hmem : (a : ℕ) ∈ compOf Z a := (memC a).2 ⟨a.isLt, ha⟩
    have e : compOf Z a = List.replicate (compOf Z a).length (a : ℕ) :=
      List.eq_replicate_iff.2 ⟨rfl, hsub⟩
    have hnd := compOf_nodup (Z := Z) a
    rw [e, List.nodup_replicate] at hnd
    have := List.length_pos_of_mem hmem
    omega

end SymPlGH.Decision.Run
