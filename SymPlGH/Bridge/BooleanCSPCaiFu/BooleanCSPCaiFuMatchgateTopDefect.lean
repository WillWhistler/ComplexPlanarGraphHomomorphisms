module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateAdjacentTrace
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePivotPfaffian

/-!
# The top coefficient in Cai–Fu's matchgate arity reduction

The normalized pair data gives a matchgate reference. If all zero
pins obey the identities, restricting to a port word with one absent
coordinate forces equality with that reference. A remaining top
coefficient discrepancy survives one of the two adjacent traces.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Algorithm.Pfaffian
open scoped symmDiff

variable {V W K : Type} [LinearOrder V] [LinearOrder W] [Field K] [CharZero K]

private theorem vacuum_toggle_pair {X : Type} [DecidableEq X] (i j : X) (distinct : i ≠ j) :
    ((∅ : Finset X) ∆ {i}) ∆ {j} = {i, j} := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · tauto
  · rintro (rfl | rfl)
    · simp [distinct]
    · simp [distinct.symm]

omit [CharZero K] in
/-- Two tables agree at any proper support if they agree on the vacuum
and two-port coefficients and their zero pins satisfy the identities. -/
theorem caiFuMatchgate_eq_proper_of_zeroPins {n : ℕ}
    (f g : Finset (Fin (n + 1)) → K) (vacuum : f ∅ ≠ 0) (vacuumSame : f ∅ = g ∅)
    (pairs : ∀ i j : Fin (n + 1), i ≠ j → f {i, j} = g {i, j})
    (pins : ∀ x : Fin (n + 1), CaiFuMatchgateIdentities (fun s : Finset (Fin n) =>
      f (s.map x.succAboveOrderEmb.toEmbedding)))
    (gMGI : CaiFuMatchgateIdentities g)
    (support : Finset (Fin (n + 1))) (proper : support ≠ Finset.univ) : f support = g support := by
  obtain ⟨x, absent⟩ : ∃ x : Fin (n + 1), x ∉ support := by
    by_contra! every
    exact proper (Finset.eq_univ_of_forall every)
  let port := x.succAboveOrderEmb
  let pinnedF := fun s : Finset (Fin n) => f (s.map port.toEmbedding)
  let pinnedG := fun s : Finset (Fin n) => g (s.map port.toEmbedding)
  have mgG : CaiFuMatchgateIdentities pinnedG := by
    simpa only [Finset.union_empty] using
      (gMGI.restrict port ∅ (by simp) : CaiFuMatchgateIdentities
        (fun s => g (s.map port.toEmbedding ∪ ∅)))
  have atVacuum : pinnedF ∅ = pinnedG ∅ := by simpa [pinnedF, pinnedG] using vacuumSame
  have nonzero : pinnedF ∅ ≠ 0 := by simpa [pinnedF] using vacuum
  have same := caiFuMatchgateIdentities_eq_of_pivot pinnedF pinnedG (pins x) mgG ∅ nonzero atVacuum (by
    intro i j distinct
    rw [vacuum_toggle_pair i j distinct]
    simpa [pinnedF, pinnedG] using pairs (port i) (port j) (port.injective.ne distinct))
  let selected := Finset.univ.filter fun i => port i ∈ support
  have kept : selected.map port.toEmbedding = support := by
    ext i
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, member, rfl⟩
      exact (Finset.mem_filter.mp member).2
    · intro member
      have ne : i ≠ x := fun eq => absent (eq ▸ member)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ne
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, member⟩, rfl⟩
  have agree := congrFun same selected
  simpa only [pinnedF, pinnedG, kept] using agree

/-- For a table with nonzero vacuum, its value at a pair `{i, j}` is the vacuum value times the
    Pfaffian of the vacuum skew matrix on `{i, j}`. -/
theorem caiFuMatchgate_vacuumPfaffian_pair {n : ℕ}
    (table : Finset (Fin n) → K) (vacuum : table ∅ ≠ 0)
    (i j : Fin n) (distinct : i ≠ j) :
    table {i, j} = table ∅ * pfaffianSet (caiFuMatchgateVacuumSkew table) {i, j} := by
  let M := caiFuMatchgateVacuumSkew table
  have skew := caiFuMatchgateVacuumSkew_skew table
  change table {i, j} = table ∅ * pfaffianSet M {i, j}
  rcases lt_or_gt_of_ne distinct with order | order
  · rw [pfaffianSet_pair M skew i j order]
    simp only [M, caiFuMatchgateVacuumSkew, ite_eq_left order]
    field_simp
  · rw [Finset.pair_comm i j, pfaffianSet_pair M skew j i order]
    simp only [M, caiFuMatchgateVacuumSkew, ite_eq_left order]
    field_simp

/-- The vacuum Pfaffian agrees with a nonzero-vacuum table at every
proper support once all its zero pins satisfy the matchgate identities. -/
theorem caiFuMatchgate_eq_proper_vacuumPfaffian {n : ℕ}
    (table : Finset (Fin (n + 1)) → K) (vacuum : table ∅ ≠ 0)
    (pins : ∀ x : Fin (n + 1), CaiFuMatchgateIdentities (fun s : Finset (Fin n) =>
      table (s.map x.succAboveOrderEmb.toEmbedding)))
    (support : Finset (Fin (n + 1))) (proper : support ≠ Finset.univ) :
    table support = table ∅ * pfaffianSet (caiFuMatchgateVacuumSkew table) support := by
  let M := caiFuMatchgateVacuumSkew table
  let ref := fun s => table ∅ * pfaffianSet M s
  have skew := caiFuMatchgateVacuumSkew_skew table
  apply caiFuMatchgate_eq_proper_of_zeroPins table ref vacuum _ _ pins
    ((caiFuMatchgateIdentities_pfaffianSet M skew).scale (table ∅)) support proper
  · simp [ref, pfaffianSet_empty]
  · exact caiFuMatchgate_vacuumPfaffian_pair table vacuum

/-- With at least three remaining ports, a defect supported solely
at the full word survives one of the diagonal head traces with
coefficients `[1,0,1]` and `[1,0,-1]`. -/
theorem caiFuMatchgate_topDefect_survives_headTrace_with_trigger [Fintype V] [Fintype W]
    (f g : Finset W → K) (vacuum : f ∅ ≠ 0)
    (proper : ∀ s : Finset W, s ≠ Finset.univ → f s = g s)
    (defect : f Finset.univ ≠ g Finset.univ) (gMGI : CaiFuMatchgateIdentities g)
    (port : V ↪o W) (p q : W) (order : p < q) (before : ∀ i, q < port i)
    (complete : ((Finset.univ : Finset V).map port.toEmbedding ∪ {p, q}) = Finset.univ)
    (size : 3 ≤ Fintype.card V) :
    ∃ t : K, (t = 1 ∨ t = -1) ∧
      (t = -1 → f ∅ + f {p, q} = 0) ∧ f ∅ + t * f {p, q} ≠ 0 ∧
      ¬ CaiFuMatchgateIdentities (fun s =>
        f (s.map port.toEmbedding) + t * f (s.map port.toEmbedding ∪ {p, q})) := by
  classical
  let lift (s : Finset V) := s.map port.toEmbedding
  let pair : Finset W := {p, q}
  have liftProper (s : Finset V) : lift s ≠ Finset.univ := by
    intro whole
    have member : p ∈ lift s := whole ▸ Finset.mem_univ p
    obtain ⟨j, _, eq⟩ := Finset.mem_map.mp member
    exact order.asymm (eq ▸ before j)
  have liftPairProper (s : Finset V) (less : s ≠ Finset.univ) : lift s ∪ pair ≠ Finset.univ := by
    obtain ⟨i, absent⟩ : ∃ i : V, i ∉ s := by
      by_contra! every
      exact less (Finset.eq_univ_of_forall every)
    intro whole
    have member : port i ∈ lift s ∪ pair := whole ▸ Finset.mem_univ (port i)
    rcases Finset.mem_union.mp member with inLift | inPair
    · exact absent ((Finset.mem_map' port.toEmbedding).mp inLift)
    · have h : port i = p ∨ port i = q := by simpa [pair] using inPair
      exact h.elim (order.trans (before i)).ne.symm (before i).ne.symm
  let t : K := if f ∅ + f pair = 0 then -1 else 1
  have sign : t = 1 ∨ t = -1 := by by_cases h : f ∅ + f pair = 0 <;> simp [t, h]
  have tnz : t ≠ 0 := sign.elim (fun h => h ▸ one_ne_zero) (fun h => h ▸ neg_ne_zero.mpr one_ne_zero)
  let trace (table : Finset W → K) (s : Finset V) :=
    table (lift s) + t * table (lift s ∪ pair)
  have vacuumTrace : trace f ∅ ≠ 0 := by
    change f ∅ + t * f pair ≠ 0
    by_cases zero : f ∅ + f pair = 0
    · have twice : f ∅ + (-1 : K) * f pair = 2 * f ∅ := by
        linear_combination -zero
      have negative : t = -1 := ite_eq_left zero
      rw [negative, twice]
      exact mul_ne_zero (by norm_num) vacuum
    · simp [t, zero]
  have trigger : t = -1 → f ∅ + f pair = 0 := by
    intro ht
    by_contra hnonzero
    have hpositive : t = 1 := by simp [t, hnonzero]
    have impossible : (1 : K) = -1 := hpositive.symm.trans ht
    norm_num at impossible
  refine ⟨t, sign, trigger, vacuumTrace, ?_⟩
  intro fMGI
  have gTrace := gMGI.adjacent_head_trace port p q order before t
  have agree (s : Finset V) (strict : s ≠ Finset.univ) : trace f s = trace g s := by
    unfold trace
    rw [proper _ (liftProper s), proper _ (liftPairProper s strict)]
  have same := caiFuMatchgateIdentities_eq_of_pivot (trace f) (trace g) fMGI gTrace
    ∅ vacuumTrace (agree ∅ (by
      intro whole
      have h := congrArg Finset.card whole
      simp at h
      omega)) (by
    intro i j distinct
    rw [vacuum_toggle_pair i j distinct]
    apply agree
    intro whole
    have h := congrArg Finset.card whole
    simp [distinct] at h
    omega)
  have topSame := congrFun same Finset.univ
  change f (lift Finset.univ) + t * f (lift Finset.univ ∪ pair) =
    g (lift Finset.univ) + t * g (lift Finset.univ ∪ pair) at topSame
  have all : lift Finset.univ ∪ pair = Finset.univ := complete
  rw [all, proper _ (liftProper Finset.univ)] at topSame
  exact defect (mul_left_cancel₀ tnz (add_left_cancel topSame))

end SymPlGH.Bridge
