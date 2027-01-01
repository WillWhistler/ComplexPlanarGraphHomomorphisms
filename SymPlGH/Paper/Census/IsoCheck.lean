module

public import SymPlGH.Paper.Census.Interfaces

/-!
# The isomorphism check by a vertex map is sound

Section 50.4. If `isoCheck g h p` holds, the list `p` is a bijection of the vertices, and the
sorted, normalised edge lists agree after renaming; the agreement of the sorted lists gives a
bijection of the edge occurrences that keeps the unordered ends.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

/-- Two lists that are permutations of each other: a bijection of the positions keeping the
entries. -/
theorem exists_equiv_of_perm {α : Type} [DecidableEq α] {l l' : List α} (hp : l.Perm l') :
    ∃ e : Fin l.length ≃ Fin l'.length, ∀ i, l'[e i] = l[i] := by
  have hcard : ∀ (m : List α) (c : α), Fintype.card {i : Fin m.length // m[i] = c} = m.count c := by
    intro m c
    have hm : (Finset.univ : Finset (Fin m.length)).val.map (fun i => m[i]) = (m : Multiset α) := by
      rw [Fin.univ_val_map]
      congr 1
      exact List.ofFn_getElem
    rw [Fintype.card_subtype, ← Multiset.coe_count, ← hm, Multiset.count_map, Finset.card_def,
      Finset.filter_val]
    exact congrArg Multiset.card (Multiset.filter_congr fun i _ => eq_comm)
  let fib : ∀ c, {i : Fin l.length // l[i] = c} ≃ {j : Fin l'.length // l'[j] = c} :=
    fun c => Fintype.equivOfCardEq (by rw [hcard, hcard, hp.count_eq])
  exact ⟨Equiv.ofFiberEquiv fib, fun i => Equiv.ofFiberEquiv_map fib i⟩

theorem normal_pair_eq {a b c d : ℕ} (h : (min a b, max a b) = (min c d, max c d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [Prod.mk.injEq] at h
  omega

/-- **The isomorphism check is sound.** -/
theorem isoCheck_sound (g h : GraphCode) (p : List ℕ) (hg : g.Valid) (hh : h.Valid)
    (hc : isoCheck g h p = true) : MultiGraph.Iso (g.toGraph hg) (h.toGraph hh) := by
  simp only [isoCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hv, hl⟩, hall⟩, hnd⟩, hne⟩ := hc
  -- the vertex bijection
  have hlt : ∀ x : Fin g.vertices, p.getD x 0 < h.vertices := by
    intro x
    have hx : (x : ℕ) < p.length := by rw [hl]; exact x.2
    rw [List.getD_eq_getElem _ _ hx]
    exact hall _ (List.getElem_mem hx)
  let f : Fin g.vertices → Fin h.vertices := fun x => ⟨p.getD x 0, hlt x⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hx : (x : ℕ) < p.length := by rw [hl]; exact x.2
    have hy : (y : ℕ) < p.length := by rw [hl]; exact y.2
    simp only [f, Fin.mk.injEq, List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy] at hxy
    exact Fin.ext ((hnd.getElem_inj_iff).mp hxy)
  have hfb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp [hv]⟩
  let v : Fin g.vertices ≃ Fin h.vertices := Equiv.ofBijective f hfb
  -- the edge bijection
  let nrm : ℕ × ℕ → ℕ × ℕ := fun q => (min q.1 q.2, max q.1 q.2)
  let L1 := (g.edges.map fun q => (p.getD q.1 0, p.getD q.2 0)).map nrm
  let L2 := h.edges.map nrm
  have hperm : L1.Perm L2 := by
    have h1 := List.perm_insertionSort (fun a b : ℕ × ℕ => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) L1
    have h2 := List.perm_insertionSort (fun a b : ℕ × ℕ => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) L2
    have : List.insertionSort (fun a b : ℕ × ℕ => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) L1 =
        List.insertionSort (fun a b : ℕ × ℕ => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) L2 := hne
    exact h1.symm.trans (this ▸ h2)
  obtain ⟨e₀, he₀⟩ := exists_equiv_of_perm hperm
  have hL1 : L1.length = g.edges.length := by simp [L1]
  have hL2 : L2.length = h.edges.length := by simp [L2]
  let e : Fin g.edges.length ≃ Fin h.edges.length :=
    (finCongr hL1.symm).trans (e₀.trans (finCongr hL2))
  refine ⟨v, e, fun x => ?_⟩
  have hx : (min (h.edges[(e x : ℕ)]).1 (h.edges[(e x : ℕ)]).2,
      max (h.edges[(e x : ℕ)]).1 (h.edges[(e x : ℕ)]).2) =
      (min (p.getD (g.edges[(x : ℕ)]).1 0) (p.getD (g.edges[(x : ℕ)]).2 0),
        max (p.getD (g.edges[(x : ℕ)]).1 0) (p.getD (g.edges[(x : ℕ)]).2 0)) := by
    have := he₀ (finCongr hL1.symm x)
    simpa [L1, L2, nrm, e] using this
  have key := normal_pair_eq hx
  simp only [GraphCode.toGraph, v, Equiv.ofBijective_apply, f, Fin.ext_iff, List.get_eq_getElem]
  exact key

theorem isoCheckSound : IsoCheckSoundStatement :=
  fun g h p hg hh hc => isoCheck_sound g h p hg hh hc

end SymPlGH.Paper.Census
