module

public import SymPlGH.Paper.Census.IsoCode
public import SymPlGH.Paper.Census.IsoCheck
public import SymPlGH.Paper.Census.AddEdgeTransport
public import SymPlGH.Paper.Census.OperationsBasic

/-!
# One step of an enumeration, along the certificates

* `exists_iso_of_step`: if every operation on every representative of the previous level has a
  correct certificate, then an operation on a code isomorphic to a representative gives a code
  isomorphic to a representative of this level.
* `exists_iso_of_simpleStep`: the same for an edge added between two vertices that are not
  joined, in the enumeration of simple graphs.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem isoCode_refl (g : GraphCode) (hg : g.Valid) : IsoCode g g :=
  ⟨hg, hg, Equiv.refl _, Equiv.refl _, fun _ => .inl ⟨rfl, rfl⟩⟩

theorem IsoCode.symm' {g h : GraphCode} (hc : IsoCode g h) : IsoCode h g :=
  isoCodeEquivalence.1 g h hc

theorem IsoCode.trans' {g h k : GraphCode} (h₁ : IsoCode g h) (h₂ : IsoCode h k) : IsoCode g k :=
  isoCodeEquivalence.2 g h k h₁ h₂

theorem getD_mem_of_lt {α : Type} {l : List α} {i : ℕ} (d : α) (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem exists_index_of_mem {α : Type} {l : List α} {x : α} (d : α) (hx : x ∈ l) :
    ∃ i < l.length, l.getD i d = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]⟩

/-- The pairs `u < w` of vertices with `(u, w)` not an edge occurrence, in increasing order. -/
def nonEdgesOf (g : GraphCode) : List (ℕ × ℕ) :=
  (List.range g.vertices).flatMap fun u => (List.range g.vertices).filterMap fun w =>
    if u < w ∧ (u, w) ∉ g.edges then some (u, w) else none

theorem mem_nonEdgesOf (g : GraphCode) (u w : ℕ) :
    (u, w) ∈ nonEdgesOf g ↔ u < w ∧ w < g.vertices ∧ (u, w) ∉ g.edges := by
  unfold nonEdgesOf
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, ⟨hab, hn⟩, rfl, rfl⟩
    exact ⟨hab, hb, hn⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨u, by omega, w, h2, ⟨h1, h3⟩, rfl, rfl⟩

/-- **One step of the enumeration of multigraphs.** -/
theorem exists_iso_of_step (prev cur : List GraphCode) (steps : List StepCert)
    (hvalid : ∀ h ∈ cur, h.Valid)
    (hcheck : steps.all (StepCert.check prev cur) = true)
    (hcover : steps.map (fun c => (c.src, c.op)) =
      (List.range prev.length).flatMap (fun s => (opsOf (prev.getD s ⟨0, []⟩)).map (s, ·)))
    {g R : GraphCode} (hR : R ∈ prev) (hiso : IsoCode g R) {o : Op} (hfit : o.Fits g) :
    ∃ h ∈ cur, IsoCode (apply g o) h := by
  obtain ⟨o', hfit', hiso'⟩ := isoTransport g R o hiso hfit
  obtain ⟨s, hs, rfl⟩ := exists_index_of_mem ⟨0, []⟩ hR
  have hmem : (s, o') ∈ steps.map (fun c => (c.src, c.op)) := by
    rw [hcover, List.mem_flatMap]
    exact ⟨s, List.mem_range.mpr hs, List.mem_map.mpr ⟨o', (mem_opsOf_iff _ _).mpr hfit', rfl⟩⟩
  obtain ⟨c, hc, hco⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at hco
  obtain ⟨rfl, rfl⟩ := hco
  have hch := (List.all_eq_true.mp hcheck) c hc
  unfold StepCert.check at hch
  rw [List.getElem?_eq_getElem hs] at hch
  cases hd : cur[c.dst]? with
  | none => rw [hd] at hch; exact absurd hch (by simp)
  | some h =>
    rw [hd] at hch
    have hmh : h ∈ cur := List.mem_of_getElem? hd
    rw [← List.getD_eq_getElem _ ⟨0, []⟩ hs] at hch
    exact ⟨h, hmh, hiso'.trans' ⟨hiso'.2.1, hvalid h hmh,
      isoCheckSound _ h c.perm hiso'.2.1 (hvalid h hmh) hch⟩⟩

/-- **One step of the enumeration of simple graphs.** -/
theorem exists_iso_of_simpleStep (prev cur : List GraphCode) (steps : List SimpleStepCert)
    (hvalid : ∀ h ∈ cur, h.Valid)
    (hcheck : steps.all (SimpleStepCert.check prev cur) = true)
    (hcover : steps.map (fun c => (c.src, c.u, c.w)) =
      (List.range prev.length).flatMap (fun s =>
        (nonEdgesOf (prev.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)))
    {g R : GraphCode} (hR : R ∈ prev) (hiso : IsoCode g R) {u w : ℕ} (hu : u < g.vertices)
    (hw : w < g.vertices) (huw : u ≠ w) (hj : ¬ Joined g u w) :
    ∃ h ∈ cur, IsoCode (addEdge g u w) h := by
  obtain ⟨u', w', hlt, hw', hj', hiso'⟩ := addEdgeTransport g R u w hiso hu hw huw hj
  obtain ⟨s, hs, rfl⟩ := exists_index_of_mem ⟨0, []⟩ hR
  have hmem : (s, u', w') ∈ steps.map (fun c => (c.src, c.u, c.w)) := by
    rw [hcover, List.mem_flatMap]
    refine ⟨s, List.mem_range.mpr hs, List.mem_map.mpr ⟨(u', w'), ?_, rfl⟩⟩
    exact (mem_nonEdgesOf _ _ _).mpr ⟨hlt, hw', fun h => hj' (.inl h)⟩
  obtain ⟨c, hc, hco⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at hco
  obtain ⟨rfl, rfl, rfl⟩ := hco
  have hch := (List.all_eq_true.mp hcheck) c hc
  unfold SimpleStepCert.check at hch
  rw [List.getElem?_eq_getElem hs] at hch
  cases hd : cur[c.dst]? with
  | none => rw [hd] at hch; exact absurd hch (by simp)
  | some h =>
    rw [hd] at hch
    have hmh : h ∈ cur := List.mem_of_getElem? hd
    rw [← List.getD_eq_getElem _ ⟨0, []⟩ hs] at hch
    exact ⟨h, hmh, hiso'.trans' ⟨hiso'.2.1, hvalid h hmh,
      isoCheckSound _ h c.perm hiso'.2.1 (hvalid h hmh) hch⟩⟩

end SymPlGH.Paper.Census
