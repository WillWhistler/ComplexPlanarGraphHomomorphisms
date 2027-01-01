module

public import SymPlGH.Hardness.Ordinary.Chart.Grid

/-!
# The label of the saturated chart from the cube chart of one component

See Theorem 34.5: there are `h` classes of
`D(E)`, each an `s` by `m` grid of `F`- and `D(F)`-classes with `h` colours
per cell, written `(i, p, x, a)`.

`meets_of_grid`: inside one class of `O`, every `F`-class meets every
`G`-class (the `2^e` twin classes of an `F`-class lie in distinct
`G`-classes, and there are `2^e` of these). `exists_chartLabel`: with a cube
chart `φ` of the twin classes of every `F`-class, the label of
`exists_gridLabel` whose cube coordinate is `φ` on one base `F`-class of
every outer label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Core SymPlGH.TwoSorted
open scoped BigOperators
open Classical

variable {n : ℕ}

/-- **The grid**: inside a class of `O`, every `F`-class meets every
`G`-class. -/
theorem meets_of_grid {h s e : ℕ} (E F G O : Setoid (Fin n)) (hE : E = F ⊓ G)
    (hFO : F ≤ O) (hGO : G ≤ O) (wE : ClassAverageWidth E h) (wF : ClassAverageWidth F (h * 2 ^ e))
    (wG : ClassAverageWidth G (h * s)) (wO : ClassAverageWidth O (h * s * 2 ^ e)) (hh : 0 < h)
    (hs : 0 < s) {u c : Fin n} (huc : O u c) : ∃ w, F u w ∧ G c w := by
  have hEF : E ≤ F := by rw [hE]; exact inf_le_left
  have hEG : E ≤ G := by rw [hE]; exact inf_le_right
  -- the twin classes of the `F`-class of `u`
  have cE : (repsIn E F u).card = 2 ^ e := by
    have := card_repsIn_mul hEF wE wF u
    exact Nat.eq_of_mul_eq_mul_right hh (by rw [this]; ring)
  have cG : (repsIn G O c).card = 2 ^ e := by
    have := card_repsIn_mul hGO wG wO c
    have hp : 0 < h * s := Nat.mul_pos hh hs
    exact Nat.eq_of_mul_eq_mul_right hp (by rw [this]; ring)
  -- the map to `G`-classes
  have maps : ∀ w ∈ repsIn E F u, rep G w ∈ repsIn G O c := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have hv' : F u v := by simpa using hv
    have hOc : O c (rep E v) :=
      O.trans (O.symm huc) (hFO (F.trans hv' (hEF (rep_rel E v))))
    exact Finset.mem_image.mpr ⟨rep E v, by simpa using hOc, rfl⟩
  have inj : Set.InjOn (rep G) (repsIn E F u) := by
    intro w hw w' hw' hww
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hw'
    have hv1 : F u v := by simpa using hv
    have hv2 : F u v' := by simpa using hv'
    have hG : G (rep E v) (rep E v') := (rep_eq_iff G _ _).mp hww
    have hF : F (rep E v) (rep E v') :=
      F.trans (F.symm (hEF (rep_rel E v))) (F.trans (F.trans (F.symm hv1) hv2) (hEF (rep_rel E v')))
    have hEE : E (rep E v) (rep E v') := (show F ⊓ G ≤ E from hE ▸ le_rfl) ⟨hF, hG⟩
    exact rep_eq_of_rel (E.trans (rep_rel E v) (E.trans hEE (E.symm (rep_rel E v'))))
  have himage : (repsIn E F u).image (rep G) = repsIn G O c := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
      exact maps w hw
    · rw [Finset.card_image_of_injOn inj, cE, cG]
  have hc : rep G c ∈ (repsIn E F u).image (rep G) := by
    rw [himage]; exact rep_mem_repsIn G O c
  obtain ⟨w, hw, hwc⟩ := Finset.mem_image.mp hc
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  have hv1 : F u v := by simpa using hv
  refine ⟨rep E v, F.trans hv1 (hEF (rep_rel E v)), ?_⟩
  exact G.symm ((rep_eq_iff G _ _).mp hwc)

/-- **The label of the chart** (Theorem 34.5): the label of `exists_gridLabel`
whose cube coordinate is the chart `φ` on a base `F`-class of every outer
label. -/
theorem exists_chartLabel {h s e : ℕ} (E F G O : Setoid (Fin n)) (hE : E = F ⊓ G)
    (hFO : F ≤ O) (hGO : G ≤ O) (wE : ClassAverageWidth E h) (wF : ClassAverageWidth F (h * 2 ^ e))
    (wG : ClassAverageWidth G (h * s)) (wO : ClassAverageWidth O (h * s * 2 ^ e))
    (hn : n = h * h * s * 2 ^ e) (hh : 0 < h) (hs : 0 < s) (φ : Fin n → Cube e)
    (twin : ∀ u v, F u v → (E u v ↔ φ u = φ v)) :
    ∃ (label : Fin n ≃ Fin h × Fin s × Cube e × Fin h) (base : Fin h → Fin s),
      (∀ c d, (O c d ↔ (label c).1 = (label d).1) ∧
        (F c d ↔ (label c).1 = (label d).1 ∧ (label c).2.1 = (label d).2.1) ∧
        (G c d ↔ (label c).1 = (label d).1 ∧ (label c).2.2.1 = (label d).2.2.1) ∧
        (E c d ↔ (label c).1 = (label d).1 ∧ (label c).2.1 = (label d).2.1 ∧
          (label c).2.2.1 = (label d).2.2.1)) ∧
      ∀ w, (label w).2.1 = base (label w).1 → (label w).2.2.1 = φ w := by
  have hEF : E ≤ F := by rw [hE]; exact inf_le_left
  have hEG : E ≤ G := by rw [hE]; exact inf_le_right
  have hmeet : ∀ c, ∃ w, F (rep O c) w ∧ G c w := fun c =>
    meets_of_grid E F G O hE hFO hGO wE wF wG wO hh hs (O.symm (rep_rel O c))
  choose w hwF hwG using hmeet
  let chart : Fin n → Cube e := fun c => φ (w c)
  have hEmk : ∀ a b, F a b → G a b → E a b := fun a b hF hG =>
    (show F ⊓ G ≤ E from hE ▸ le_rfl) ⟨hF, hG⟩
  have chart_G : ∀ c d, G c d → chart c = chart d := by
    intro c d hcd
    have hr : rep O c = rep O d := rep_eq_of_rel (hGO hcd)
    have hF : F (w c) (w d) := F.trans (F.symm (hwF c)) (hr ▸ hwF d)
    have hG : G (w c) (w d) := G.trans (G.symm (hwG c)) (G.trans hcd (hwG d))
    exact (twin _ _ hF).mp (hEmk _ _ hF hG)
  have chart_inj : ∀ c d, O c d → chart c = chart d → G c d := by
    intro c d hcd hch
    have hr : rep O c = rep O d := rep_eq_of_rel hcd
    have hF : F (w c) (w d) := F.trans (F.symm (hwF c)) (hr ▸ hwF d)
    have hEw := (twin _ _ hF).mpr hch
    exact G.trans (hwG c) (G.trans (hEG hEw) (G.symm (hwG d)))
  have chart_base : ∀ c, F (rep O c) c → chart c = φ c := by
    intro c hc
    have hF : F (w c) c := F.trans (F.symm (hwF c)) hc
    exact (twin _ _ hF).mp (hEmk _ _ hF (G.symm (hwG c)))
  obtain ⟨label, hlab⟩ := exists_gridLabel E F G O hE hFO hGO wE wF wO hn hh hs chart chart_G
    chart_inj
  let base : Fin h → Fin s := fun i => (label (rep O (label.symm (i, ⟨0, hs⟩, 0, ⟨0, hh⟩)))).2.1
  refine ⟨label, base, fun c d => ⟨(hlab c d).1, (hlab c d).2.1, (hlab c d).2.2.1,
    (hlab c d).2.2.2.1⟩, fun c hc => ?_⟩
  set c₀ := label.symm ((label c).1, ⟨0, hs⟩, 0, ⟨0, hh⟩)
  have hO : O c c₀ := (hlab c c₀).1.mpr (by simp [c₀])
  have hr : rep O c = rep O c₀ := rep_eq_of_rel hO
  have hOr : O c (rep O c) := rep_rel O c
  have hFr : F (rep O c) c := by
    apply (hlab _ _).2.1.mpr
    refine ⟨((hlab _ _).1.mp (O.symm hOr)), ?_⟩
    rw [hc]
    simp only [base]
    rw [(hlab c (rep O c)).1.mp hOr]
    have hx : O (label.symm ((label (rep O c)).1, ⟨0, hs⟩, 0, ⟨0, hh⟩)) (rep O c) :=
      (hlab _ _).1.mpr (by simp)
    rw [rep_eq_of_rel hx, rep_eq_of_rel (O.symm hOr)]
  rw [(hlab c c).2.2.2.2, chart_base c hFr]

end SymPlGH.Hardness.Ordinary.Chart
