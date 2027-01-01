module

public import SymPlGH.Hardness.Ordinary.ChartData
public import SymPlGH.Problem.HadamardUniformDualSaturation

/-!
# The grid of the saturated chart and its labels

See Theorem 34.5: `q = h² s m`, and there are
`h` classes of `D(E)`, each an `s` by `m` grid of `F`- and `D(F)`-classes with
`h` colours per cell. The colours are written `(i, p, x, a)` in
`[h] × [s] × X_m × [h]`, with `i` the class of `D(E)` (the outer label),
`(i, p)` the `F`-class, `(i, x)` the `D(F)`-class and `(i, p, x)` the
`E`-class.

`exists_gridLabel`: from uniform relations `E = F ⊓ G`, `F, G ≤ O` of widths
`h`, `h 2^e`, `h s`, `h s 2^e` on `n = h² s 2^e` colours and a cube chart of
the `G`-classes inside each `O`-class, a label of the colours with these
four relations as the coordinate equalities. Classes are enumerated by the
rank of their least colour (`rankIn`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Core SymPlGH.TwoSorted
open scoped BigOperators
open Classical

variable {n : ℕ}

/-- The least colour of the class of `c`. -/
def rep (R : Setoid (Fin n)) (c : Fin n) : Fin n :=
  (Finset.univ.filter fun d => R c d).min' ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.refl c⟩⟩

/-- Every point is related to its chosen representative. -/
theorem rep_rel (R : Setoid (Fin n)) (c : Fin n) : R c (rep R c) :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun d => R c d)
    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.refl c⟩⟩)).2

/-- Related points have the same representative. -/
theorem rep_eq_of_rel {R : Setoid (Fin n)} {c d : Fin n} (h : R c d) : rep R c = rep R d := by
  unfold rep
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hw => R.trans (R.symm h) hw, fun hw => R.trans h hw⟩

/-- Two points have the same representative exactly when they are related. -/
theorem rep_eq_iff (R : Setoid (Fin n)) (c d : Fin n) : rep R c = rep R d ↔ R c d := by
  refine ⟨fun h => ?_, rep_eq_of_rel⟩
  have h1 := rep_rel R c
  have h2 := rep_rel R d
  rw [h] at h1
  exact R.trans h1 (R.symm h2)

/-- The least colours of the `R`-classes inside the `P`-class of `c`. -/
def repsIn (R P : Setoid (Fin n)) (c : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun d => P c d).image (rep R)

/-- The rank of the `R`-class of `c` among the `R`-classes of its `P`-class. -/
def rankIn (R P : Setoid (Fin n)) (c : Fin n) : ℕ :=
  ((repsIn R P c).filter (· < rep R c)).card

/-- Points related by the coarser relation have the same representatives inside their class. -/
theorem repsIn_congr {R P : Setoid (Fin n)} {c d : Fin n} (h : P c d) : repsIn R P c = repsIn R P d := by
  unfold repsIn
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hw => P.trans (P.symm h) hw, fun hw => P.trans h hw⟩

/-- Points related by both relations have the same rank. -/
theorem rankIn_congr {R P : Setoid (Fin n)} {c d : Fin n} (hR : R c d) (hP : P c d) :
    rankIn R P c = rankIn R P d := by
  unfold rankIn
  rw [repsIn_congr hP, rep_eq_of_rel hR]

/-- The representative of a point lies among the representatives inside its coarser class. -/
theorem rep_mem_repsIn (R P : Setoid (Fin n)) (c : Fin n) : rep R c ∈ repsIn R P c :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.refl c⟩)

/-- Within a coarser class, the rank is strictly monotone in the representative. -/
theorem rankIn_lt_rankIn {R P : Setoid (Fin n)} {c d : Fin n} (hP : P c d)
    (hlt : rep R c < rep R d) : rankIn R P c < rankIn R P d := by
  unfold rankIn
  rw [repsIn_congr hP]
  apply Finset.card_lt_card
  refine ⟨fun w hw => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans hlt⟩
  · have hc : rep R c ∈ (repsIn R P d).filter (· < rep R d) := by
      simp only [Finset.mem_filter]
      exact ⟨repsIn_congr hP ▸ rep_mem_repsIn R P c, hlt⟩
    have := hsub hc
    simp at this

/-- Within a coarser class, points of equal rank are related. -/
theorem rel_of_rankIn_eq {R P : Setoid (Fin n)} {c d : Fin n} (hP : P c d)
    (h : rankIn R P c = rankIn R P d) : R c d := by
  rw [← rep_eq_iff]
  rcases lt_trichotomy (rep R c) (rep R d) with hlt | heq | hgt
  · exact absurd h (rankIn_lt_rankIn hP hlt).ne
  · exact heq
  · exact absurd h (rankIn_lt_rankIn (P.symm hP) hgt).ne'

/-- The `P`-class of `c` is the disjoint union of its `R`-classes. -/
theorem card_repsIn_mul {R P : Setoid (Fin n)} (hRP : R ≤ P) {a b : ℕ}
    (wR : ClassAverageWidth R a) (wP : ClassAverageWidth P b) (c : Fin n) :
    (repsIn R P c).card * a = b := by
  rw [← wP c]
  unfold matrixAverageClass repsIn
  rw [Finset.card_eq_sum_card_image (rep R) (Finset.univ.filter fun d => P.r c d)]
  rw [Finset.sum_congr rfl (g := fun _ => a), Finset.sum_const, smul_eq_mul]
  intro r hr
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
  rw [← wR w]
  unfold matrixAverageClass
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  rw [rep_eq_iff]
  constructor
  · rintro ⟨-, hv⟩; exact R.symm hv
  · intro hv; exact ⟨P.trans hw (hRP hv), R.symm hv⟩

/-- The rank is less than the number of representatives inside the class. -/
theorem rankIn_lt (R P : Setoid (Fin n)) (c : Fin n) : rankIn R P c < (repsIn R P c).card := by
  unfold rankIn
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
  have := hsub (rep_mem_repsIn R P c)
  simp at this

/-- Any two points are related by the top relation. -/
theorem top_rel (c d : Fin n) : (⊤ : Setoid (Fin n)) c d := by
  rw [Setoid.top_def]; trivial

/-- The top relation has class width `n`. -/
theorem width_top : ClassAverageWidth (⊤ : Setoid (Fin n)) n := by
  intro c
  unfold matrixAverageClass
  rw [Finset.filter_true_of_mem fun d _ => top_rel c d]
  simp

/-- The bottom relation has class width one. -/
theorem width_bot : ClassAverageWidth (⊥ : Setoid (Fin n)) 1 := by
  intro c
  unfold matrixAverageClass
  convert Finset.card_singleton c
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  change c = d ↔ d = c
  exact eq_comm

/-- **(Theorem 34.5), the labels of the grid.** -/
theorem exists_gridLabel {h s e : ℕ} (E F G O : Setoid (Fin n)) (hE : E = F ⊓ G)
    (hFO : F ≤ O) (hGO : G ≤ O) (wE : ClassAverageWidth E h) (wF : ClassAverageWidth F (h * 2 ^ e))
    (wO : ClassAverageWidth O (h * s * 2 ^ e)) (hn : n = h * h * s * 2 ^ e) (hh : 0 < h)
    (hs : 0 < s) (chart : Fin n → Cube e) (chart_G : ∀ c d, G c d → chart c = chart d)
    (chart_inj : ∀ c d, O c d → chart c = chart d → G c d) :
    ∃ label : Fin n ≃ Fin h × Fin s × Cube e × Fin h, ∀ c d,
      (O c d ↔ (label c).1 = (label d).1) ∧
      (F c d ↔ (label c).1 = (label d).1 ∧ (label c).2.1 = (label d).2.1) ∧
      (G c d ↔ (label c).1 = (label d).1 ∧ (label c).2.2.1 = (label d).2.2.1) ∧
      (E c d ↔ (label c).1 = (label d).1 ∧ (label c).2.1 = (label d).2.1 ∧
        (label c).2.2.1 = (label d).2.2.1) ∧
      (label c).2.2.1 = chart c := by
  have hEF : E ≤ F := by rw [hE]; exact inf_le_left
  have hEG : E ≤ G := by rw [hE]; exact inf_le_right
  have hpow : 0 < 2 ^ e := by positivity
  -- class counts
  have cO : ∀ c, (repsIn O ⊤ c).card = h := by
    intro c
    have := card_repsIn_mul le_top wO width_top c
    have hp : 0 < h * s * 2 ^ e := by positivity
    exact Nat.eq_of_mul_eq_mul_right hp (this.trans (hn.trans (by ring)))
  have cF : ∀ c, (repsIn F O c).card = s := by
    intro c
    have := card_repsIn_mul hFO wF wO c
    have hp : 0 < h * 2 ^ e := by positivity
    exact Nat.eq_of_mul_eq_mul_right hp (by rw [this]; ring)
  have cE : ∀ c, (repsIn ⊥ E c).card = h := by
    intro c
    have := card_repsIn_mul bot_le width_bot wE c
    simpa using this
  let f : Fin n → Fin h × Fin s × Cube e × Fin h := fun c =>
    (⟨rankIn O ⊤ c, cO c ▸ rankIn_lt O ⊤ c⟩, ⟨rankIn F O c, cF c ▸ rankIn_lt F O c⟩, chart c,
      ⟨rankIn ⊥ E c, cE c ▸ rankIn_lt ⊥ E c⟩)
  have relO : ∀ c d, O c d ↔ (f c).1 = (f d).1 := by
    intro c d
    simp only [f, Fin.mk.injEq]
    exact ⟨fun h' => rankIn_congr h' (top_rel c d), fun h' => rel_of_rankIn_eq (top_rel c d) h'⟩
  have relF : ∀ c d, F c d ↔ (f c).1 = (f d).1 ∧ (f c).2.1 = (f d).2.1 := by
    intro c d
    rw [← relO]
    simp only [f, Fin.mk.injEq]
    exact ⟨fun h' => ⟨hFO h', rankIn_congr h' (hFO h')⟩, fun h' => rel_of_rankIn_eq h'.1 h'.2⟩
  have relG : ∀ c d, G c d ↔ (f c).1 = (f d).1 ∧ (f c).2.2.1 = (f d).2.2.1 := by
    intro c d
    rw [← relO]
    exact ⟨fun h' => ⟨hGO h', chart_G c d h'⟩, fun h' => chart_inj c d h'.1 h'.2⟩
  have relE : ∀ c d, E c d ↔ (f c).1 = (f d).1 ∧ (f c).2.1 = (f d).2.1 ∧ (f c).2.2.1 = (f d).2.2.1 := by
    intro c d
    constructor
    · intro h'
      exact ⟨((relF c d).mp (hEF h')).1, ((relF c d).mp (hEF h')).2, ((relG c d).mp (hEG h')).2⟩
    · intro h'
      rw [hE]
      exact ⟨(relF c d).mpr ⟨h'.1, h'.2.1⟩, (relG c d).mpr ⟨h'.1, h'.2.2⟩⟩
  have hinj : Function.Injective f := by
    intro c d hcd
    have hE' : E c d := (relE c d).mpr ⟨congrArg (fun z => z.1) hcd,
      congrArg (fun z => z.2.1) hcd, congrArg (fun z => z.2.2.1) hcd⟩
    have h4 : rankIn ⊥ E c = rankIn ⊥ E d := by
      have := congrArg (fun z => (z.2.2.2 : ℕ)) hcd
      simpa [f] using this
    exact rel_of_rankIn_eq hE' h4
  have hcard : Fintype.card (Fin n) = Fintype.card (Fin h × Fin s × Cube e × Fin h) := by
    simp only [Fintype.card_fin, Fintype.card_prod, Cube, Fintype.card_fun, ZMod.card, hn]
    ring
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  refine ⟨Equiv.ofBijective f hbij, fun c d => ?_⟩
  simp only [Equiv.ofBijective_apply]
  exact ⟨relO c d, relF c d, relG c d, relE c d, rfl⟩

end SymPlGH.Hardness.Ordinary.Chart
