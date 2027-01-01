module

public import PlanarHom.FisherMonotonePath
public import PlanarHom.PlanarCofacialPolygonalization

/-!
# An augmented prism drawing

The two rails lie at heights zero and one. Their closing edges arc
away from the strip, and the rungs are vertical. The added diagonal
in the first rectangle witnesses cofaciality of its opposite corners.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph unitInterval
open PlanarHom.Fisher (straightCurve straightCurve_zero straightCurve_one)

/-- The `m + 2` sites of the prism. -/
abbrev PrismSite (m : ℕ) := Fin (m + 2)
/-- The edges of the prism: the two side edges at each site and the rungs. -/
abbrev PrismEdge (m : ℕ) := (Bool × PrismSite m) ⊕ PrismSite m

/-- The left summand consists of the two rails and the right summand
consists of the rungs. -/
def trianglePrism (m : ℕ) : MultiGraph (Bool × PrismSite m) (PrismEdge m) where
  src := Sum.elim id (fun i => (false, i))
  dst := Sum.elim (fun e => (e.1, e.2 + 1)) (fun i => (true, i))

def TrianglePrismDrawing.height (b : Bool) : ℝ := if b then 1 else 0
open TrianglePrismDrawing

def prismPoint {m : ℕ} (v : Bool × PrismSite m) : Plane := (v.2.val, height v.1)

abbrev TrianglePrismDrawing.wraps {m : ℕ} (i : PrismSite m) : Prop := i.val + 1 = m + 2

/-- The next prism site is 0 after the last site and otherwise the successor. -/
theorem trianglePrism_next_val {m : ℕ} (i : PrismSite m) :
    (i + 1).val = if wraps i then 0 else i.val + 1 := by
  have one : (1 : PrismSite m).val = 1 := rfl
  rw [Fin.val_add, one]
  by_cases endRail : wraps i
  · have e : i.val + 1 = m + 2 := endRail
    rw [ite_eq_left endRail, e, Nat.mod_self]
  · have lt : i.val + 1 < m + 2 := by
      unfold wraps at endRail
      have h := i.isLt
      omega
    rw [ite_eq_right endRail, Nat.mod_eq_of_lt lt]

def railCurve {m : ℕ} (b : Bool) (i : PrismSite m) : C(I, Plane) := by
  classical
  by_cases h : wraps i
  · exact ⟨fun t => (((1 - (t : ℝ)) * i.val),
        height b + (2 * height b - 1) * (t : ℝ) * (1 - (t : ℝ))), by fun_prop⟩
  · exact straightCurve (prismPoint (b, i)) (prismPoint (b, i + 1))

theorem railCurve_zero {m : ℕ} (b : Bool) (i : PrismSite m) :
    railCurve b i 0 = prismPoint (b, i) := by
  classical
  unfold railCurve
  split_ifs <;> simp [prismPoint]

theorem railCurve_one {m : ℕ} (b : Bool) (i : PrismSite m) :
    railCurve b i 1 = prismPoint (b, i + 1) := by
  classical
  unfold railCurve
  split_ifs with last
  · have index := trianglePrism_next_val i
    rw [ite_eq_left last] at index
    simp [prismPoint, index]
  · exact straightCurve_one _ _

private theorem railCurve_wrap {m : ℕ} (b : Bool) (i : PrismSite m) (t : I) (last : wraps i) :
    railCurve b i t = ((1 - (t : ℝ)) * i.val,
      height b + (2 * height b - 1) * (t : ℝ) * (1 - (t : ℝ))) := by
  classical
  simp only [railCurve, dite_eq_left last, ContinuousMap.coe_mk]

theorem railCurve_open {m : ℕ} (b : Bool) (i : PrismSite m) (t : I) (inside : ¬ wraps i) :
    railCurve b i t = ((i.val : ℝ) + (t : ℝ), height b) := by
  classical
  simp only [railCurve, dite_eq_right inside, straightCurve, prismPoint, ContinuousMap.coe_mk,
    Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, trianglePrism_next_val i,
    ite_eq_right inside, Nat.cast_add, Nat.cast_one]
  congr 1 <;> ring

theorem rail_wrap_height {m : ℕ} (b : Bool) (i : PrismSite m) (t : I)
    (ht : Inside t) (last : wraps i) :
    (if b then 1 < (railCurve b i t).2 else (railCurve b i t).2 < 0) := by
  rw [railCurve_wrap b i t last]
  have positive := mul_pos ht.1 (sub_pos.mpr ht.2)
  cases b <;> simp [height] <;> linarith

theorem rail_not_middle {m : ℕ} (b : Bool) (i : PrismSite m) (t : I) (ht : Inside t) :
    ¬ (0 < (railCurve b i t).2 ∧ (railCurve b i t).2 < 1) := by
  by_cases last : wraps i
  · have outside := rail_wrap_height b i t ht last
    cases b <;> simp at outside <;> intro h <;> linarith [h.1, h.2]
  · rw [railCurve_open b i t last]
    cases b <;> simp [height]

private theorem distinct_slots_of_open_intervals {m : ℕ} (i j : PrismSite m)
    (s t : I) (hs : Inside s) (ht : Inside t)
    (x : (i.val : ℝ) + (s : ℝ) = (j.val : ℝ) + (t : ℝ)) : i = j ∧ s = t := by
  have eq : i.val = j.val := by
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · have le : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast lt
      linarith [hs.2, ht.1]
    · exact eq
    · have le : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast gt
      linarith [hs.1, ht.2]
  have same : i = j := Fin.ext eq
  subst j
  exact ⟨rfl, Subtype.ext (by linarith)⟩

theorem railCurves_interior {m : ℕ} (a b : Bool) (i j : PrismSite m)
    (s t : I) (hs : Inside s) (ht : Inside t) (same : railCurve a i s = railCurve b j t) :
    a = b ∧ i = j ∧ s = t := by
  by_cases wi : wraps i
  · have hi := rail_wrap_height a i s hs wi
    by_cases wj : wraps j
    · have hj := rail_wrap_height b j t ht wj
      have ab : a = b := by
        cases a <;> cases b <;> simp_all <;> linarith
      subst b
      have eq : i = j := Fin.ext (by unfold wraps at wi wj; omega)
      subst j
      have x := congrArg Prod.fst same
      rw [railCurve_wrap a i s wi, railCurve_wrap a i t wi] at x
      have ip : (0 : ℝ) < i.val := by
        have : 0 < i.val := by unfold wraps at wi; omega
        exact_mod_cast this
      refine ⟨rfl, rfl, Subtype.ext ?_⟩
      have hxy := mul_right_cancel₀ ip.ne' x
      linarith
    · rw [same, railCurve_open b j t wj] at hi
      cases a <;> cases b <;> norm_num [height] at hi
  · by_cases wj : wraps j
    · have hj := rail_wrap_height b j t ht wj
      rw [← same, railCurve_open a i s wi] at hj
      cases a <;> cases b <;> norm_num [height] at hj
    · rw [railCurve_open a i s wi, railCurve_open b j t wj] at same
      have heights := congrArg Prod.snd same
      have ab : a = b := by cases a <;> cases b <;> simp_all [height]
      exact ⟨ab, distinct_slots_of_open_intervals i j s t hs ht (congrArg Prod.fst same)⟩

def rungCurve {m : ℕ} (i : PrismSite m) : C(I, Plane) :=
  ⟨fun t => ((i.val : ℝ), (t : ℝ)), by fun_prop⟩

def diagonalCurve : C(I, Plane) :=
  ⟨fun t => ((t : ℝ), 1 - (t : ℝ)), by fun_prop⟩

theorem open_interval_ne_nat (n i : ℕ) (t : I) (ht : Inside t) :
    (n : ℝ) + (t : ℝ) ≠ (i : ℝ) := by
  intro same
  by_cases h : i ≤ n
  · have le : (i : ℝ) ≤ n := by exact_mod_cast h
    linarith [ht.1]
  · have le : (n : ℝ) + 1 ≤ i := by exact_mod_cast Nat.lt_of_not_ge h
    linarith [ht.2]

/-- The added edge joins the two exposed sites through the interior
of the first rectangle. -/
def trianglePrismAugmentedDrawing (m : ℕ) : PlaneDrawing
    ((trianglePrism m).withEdge (true, 0) (false, 1)) where
  point := prismPoint
  point_injective := by
    rintro ⟨a, i⟩ ⟨b, j⟩ same
    have x := congrArg Prod.fst same
    change (i.val : ℝ) = j.val at x
    have y := congrArg Prod.snd same
    change height a = height b at y
    have ab : a = b := by cases a <;> cases b <;> simp_all [height]
    exact Prod.ext ab (Fin.ext (by exact_mod_cast x))
  curve := fun e => match e with
    | .inl (.inl (b, i)) => railCurve b i
    | .inl (.inr i) => rungCurve i
    | .inr _ => diagonalCurve
  curve_zero := by
    rintro ((⟨b, i⟩ | i) | ⟨⟩)
    · exact railCurve_zero b i
    · simp [rungCurve, trianglePrism, MultiGraph.withEdge, prismPoint, height]
    · simp [diagonalCurve, MultiGraph.withEdge, prismPoint, height]
  curve_one := by
    rintro ((⟨b, i⟩ | i) | ⟨⟩)
    · exact railCurve_one b i
    · simp [rungCurve, trianglePrism, MultiGraph.withEdge, prismPoint, height]
    · simp [diagonalCurve, MultiGraph.withEdge, prismPoint, height]
  interior_injective := by
    rintro ((⟨a, i⟩ | i) | ⟨⟩) ((⟨b, j⟩ | j) | ⟨⟩) s t hs ht same
    · obtain ⟨ab, ij, st⟩ := railCurves_interior a b i j s t hs ht same
      subst b j t
      exact ⟨rfl, rfl⟩
    · exact (rail_not_middle a i s hs ((congrArg Prod.snd same).symm ▸ ht)).elim
    · have middle : 0 < (diagonalCurve t).2 ∧ (diagonalCurve t).2 < 1 := by
        change 0 < 1 - (t : ℝ) ∧ 1 - (t : ℝ) < 1
        constructor <;> linarith [ht.1, ht.2]
      exact (rail_not_middle a i s hs ((congrArg Prod.snd same).symm ▸ middle)).elim
    · exact (rail_not_middle b j t ht (congrArg Prod.snd same ▸ hs)).elim
    · have x : (i.val : ℝ) = j.val := congrArg Prod.fst same
      have y : (s : ℝ) = (t : ℝ) := congrArg Prod.snd same
      have ij : i = j := Fin.ext (by exact_mod_cast x)
      subst j
      exact ⟨rfl, Subtype.ext y⟩
    · have x : (i.val : ℝ) = (t : ℝ) := congrArg Prod.fst same
      exact (open_interval_ne_nat 0 i.val t ht (by simpa using x.symm)).elim
    · have middle : 0 < (diagonalCurve s).2 ∧ (diagonalCurve s).2 < 1 := by
        change 0 < 1 - (s : ℝ) ∧ 1 - (s : ℝ) < 1
        constructor <;> linarith [hs.1, hs.2]
      exact (rail_not_middle b j t ht (congrArg Prod.snd same ▸ middle)).elim
    · have x : (s : ℝ) = j.val := congrArg Prod.fst same
      exact (open_interval_ne_nat 0 j.val s hs (by simpa using x)).elim
    · exact ⟨rfl, Subtype.ext (congrArg Prod.fst same)⟩
  interior_avoids := by
    rintro ((⟨b, i⟩ | i) | ⟨⟩) t ht ⟨a, j⟩ same
    · by_cases last : wraps i
      · have h := rail_wrap_height b i t ht last
        rw [same] at h
        change (if b then 1 < height a else height a < 0) at h
        cases b <;> cases a <;> norm_num [height] at h
      · have x := congrArg Prod.fst same
        rw [railCurve_open b i t last] at x
        exact open_interval_ne_nat i.val j.val t ht x
    · have y : (t : ℝ) = height a := congrArg Prod.snd same
      cases a
      · exact ht.1.ne' y
      · exact ht.2.ne y
    · have y : 1 - (t : ℝ) = height a := congrArg Prod.snd same
      cases a
      · exact (sub_pos.mpr ht.2).ne' y
      · change 1 - (t : ℝ) = 1 at y
        linarith [ht.1]

end SymPlGH.TwoSorted
