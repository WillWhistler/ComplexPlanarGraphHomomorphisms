module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGUnpinnedHubNumericProgram
public import Mathlib.Tactic

/-!
# The class filter in the unpinned two-hub reduction

For a normalized positive matrix, let `s` be the largest entry below
one. At an ordered hub pair with entry `s`, a vertex's product of its
two spoke weights is at most `s`. Equality holds precisely in the two
unit-entry row classes. This is the local algebra needed to isolate
two-spin assignments from the paid three-parameter hub moments.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- Exact hypotheses supplied by the normalized positive-Gram
construction. `strict_le` says `s` bounds every nonunit entry. -/
structure BGHubClassChart (d : ℕ) where
  B : Fin d → Fin d → ℚ
  s : ℚ
  positive : ∀ i j, 0 < B i j
  atMostOne : ∀ i j, B i j ≤ 1
  diagonal : ∀ i, B i i = 1
  symmetric : ∀ i j, B i j = B j i
  unitRows : ∀ i j, B i j = 1 → B i = B j
  strict_le : ∀ i j, B i j ≠ 1 → B i j ≤ s
  sPositive : 0 < s
  sStrict : s < 1

namespace BGHubClassChart

/-- Two unit-entry classes cannot intersect when their hub entry is
strictly below one. -/
theorem unitClasses_disjoint {d : ℕ} (chart : BGHubClassChart d)
    (p q x : Fin d) (hpq : chart.B p q = chart.s) :
    ¬ (chart.B x p = 1 ∧ chart.B x q = 1) := by
  rintro ⟨hxp, hxq⟩
  have hrow := chart.unitRows x p hxp
  have hq : chart.B p q = 1 := by
    calc
      chart.B p q = chart.B x q := congrFun hrow.symm q
      _ = 1 := hxq
  linarith [chart.sStrict]

/-- A first-hub unit entry forces the other spoke to have weight
exactly `s`. -/
theorem otherSpoke_of_firstUnit {d : ℕ}
    (chart : BGHubClassChart d) (p q x : Fin d)
    (hpq : chart.B p q = chart.s)
    (hxp : chart.B x p = 1) :
    chart.B x q = chart.s := by
  calc
    chart.B x q = chart.B p q := congrFun (chart.unitRows x p hxp) q
    _ = chart.s := hpq

/-- The symmetric second-hub case, retaining literal ordered hub
colors. -/
theorem otherSpoke_of_secondUnit {d : ℕ}
    (chart : BGHubClassChart d) (p q x : Fin d)
    (hpq : chart.B p q = chart.s)
    (hxq : chart.B x q = 1) :
    chart.B x p = chart.s := by
  have hqx : chart.B q x = 1 := by
    rw [chart.symmetric q x]
    exact hxq
  calc
    chart.B x p = chart.B q p :=
      (congrFun (chart.unitRows q x hqx) p).symm
    _ = chart.B p q := (chart.symmetric q p)
    _ = chart.s := hpq

/-- Every spoke product is bounded by the selected strict entry. -/
theorem spokeProduct_le {d : ℕ}
    (chart : BGHubClassChart d) (p q x : Fin d)
    (hpq : chart.B p q = chart.s) :
    chart.B x p * chart.B x q ≤ chart.s := by
  by_cases hxp : chart.B x p = 1
  · rw [hxp, one_mul, chart.otherSpoke_of_firstUnit p q x hpq hxp]
  by_cases hxq : chart.B x q = 1
  · rw [hxq, mul_one, chart.otherSpoke_of_secondUnit p q x hpq hxq]
  have hp := chart.strict_le x p hxp
  have hq := chart.strict_le x q hxq
  have hprod : chart.B x p * chart.B x q ≤ chart.s * chart.s :=
    mul_le_mul hp hq (le_of_lt (chart.positive x q))
      (le_of_lt chart.sPositive)
  have hss : chart.s * chart.s < chart.s := by
    nlinarith [chart.sPositive, chart.sStrict]
  exact le_of_lt (lt_of_le_of_lt hprod hss)

/-- Equality in the two-spoke maximum identifies precisely one of
the two ordered hub row classes. -/
theorem spokeProduct_eq_iff {d : ℕ}
    (chart : BGHubClassChart d) (p q x : Fin d)
    (hpq : chart.B p q = chart.s) :
    chart.B x p * chart.B x q = chart.s ↔
      chart.B x p = 1 ∨ chart.B x q = 1 := by
  constructor
  · intro hprod
    by_contra hnot
    push Not at hnot
    have hp := chart.strict_le x p hnot.1
    have hq := chart.strict_le x q hnot.2
    have hle : chart.B x p * chart.B x q ≤ chart.s * chart.s :=
      mul_le_mul hp hq (le_of_lt (chart.positive x q))
        (le_of_lt chart.sPositive)
    have hss : chart.s * chart.s < chart.s := by
      nlinarith [chart.sPositive, chart.sStrict]
    linarith
  · rintro (hxp | hxq)
    · rw [hxp, one_mul,
        chart.otherSpoke_of_firstUnit p q x hpq hxp]
    · rw [hxq, mul_one,
        chart.otherSpoke_of_secondUnit p q x hpq hxq]

/-- The maximal spoke moment detects that every old vertex lies in
one of the two selected row classes. The statement covers `n = 0`:
the empty product is one on both sides. -/
theorem allSpokeProducts_eq_pow_iff {d n : ℕ}
    (chart : BGHubClassChart d) (p q : Fin d)
    (hpq : chart.B p q = chart.s)
    (assignment : Fin n → Fin d) :
    (∏ v : Fin n,
        chart.B (assignment v) p * chart.B (assignment v) q) =
      chart.s ^ n ↔
        ∀ v : Fin n,
          chart.B (assignment v) p = 1 ∨
            chart.B (assignment v) q = 1 := by
  have hle (v : Fin n) :
      chart.B (assignment v) p *
        chart.B (assignment v) q ≤ chart.s :=
    chart.spokeProduct_le p q (assignment v) hpq
  have hpos (v : Fin n) :
      0 < chart.B (assignment v) p *
        chart.B (assignment v) q :=
    mul_pos (chart.positive (assignment v) p)
      (chart.positive (assignment v) q)
  constructor
  · intro heq v
    by_contra hnot
    have hne :
        chart.B (assignment v) p *
          chart.B (assignment v) q ≠ chart.s := by
      intro he
      exact hnot ((chart.spokeProduct_eq_iff p q
        (assignment v) hpq).mp he)
    have hlt :
        chart.B (assignment v) p *
          chart.B (assignment v) q < chart.s :=
      lt_of_le_of_ne (hle v) hne
    have hprod := Finset.prod_lt_prod₀
      (s := Finset.univ)
      (f := fun w : Fin n =>
        chart.B (assignment w) p *
          chart.B (assignment w) q)
      (g := fun _ => chart.s)
      (fun w _ => hpos w)
      (fun w _ => hle w)
      ⟨v, Finset.mem_univ _, hlt⟩
    simp only [Finset.prod_const, Finset.card_fin] at hprod
    exact (ne_of_lt hprod) heq
  · intro hall
    have hterm (v : Fin n) :
        chart.B (assignment v) p *
          chart.B (assignment v) q = chart.s :=
      (chart.spokeProduct_eq_iff p q
        (assignment v) hpq).mpr (hall v)
    simp [hterm]

/-- The selected first hub names the zero spin class. -/
def spin {d : ℕ} (chart : BGHubClassChart d)
    (p x : Fin d) : Fin 2 :=
  if chart.B x p = 1 then 0 else 1

/-- Two states in the first class have matrix entry one. -/
theorem firstClass_internal_one {d : ℕ}
    (chart : BGHubClassChart d) (p x y : Fin d)
    (hxp : chart.B x p = 1)
    (hyp : chart.B y p = 1) :
    chart.B x y = 1 := by
  calc
    chart.B x y = chart.B p y :=
      congrFun (chart.unitRows x p hxp) y
    _ = chart.B y p := chart.symmetric p y
    _ = 1 := hyp

/-- Two states in the second class have matrix entry one. -/
theorem secondClass_internal_one {d : ℕ}
    (chart : BGHubClassChart d) (q x y : Fin d)
    (hxq : chart.B x q = 1)
    (hyq : chart.B y q = 1) :
    chart.B x y = 1 :=
  chart.firstClass_internal_one q x y hxq hyq

/-- A state of the first class and a state of the second class have matrix entry `chart.s`. -/
theorem classes_cross_s {d : ℕ}
    (chart : BGHubClassChart d) (p q x y : Fin d)
    (hpq : chart.B p q = chart.s)
    (hxp : chart.B x p = 1)
    (hyq : chart.B y q = 1) :
    chart.B x y = chart.s := by
  calc
    chart.B x y = chart.B p y :=
      congrFun (chart.unitRows x p hxp) y
    _ = chart.B y p := chart.symmetric p y
    _ = chart.B q p :=
      congrFun (chart.unitRows y q hyq) p
    _ = chart.B p q := chart.symmetric q p
    _ = chart.s := hpq

/-- The original matrix restricted to the two selected unit-row
classes is exactly the symmetric two-spin matrix `[1,s;s,1]`. -/
theorem edge_eq_twoSpin {d : ℕ}
    (chart : BGHubClassChart d) (p q x y : Fin d)
    (hpq : chart.B p q = chart.s)
    (hx : chart.B x p = 1 ∨ chart.B x q = 1)
    (hy : chart.B y p = 1 ∨ chart.B y q = 1) :
    chart.B x y =
      if chart.spin p x = chart.spin p y then 1
      else chart.s := by
  classical
  by_cases hxp : chart.B x p = 1
  · by_cases hyp : chart.B y p = 1
    · simp [spin, hxp, hyp,
        chart.firstClass_internal_one p x y hxp hyp]
    · have hyq : chart.B y q = 1 := hy.resolve_left hyp
      simp [spin, hxp, hyp,
        chart.classes_cross_s p q x y hpq hxp hyq]
  · have hxq : chart.B x q = 1 := hx.resolve_left hxp
    by_cases hyp : chart.B y p = 1
    · have hcross : chart.B x y = chart.s := by
        calc
          chart.B x y = chart.B y x := chart.symmetric x y
          _ = chart.s :=
            chart.classes_cross_s p q y x hpq hyp hxq
      simp [spin, hxp, hyp, hcross]
    · have hyq : chart.B y q = 1 := hy.resolve_left hyp
      simp [spin, hxp, hyp,
        chart.secondClass_internal_one q x y hxq hyq]

/-- Multiplicity of one normalized Gram row class among the actual
matrix colors. The hub color itself witnesses nonemptiness. -/
def classCard {d : ℕ} (chart : BGHubClassChart d)
    (p : Fin d) : ℕ :=
  (Finset.univ.filter fun x : Fin d => chart.B x p = 1).card

/-- Every class of the chart is nonempty. -/
theorem classCard_pos {d : ℕ}
    (chart : BGHubClassChart d) (p : Fin d) :
    0 < chart.classCard p := by
  unfold classCard
  apply Finset.card_pos.mpr
  refine ⟨p, Finset.mem_filter.mpr ?_⟩
  exact ⟨Finset.mem_univ _, chart.diagonal p⟩

/-- Fixed-table multiplicity of the ordered hub-pair choices after
selecting `k` vertices in the second class. No quotient or pinned
hub color is used. -/
def hubMultiplicity {d : ℕ} (chart : BGHubClassChart d)
    (n k : ℕ) : ℚ :=
  ∑ pair ∈ (Finset.univ.filter fun pair : Fin d × Fin d =>
      chart.B pair.1 pair.2 = chart.s),
    (chart.classCard pair.1 : ℚ) ^ (n - k) *
      (chart.classCard pair.2 : ℚ) ^ k

/-- Any selected strict pair makes every multiplicity coefficient
strictly positive, including the empty source graph. -/
theorem hubMultiplicity_pos {d : ℕ}
    (chart : BGHubClassChart d) (n k : ℕ)
    (p q : Fin d) (hpq : chart.B p q = chart.s) :
    0 < chart.hubMultiplicity n k := by
  classical
  unfold hubMultiplicity
  apply Finset.sum_pos'
  · intro pair _
    exact le_of_lt (mul_pos
      (pow_pos (by exact_mod_cast chart.classCard_pos pair.1) _)
      (pow_pos (by exact_mod_cast chart.classCard_pos pair.2) _))
  · refine ⟨(p, q), ?_, ?_⟩
    · simp [hpq]
    · exact mul_pos
        (pow_pos (by exact_mod_cast chart.classCard_pos p) _)
        (pow_pos (by exact_mod_cast chart.classCard_pos q) _)

/-- Number of vertices assigned to the second row class. -/
def secondClassCount {d n : ℕ}
    (chart : BGHubClassChart d) (p : Fin d)
    (assignment : Fin n → Fin d) : ℕ :=
  (Finset.univ.filter fun v : Fin n =>
    chart.B (assignment v) p ≠ 1).card

/-- The product of the spoke entries to a first-class hub is `chart.s` raised to the number of
    vertices assigned to the second class. -/
theorem firstSpokeProduct_eq_pow {d n : ℕ}
    (chart : BGHubClassChart d) (p q : Fin d)
    (hpq : chart.B p q = chart.s)
    (assignment : Fin n → Fin d)
    (hall : ∀ v : Fin n,
      chart.B (assignment v) p = 1 ∨
        chart.B (assignment v) q = 1) :
    (∏ v : Fin n, chart.B (assignment v) p) =
      chart.s ^ chart.secondClassCount p assignment := by
  classical
  rw [← Finset.prod_filter_ne_one]
  unfold secondClassCount
  conv_rhs => rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro v hv
  have hp : chart.B (assignment v) p ≠ 1 :=
    (Finset.mem_filter.mp hv).2
  have hq : chart.B (assignment v) q = 1 :=
    (hall v).resolve_left hp
  exact chart.otherSpoke_of_secondUnit p q
    (assignment v) hpq hq

/-- The source edge product, including loops and repeated edge
occurrences, becomes the literal two-spin weight on class bits. -/
theorem edgeWeight_eq_twoSpin {d n : ℕ}
    (chart : BGHubClassChart d) (p q : Fin d)
    (hpq : chart.B p q = chart.s)
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin d)
    (hall : ∀ v : Fin n,
      chart.B (assignment v) p = 1 ∨
        chart.B (assignment v) q = 1) :
    edgeWeight chart.B edges assignment =
      edgeWeight
        (fun a b : Fin 2 =>
          if a = b then (1 : ℚ) else chart.s)
        edges (fun v => chart.spin p (assignment v)) := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
      simp only [edgeWeight, List.map_cons, List.prod_cons]
      rw [chart.edge_eq_twoSpin p q
        (assignment edge.1) (assignment edge.2)
        hpq (hall edge.1) (hall edge.2)]
      exact congrArg₂ (· * ·) rfl ih

end BGHubClassChart

end SymPlGH.Problem.GraphMatrix
