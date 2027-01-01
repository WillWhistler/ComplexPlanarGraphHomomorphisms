module

public import SymPlGH.Paper.ProcedureQuotient

/-!
# Step 2 as a construction: aligning the magnitudes

The rows of the block are compared through their quotients `t(w, z) =
A(w, y₀)/A(z, y₀)` at a fixed column `y₀`; on proportional rows this is the
factor of proportionality. Fix a row `x₁`, and let `C₁` be its class.

* The magnitudes of `C₁` are the classes of the factors `t(w, x₁)`, `w ∈ C₁`,
  modulo roots of unity; for each such class the first row `w` of `C₁` (in the
  order of the rows) carrying it gives the chosen number `t(w, x₁)`
  (`chosenNumber`).
* A row `z` is *aligned* when every factor `t(w, z)` of its class is, modulo
  roots of unity, one of those of `C₁`, each as often as in `C₁`
  (`IsAligned`). In each class the first aligned row is chosen
  (`alignedRep`).
* The magnitude of a row `x` is the chosen number of the class of
  `t(x, x̄)`, `x̄` the chosen aligned row of the class of `x`
  (`alignedMag`).

*Test* (`AlignTest`): every class has an aligned row. If it passes, the
magnitudes are aligned (`alignedMagnitudes_of_test`); if the block has a
bipartite normal form, it passes (`alignTest_of_form`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices BipartiteData
open scoped BigOperators
open Classical

variable {l r : ℕ} (A : Fin l → Fin r → ℂ) (x₁ : Fin l) (y₀ : Fin r)

/-- The factor `t(w, z) = A(w, y₀)/A(z, y₀)`. -/
def factor (w z : Fin l) : ℂ := A w y₀ / A z y₀

/-- The rows of the class of `x₁`. -/
def baseClass : Finset (Fin l) := Finset.univ.filter fun w => RowsProportional A w x₁

/-- The rows of the base class whose factor is `v` up to a root of unity. -/
def chosenSet (v : ℂ) : Finset (Fin l) :=
  (baseClass A x₁).filter fun w => IsOfFinOrder (factor A y₀ w x₁ / v)

/-- The chosen number of the class of `v` modulo roots of unity: the factor of
the first row of the base class in that class. -/
def chosenNumber (v : ℂ) : ℂ :=
  if h : (chosenSet A x₁ y₀ v).Nonempty then factor A y₀ ((chosenSet A x₁ y₀ v).min' h) x₁ else v

/-- A row is aligned: the factors of its class are those of the base class up
to roots of unity, with the same multiplicities. -/
def IsAligned (z : Fin l) : Prop :=
  (∀ w, RowsProportional A w z → ∃ w₁ ∈ baseClass A x₁,
    IsOfFinOrder (factor A y₀ w z / factor A y₀ w₁ x₁)) ∧
    ∀ w₁ ∈ baseClass A x₁,
      (Finset.univ.filter fun w => RowsProportional A w z ∧
          IsOfFinOrder (factor A y₀ w z / factor A y₀ w₁ x₁)).card =
        ((baseClass A x₁).filter fun w' => IsOfFinOrder
          (factor A y₀ w' x₁ / factor A y₀ w₁ x₁)).card

/-- The aligned rows of the class of `x`. -/
def alignedSet (x : Fin l) : Finset (Fin l) :=
  Finset.univ.filter fun z => RowsProportional A z x ∧ IsAligned A x₁ y₀ z

/-- The chosen aligned row of the class of `x` (the first one). -/
def alignedRep (x : Fin l) : Fin l :=
  if h : (alignedSet A x₁ y₀ x).Nonempty then (alignedSet A x₁ y₀ x).min' h else x

/-- **The magnitudes of Step 2.** -/
def alignedMag (x : Fin l) : ℂ := chosenNumber A x₁ y₀ (factor A y₀ x (alignedRep A x₁ y₀ x))

/-- **The test of Step 2**: every class has an aligned row. -/
def AlignTest : Prop := ∀ x, ∃ z, RowsProportional A z x ∧ IsAligned A x₁ y₀ z

/-! ### Soundness -/

section Sound

variable {A x₁ y₀} (hA : ∀ x y, A x y ≠ 0)
include hA

omit hA in
theorem rowsProportional_symm' {x x' : Fin l} (h : RowsProportional A x x') :
    RowsProportional A x' x := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c⁻¹, inv_ne_zero hc, fun y => by rw [h y, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]⟩

omit hA in
theorem rowsProportional_trans' {x x' x'' : Fin l} (h : RowsProportional A x x')
    (h' : RowsProportional A x' x'') : RowsProportional A x x'' := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  exact ⟨c * c', mul_ne_zero hc hc', fun y => by rw [h y, h' y, mul_assoc]⟩

theorem factor_ne_zero (w z : Fin l) : factor A y₀ w z ≠ 0 := div_ne_zero (hA _ _) (hA _ _)

/-- On proportional rows the factor is the factor of proportionality at every
column. -/
theorem div_eq_factor {w z : Fin l} (h : RowsProportional A w z) (y : Fin r) :
    A w y / A z y = factor A y₀ w z := by
  obtain ⟨c, -, hc⟩ := h
  unfold factor
  rw [hc y, hc y₀, mul_div_cancel_right₀ _ (hA _ _), mul_div_cancel_right₀ _ (hA _ _)]

theorem factor_mul (w z u : Fin l) : factor A y₀ w z * factor A y₀ z u = factor A y₀ w u := by
  unfold factor
  have := hA z y₀; have := hA u y₀
  field_simp

omit hA in
theorem chosenSet_congr {v v' : ℂ} (hv : v ≠ 0) (hv' : v' ≠ 0) (h : IsOfFinOrder (v / v')) :
    chosenSet A x₁ y₀ v = chosenSet A x₁ y₀ v' := by
  ext w
  simp only [chosenSet, Finset.mem_filter]
  refine and_congr_right fun _ => ⟨fun hw => ?_, fun hw => ?_⟩
  · have e : factor A y₀ w x₁ / v' = factor A y₀ w x₁ / v * (v / v') := by field_simp
    rw [e]; exact hw.mul h
  · have e : factor A y₀ w x₁ / v = factor A y₀ w x₁ / v' * (v / v')⁻¹ := by field_simp
    rw [e]; exact hw.mul (tors_inv h)

omit hA in
/-- The chosen number of a class met by the base class lies in that class. -/
theorem chosenNumber_spec {v : ℂ} (_hv : v ≠ 0) (hne : (chosenSet A x₁ y₀ v).Nonempty) :
    IsOfFinOrder (chosenNumber A x₁ y₀ v / v) ∧
      ∃ w ∈ baseClass A x₁, chosenNumber A x₁ y₀ v = factor A y₀ w x₁ := by
  unfold chosenNumber
  rw [dite_eq_left hne]
  have hm := Finset.min'_mem _ hne
  simp only [chosenSet, Finset.mem_filter] at hm
  exact ⟨hm.2, _, hm.1, rfl⟩

omit hA in
/-- Chosen numbers of classes met by the base class agree when the numbers
differ by a root of unity. -/
theorem chosenNumber_congr {v v' : ℂ} (hv : v ≠ 0) (hv' : v' ≠ 0) (h : IsOfFinOrder (v / v'))
    (hne : (chosenSet A x₁ y₀ v').Nonempty) : chosenNumber A x₁ y₀ v = chosenNumber A x₁ y₀ v' := by
  have hne' : (chosenSet A x₁ y₀ v).Nonempty := by rwa [chosenSet_congr hv hv' h]
  unfold chosenNumber
  rw [dite_eq_left hne', dite_eq_left hne]
  congr 2
  exact chosenSet_congr hv hv' h

variable (hT : AlignTest A x₁ y₀)
include hT

omit hA in
theorem alignedSet_nonempty (x : Fin l) : (alignedSet A x₁ y₀ x).Nonempty := by
  obtain ⟨z, hz, hal⟩ := hT x
  exact ⟨z, by simp [alignedSet, hz, hal]⟩

omit hA in
theorem alignedRep_spec (x : Fin l) :
    RowsProportional A (alignedRep A x₁ y₀ x) x ∧ IsAligned A x₁ y₀ (alignedRep A x₁ y₀ x) := by
  unfold alignedRep
  rw [dite_eq_left (alignedSet_nonempty hT x)]
  have := Finset.min'_mem _ (alignedSet_nonempty hT x)
  simpa [alignedSet] using this

omit hA hT in
theorem alignedSet_congr {x x' : Fin l} (h : RowsProportional A x x') :
    alignedSet A x₁ y₀ x = alignedSet A x₁ y₀ x' := by
  ext z
  simp only [alignedSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hz => ⟨rowsProportional_trans' hz.1 h, hz.2⟩,
    fun hz => ⟨rowsProportional_trans' hz.1 (rowsProportional_symm' h), hz.2⟩⟩

omit hA in
theorem alignedRep_congr {x x' : Fin l} (h : RowsProportional A x x') :
    alignedRep A x₁ y₀ x = alignedRep A x₁ y₀ x' := by
  unfold alignedRep
  rw [dite_eq_left (alignedSet_nonempty hT x), dite_eq_left (alignedSet_nonempty hT x')]
  congr 1
  exact alignedSet_congr h

omit hA in
/-- The factor of a row against its aligned row meets the base class. -/
theorem chosenSet_nonempty (x : Fin l) :
    (chosenSet A x₁ y₀ (factor A y₀ x (alignedRep A x₁ y₀ x))).Nonempty := by
  obtain ⟨hp, hal, -⟩ := alignedRep_spec hT x
  obtain ⟨w₁, hw₁, ht⟩ := hal x (rowsProportional_symm' hp)
  refine ⟨w₁, ?_⟩
  simp only [chosenSet, Finset.mem_filter]
  exact ⟨hw₁, by simpa using tors_inv ht⟩

theorem alignedMag_spec (x : Fin l) :
    IsOfFinOrder (alignedMag A x₁ y₀ x / factor A y₀ x (alignedRep A x₁ y₀ x)) ∧
      ∃ w ∈ baseClass A x₁, alignedMag A x₁ y₀ x = factor A y₀ w x₁ :=
  chosenNumber_spec (factor_ne_zero (y₀ := y₀) hA _ _) (chosenSet_nonempty hT x)

theorem alignedMag_ne_zero (x : Fin l) : alignedMag A x₁ y₀ x ≠ 0 := by
  obtain ⟨-, w, -, e⟩ := alignedMag_spec hA hT x
  rw [e]; exact factor_ne_zero (y₀ := y₀) hA _ _

/-- Two rows have equal magnitudes exactly when their factors against their
aligned rows differ by a root of unity. -/
theorem alignedMag_eq_iff (x x' : Fin l) :
    alignedMag A x₁ y₀ x = alignedMag A x₁ y₀ x' ↔
      IsOfFinOrder (factor A y₀ x (alignedRep A x₁ y₀ x) / factor A y₀ x'
        (alignedRep A x₁ y₀ x')) := by
  have h1 := (alignedMag_spec hA hT x).1
  have h2 := (alignedMag_spec hA hT x').1
  have n1 := factor_ne_zero (y₀ := y₀) hA x (alignedRep A x₁ y₀ x)
  have n2 := factor_ne_zero (y₀ := y₀) hA x' (alignedRep A x₁ y₀ x')
  have m1 := alignedMag_ne_zero hA hT x
  have m2 := alignedMag_ne_zero hA hT x'
  constructor
  · intro e
    have q : factor A y₀ x (alignedRep A x₁ y₀ x) / factor A y₀ x' (alignedRep A x₁ y₀ x') =
        (alignedMag A x₁ y₀ x / factor A y₀ x (alignedRep A x₁ y₀ x))⁻¹ *
          (alignedMag A x₁ y₀ x' / factor A y₀ x' (alignedRep A x₁ y₀ x')) := by
      rw [e]; field_simp
    rw [q]; exact (tors_inv h1).mul h2
  · intro t
    exact chosenNumber_congr n1 n2 t (chosenSet_nonempty hT x')

/-- **Step 2 is sound**: if every class has an aligned row, the magnitudes of
Step 2 are aligned. -/
theorem alignedMagnitudes_of_test : AlignedMagnitudes A (alignedMag A x₁ y₀) where
  ne_zero := alignedMag_ne_zero hA hT
  twin x x' y h := by
    have hz : alignedRep A x₁ y₀ x = alignedRep A x₁ y₀ x' := alignedRep_congr hT h
    have h1 := (alignedMag_spec hA hT x).1
    have h2 := (alignedMag_spec hA hT x').1
    have e : A x y / A x' y = factor A y₀ x (alignedRep A x₁ y₀ x) /
        factor A y₀ x' (alignedRep A x₁ y₀ x') := by
      rw [div_eq_factor hA h y, hz, ← factor_mul hA x x' (alignedRep A x₁ y₀ x'),
        mul_div_cancel_right₀ _ (factor_ne_zero (y₀ := y₀) hA _ _)]
    rw [e]
    have n1 := factor_ne_zero (y₀ := y₀) hA x (alignedRep A x₁ y₀ x)
    have n2 := factor_ne_zero (y₀ := y₀) hA x' (alignedRep A x₁ y₀ x')
    have m1 := alignedMag_ne_zero hA hT x
    have m2 := alignedMag_ne_zero hA hT x'
    have q : factor A y₀ x (alignedRep A x₁ y₀ x) / factor A y₀ x' (alignedRep A x₁ y₀ x') /
        (alignedMag A x₁ y₀ x / alignedMag A x₁ y₀ x') =
        (alignedMag A x₁ y₀ x / factor A y₀ x (alignedRep A x₁ y₀ x))⁻¹ *
          (alignedMag A x₁ y₀ x' / factor A y₀ x' (alignedRep A x₁ y₀ x')) := by
      field_simp
    rw [q]; exact (tors_inv h1).mul h2
  reduced x x' t := by
    rw [alignedMag_eq_iff hA hT]
    have h1 := (alignedMag_spec hA hT x).1
    have h2 := (alignedMag_spec hA hT x').1
    have n1 := factor_ne_zero (y₀ := y₀) hA x (alignedRep A x₁ y₀ x)
    have n2 := factor_ne_zero (y₀ := y₀) hA x' (alignedRep A x₁ y₀ x')
    have m1 := alignedMag_ne_zero hA hT x
    have m2 := alignedMag_ne_zero hA hT x'
    have q : factor A y₀ x (alignedRep A x₁ y₀ x) / factor A y₀ x' (alignedRep A x₁ y₀ x') =
        (alignedMag A x₁ y₀ x / factor A y₀ x (alignedRep A x₁ y₀ x))⁻¹ *
          (alignedMag A x₁ y₀ x / alignedMag A x₁ y₀ x') *
            (alignedMag A x₁ y₀ x' / factor A y₀ x' (alignedRep A x₁ y₀ x')) := by
      field_simp
    rw [q]; exact ((tors_inv h1).mul t).mul h2
  uniform x x' v := by
    by_cases hv : ∃ z₀, alignedMag A x₁ y₀ z₀ = v
    · obtain ⟨z₀, rfl⟩ := hv
      obtain ⟨-, c, hc, hce⟩ := alignedMag_spec hA hT z₀
      -- the count in any class is the count of the class of `c` in the base class
      have count : ∀ w, (Finset.univ.filter fun z => RowsProportional A z w ∧
          alignedMag A x₁ y₀ z = alignedMag A x₁ y₀ z₀).card =
          ((baseClass A x₁).filter fun w' => IsOfFinOrder
            (factor A y₀ w' x₁ / factor A y₀ c x₁)).card := by
        intro w
        obtain ⟨hpw, hal⟩ := alignedRep_spec hT w
        rw [← hal.2 c hc]
        congr 1
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hz, e⟩
          have hzr : RowsProportional A z (alignedRep A x₁ y₀ w) :=
            rowsProportional_trans' hz (rowsProportional_symm' hpw)
          refine ⟨hzr, ?_⟩
          have hz' : alignedRep A x₁ y₀ z = alignedRep A x₁ y₀ w := alignedRep_congr hT hz
          have h1 := (alignedMag_spec hA hT z).1
          rw [e, hce, hz'] at h1
          simpa using tors_inv h1
        · rintro ⟨hzr, t⟩
          have hz : RowsProportional A z w := rowsProportional_trans' hzr hpw
          refine ⟨hz, ?_⟩
          have hz' : alignedRep A x₁ y₀ z = alignedRep A x₁ y₀ w := alignedRep_congr hT hz
          have hcmem : (chosenSet A x₁ y₀ (factor A y₀ c x₁)).Nonempty :=
            ⟨c, Finset.mem_filter.mpr ⟨hc, by
              rw [div_self (factor_ne_zero (y₀ := y₀) hA c x₁)]; exact IsOfFinOrder.one⟩⟩
          have t0 := (alignedMag_spec hA hT z₀).1
          rw [hce] at t0
          unfold alignedMag
          rw [hz', chosenNumber_congr (factor_ne_zero (y₀ := y₀) hA _ _)
            (factor_ne_zero (y₀ := y₀) hA c x₁) t hcmem]
          exact chosenNumber_congr (factor_ne_zero (y₀ := y₀) hA c x₁)
            (factor_ne_zero (y₀ := y₀) hA _ _) t0
            (chosenSet_nonempty hT z₀)
      rw [count x, count x']
    · push Not at hv
      have e : ∀ w, (Finset.univ.filter fun z => RowsProportional A z w ∧
        alignedMag A x₁ y₀ z = v) = ∅ :=
        fun w => Finset.filter_eq_empty_iff.mpr fun z _ h => hv z h.2
      rw [e, e]

end Sound

/-! ### Completeness -/

section Complete

variable {A : Fin l → Fin r → ℂ} (F : BipartiteNormalForm A) (x₁ : Fin l) (y₀ : Fin r)

theorem factor_form {w z : Fin l} (h : RowsProportional A w z) :
    factor A y₀ w z = rm F w / rm F z * (rp F w / rp F z) := by
  rw [rowsProportional_iff_form F] at h
  unfold factor
  rw [entry_colour F w y₀, entry_colour F z y₀, h.1, h.2]
  have := rm_ne_zero F z
  have := (rp_torsion F z).isUnit.ne_zero
  have := cm_ne_zero F y₀
  have := (cp_torsion F y₀).isUnit.ne_zero
  have := F.scale_ne_zero
  have := wordFactor_ne_zero F.coupling_ne_zero (rw F z) (cw F y₀)
  have := (F.hadamard_isRootHadamard.1 (ri F z) (ci F y₀)).isUnit.ne_zero
  field_simp

/-- In a normal form, the factors of two pairs of proportional rows differ by
a root of unity exactly when the quotients of their magnitudes are equal. -/
theorem factor_torsion_iff {w z w₁ z₁ : Fin l} (h : RowsProportional A w z)
    (h₁ : RowsProportional A w₁ z₁) (hz : rm F z = rm F z₁) :
    IsOfFinOrder (factor A y₀ w z / factor A y₀ w₁ z₁) ↔ rm F w = rm F w₁ := by
  rw [factor_form F y₀ h, factor_form F y₀ h₁, hz]
  have n1 := rm_ne_zero F w; have n2 := rm_ne_zero F w₁; have n3 := rm_ne_zero F z₁
  have p1 := (rp_torsion F w).isUnit.ne_zero
  have p2 := (rp_torsion F z).isUnit.ne_zero
  have p3 := (rp_torsion F w₁).isUnit.ne_zero
  have p4 := (rp_torsion F z₁).isUnit.ne_zero
  have e : rm F w / rm F z₁ * (rp F w / rp F z) / (rm F w₁ / rm F z₁ * (rp F w₁ / rp F z₁)) =
      rm F w / rm F w₁ * ((rp F w / rp F z) / (rp F w₁ / rp F z₁)) := by
    field_simp
  have tq : IsOfFinOrder ((rp F w / rp F z) / (rp F w₁ / rp F z₁)) :=
    tors_div (tors_div (rp_torsion F _) (rp_torsion F _))
      (tors_div (rp_torsion F _) (rp_torsion F _))
  rw [e]
  constructor
  · intro t
    apply F.rowMagnitude_reduced.2
    have := t.mul (tors_inv tq)
    rwa [mul_assoc, mul_inv_cancel₀ (tq.isUnit.ne_zero), mul_one] at this
  · intro e'
    rw [e', div_self n2, one_mul]; exact tq

include F in
/-- **Step 2 passes on a block with a normal form**: in every class the row
of the twin number of `x₁` is aligned. -/
theorem alignTest_of_form : AlignTest A x₁ y₀ := by
  intro x
  set z := rowOf F (rw F x) (ri F x) (F.rowColour x₁).2.2
  have hzx : RowsProportional A z x :=
    (rowsProportional_iff_form F _ _).mpr ⟨ri_rowOf F _ _ _, rw_rowOf F _ _ _⟩
  have hz1 : rm F z = rm F x₁ := by simp [z, rowOf, colourMag]
  refine ⟨z, hzx, ⟨fun w hw => ?_, fun w₁ hw₁ => ?_⟩⟩
  · refine ⟨rowOf F (rw F x₁) (ri F x₁) (F.rowColour w).2.2, ?_, ?_⟩
    · simp only [baseClass, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (rowsProportional_iff_form F _ _).mpr ⟨ri_rowOf F _ _ _, rw_rowOf F _ _ _⟩
    · rw [factor_torsion_iff F y₀ hw ((rowsProportional_iff_form F _ _).mpr
        ⟨ri_rowOf F _ _ _, rw_rowOf F _ _ _⟩) hz1]
      simp [rowOf, colourMag]
  · simp only [baseClass, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁
    have e1 : (Finset.univ.filter fun w => RowsProportional A w z ∧
        IsOfFinOrder (factor A y₀ w z / factor A y₀ w₁ x₁)) =
        Finset.univ.filter fun w => RowsProportional A w z ∧ rm F w = rm F w₁ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.1, (factor_torsion_iff F y₀ h.1 hw₁ hz1).mp h.2⟩,
        fun h => ⟨h.1, (factor_torsion_iff F y₀ h.1 hw₁ hz1).mpr h.2⟩⟩
    have e2 : ((baseClass A x₁).filter fun w' =>
      IsOfFinOrder (factor A y₀ w' x₁ / factor A y₀ w₁ x₁)) =
        Finset.univ.filter fun w => RowsProportional A w x₁ ∧ rm F w = rm F w₁ := by
      ext w
      simp only [baseClass, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.1, (factor_torsion_iff F y₀ h.1 hw₁ rfl).mp h.2⟩,
        fun h => ⟨h.1, (factor_torsion_iff F y₀ h.1 hw₁ rfl).mpr h.2⟩⟩
    rw [e1, e2, card_class_mag F z, card_class_mag F x₁]

end Complete

end SymPlGH.Paper.Procedure
