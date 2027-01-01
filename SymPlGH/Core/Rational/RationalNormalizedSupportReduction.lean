module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Matrix.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Shrinking the positive support of a normalized rational point

Let `x` be nonnegative and let `v` be a nonzero perturbation supported
where `x` is positive. If `v` has zero total mass, one orientation of
`v` preserves positivity of a chosen coordinate. Moving by the least
ratio `x_j / -v_j` over negative entries of `v` keeps the point
nonnegative and makes one previously positive entry zero.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators
open Matrix

/-- Positions with positive mass in a finite rational vector. -/
def rationalPositiveSupport {n : ℕ} (x : Fin n → ℚ) :
    Finset (Fin n) :=
  Finset.univ.filter (fun j => 0 < x j)

/-- A coordinate lies in the positive support of `x` exactly when `x` is positive there. -/
@[simp] theorem mem_rationalPositiveSupport
    {n : ℕ} (x : Fin n → ℚ) (j : Fin n) :
    j ∈ rationalPositiveSupport x ↔ 0 < x j := by
  simp [rationalPositiveSupport]

/-- Dependence among the positive columns yields a nonzero null
direction supported on positive coordinates. A unit row in the matrix
forces this direction to have zero total mass. -/
theorem rationalNormalized_kernelDirection_of_dependentSupport
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (x : Fin n → ℚ) (unitRow : Fin m)
    (hunit : ∀ j, A unitRow j = 1)
    (hdependent : ¬ LinearIndepOn ℚ
      (fun j : Fin n => fun r : Fin m => A r j)
      (rationalPositiveSupport x)) :
    ∃ v : Fin n → ℚ,
      (∀ r : Fin m, ∑ j : Fin n, A r j * v j = 0) ∧
      (∑ j : Fin n, v j = 0) ∧
      (∀ j, x j = 0 → v j = 0) ∧
      (∃ j, v j ≠ 0) := by
  classical
  let s := rationalPositiveSupport x
  obtain ⟨f, hcomb, witness, hwitness, hfwitness⟩ :=
    (not_linearIndepOn_finset_iff).mp hdependent
  let v : Fin n → ℚ := fun j => if j ∈ s then f j else 0
  have hrow (r : Fin m) :
      ∑ j : Fin n, A r j * v j = 0 := by
    have hfun := congrFun hcomb r
    have hsum :
        (∑ j : Fin n, A r j * v j) =
          ∑ j ∈ s, f j * A r j := by
      simp [v, mul_comm]
    rw [hsum]
    simpa [s, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using hfun
  refine ⟨v, hrow, ?_, ?_, ?_⟩
  · have h := hrow unitRow
    simpa only [hunit, one_mul] using h
  · intro j hj
    have hjnot : j ∉ s := by
      simp only [s, mem_rationalPositiveSupport]
      exact fun hp => (ne_of_gt hp) hj
    simp [v, hjnot]
  · refine ⟨witness, ?_⟩
    have hmem : witness ∈ s := hwitness
    simpa [v, hmem] using hfwitness
theorem exists_negative_of_sum_zero
    {n : ℕ} (v : Fin n → ℚ)
    (hzero : ∑ j, v j = 0)
    (hne : ∃ j, v j ≠ 0) :
    ∃ j, v j < 0 := by
  by_contra h
  have hnonneg : ∀ j, 0 ≤ v j := by
    intro j
    exact le_of_not_gt (by
      intro hj
      exact h ⟨j, hj⟩)
  have hallzero :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset (Fin n)))
      (f := v) (by simp [hnonneg])).mp hzero
  obtain ⟨j, hj⟩ := hne
  exact hj (hallzero j (Finset.mem_univ j))


/-- One support-reduction move along a zero-sum direction. The chosen
coordinate stays positive, an old positive coordinate reaches zero,
and all old zero coordinates remain zero. -/
theorem rationalNormalized_supportReductionStep
    {n : ℕ} (x v : Fin n → ℚ) (chosen : Fin n)
    (hx : ∀ j, 0 ≤ x j)
    (hchosen : 0 < x chosen)
    (hvsum : ∑ j, v j = 0)
    (hvsupport : ∀ j, x j = 0 → v j = 0)
    (hvnonzero : ∃ j, v j ≠ 0)
    (hvchosen : 0 ≤ v chosen) :
    ∃ t : ℚ,
      0 < t ∧
      (∀ j, 0 ≤ x j + t * v j) ∧
      0 < x chosen + t * v chosen ∧
      (∃ j, 0 < x j ∧ x j + t * v j = 0) ∧
      (∀ j, x j = 0 → x j + t * v j = 0) := by
  classical
  let negative : Finset (Fin n) :=
    Finset.univ.filter (fun j => v j < 0)
  obtain ⟨jnegative, hjnegative⟩ :=
    exists_negative_of_sum_zero v hvsum hvnonzero
  have hnegative : negative.Nonempty := by
    exact ⟨jnegative, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hjnegative⟩⟩
  obtain ⟨last, hlast, hminimal⟩ :=
    Finset.exists_min_image negative
      (fun j => x j / -v j) hnegative
  have hlastneg : v last < 0 :=
    (Finset.mem_filter.mp hlast).2
  have hlastx : 0 < x last := by
    have hne : x last ≠ 0 := by
      intro hz
      exact (ne_of_lt hlastneg) (hvsupport last hz)
    exact (hx last).lt_of_ne hne.symm
  let t : ℚ := x last / -v last
  have htpos : 0 < t := div_pos hlastx (neg_pos.mpr hlastneg)
  refine ⟨t, htpos, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : v j < 0
    · have hjmem : j ∈ negative :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hle : t ≤ x j / -v j := hminimal j hjmem
      have hden : 0 < -v j := neg_pos.mpr hj
      have hmul : t * -v j ≤ x j := by
        exact (le_div_iff₀ hden).mp hle
      nlinarith
    · have hjnonneg : 0 ≤ v j := le_of_not_gt hj
      nlinarith [mul_nonneg htpos.le hjnonneg, hx j]
  · nlinarith [mul_nonneg htpos.le hvchosen]
  · refine ⟨last, hlastx, ?_⟩
    dsimp [t]
    field_simp [ne_of_lt hlastneg]
    ring
  · intro j hjzero
    rw [hjzero, hvsupport j hjzero]
    ring

/-- A rational matrix equation is unchanged by perturbing along a
null direction. -/
theorem rationalMatrix_mulVec_perturbation
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (x v : Fin n → ℚ) (t : ℚ)
    (hkernel : ∀ r : Fin m,
      ∑ j : Fin n, A r j * v j = 0) :
    A *ᵥ (fun j => x j + t * v j) = A *ᵥ x := by
  ext r
  change (∑ j : Fin n, A r j * (x j + t * v j)) =
    ∑ j : Fin n, A r j * x j
  calc
    (∑ j : Fin n, A r j * (x j + t * v j)) =
        (∑ j : Fin n, A r j * x j) +
          t * (∑ j : Fin n, A r j * v j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j : Fin n, A r j * x j := by
      rw [hkernel r]
      ring

/-- A dependent positive support can be strictly reduced while
preserving a chosen positive coordinate and every matrix equation.
The matrix contains a unit row, which supplies the zero-sum
normalization for the perturbation. -/
theorem rationalNormalized_dependentSupport_shrink
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (unitRow : Fin m)
    (x : Fin n → ℚ) (chosen : Fin n)
    (hunit : ∀ j, A unitRow j = 1)
    (hx : ∀ j, 0 ≤ x j)
    (hsolve : A *ᵥ x = b)
    (hchosen : 0 < x chosen)
    (hdependent : ¬ LinearIndepOn ℚ
      (fun j : Fin n => fun r : Fin m => A r j)
      (rationalPositiveSupport x)) :
    ∃ y : Fin n → ℚ,
      (∀ j, 0 ≤ y j) ∧
      A *ᵥ y = b ∧
      0 < y chosen ∧
      (rationalPositiveSupport y).card <
        (rationalPositiveSupport x).card := by
  classical
  obtain ⟨v, hvrows, hvsum, hvsupport, hvnonzero⟩ :=
    rationalNormalized_kernelDirection_of_dependentSupport
      A x unitRow hunit hdependent
  obtain ⟨w, hwrows, hwsum, hwsupport, hwnonzero,
      hwchosen⟩ :
      ∃ w : Fin n → ℚ,
        (∀ r : Fin m, ∑ j : Fin n, A r j * w j = 0) ∧
        (∑ j : Fin n, w j = 0) ∧
        (∀ j, x j = 0 → w j = 0) ∧
        (∃ j, w j ≠ 0) ∧
        0 ≤ w chosen := by
    by_cases hvchosen : 0 ≤ v chosen
    · exact ⟨v, hvrows, hvsum, hvsupport,
        hvnonzero, hvchosen⟩
    · refine ⟨fun j => -v j, ?_, ?_, ?_, ?_, ?_⟩
      · intro r
        calc
          (∑ j : Fin n, A r j * -v j) =
              -(∑ j : Fin n, A r j * v j) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = 0 := by rw [hvrows r]; ring
      · simpa only [Finset.sum_neg_distrib, neg_eq_zero] using hvsum
      · intro j hz
        simp [hvsupport j hz]
      · obtain ⟨j, hj⟩ := hvnonzero
        exact ⟨j, neg_ne_zero.mpr hj⟩
      · exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge hvchosen))
  obtain ⟨t, ht, hnonneg, hpositive, hkill, hzero⟩ :=
    rationalNormalized_supportReductionStep x w chosen
      hx hchosen hwsum hwsupport hwnonzero hwchosen
  let y : Fin n → ℚ := fun j => x j + t * w j
  have hsubset : rationalPositiveSupport y ⊆
      rationalPositiveSupport x := by
    intro j hj
    have hyj : 0 < y j :=
      (mem_rationalPositiveSupport y j).mp hj
    by_contra hxj
    have hxzero : x j = 0 := by
      exact le_antisymm (le_of_not_gt
        (by simpa only [mem_rationalPositiveSupport] using hxj)) (hx j)
    exact (ne_of_gt hyj) (hzero j hxzero)
  obtain ⟨killed, hkilled, hkilledZero⟩ := hkill
  have hstrict : rationalPositiveSupport y ⊂
      rationalPositiveSupport x := by
    apply (Finset.ssubset_iff_of_subset hsubset).mpr
    refine ⟨killed, (mem_rationalPositiveSupport x killed).mpr hkilled, ?_⟩
    exact (mem_rationalPositiveSupport y killed).not.mpr
      (by simp [y, hkilledZero])
  refine ⟨y, hnonneg, ?_, hpositive,
    Finset.card_lt_card hstrict⟩
  exact (rationalMatrix_mulVec_perturbation A x w t hwrows).trans hsolve

/-- Every feasible normalized rational point with a chosen positive
coordinate has another feasible point with that coordinate positive
and linearly independent positive columns. The unit row is the
normalization equation. -/
theorem rationalNormalized_exists_independentPositiveSupport
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (unitRow : Fin m)
    (x : Fin n → ℚ) (chosen : Fin n)
    (hunit : ∀ j, A unitRow j = 1)
    (hx : ∀ j, 0 ≤ x j)
    (hsolve : A *ᵥ x = b)
    (hchosen : 0 < x chosen) :
    ∃ y : Fin n → ℚ,
      (∀ j, 0 ≤ y j) ∧
      A *ᵥ y = b ∧
      0 < y chosen ∧
      LinearIndepOn ℚ
        (fun j : Fin n => fun r : Fin m => A r j)
        (rationalPositiveSupport y) := by
  classical
  let Good : ℕ → Prop := fun size =>
    ∃ y : Fin n → ℚ,
      (∀ j, 0 ≤ y j) ∧ A *ᵥ y = b ∧
      0 < y chosen ∧ (rationalPositiveSupport y).card = size
  have hex : ∃ size, Good size :=
    ⟨(rationalPositiveSupport x).card,
      x, hx, hsolve, hchosen, rfl⟩
  let least := Nat.find hex
  obtain ⟨y, hy, hysolve, hychosen, hycard⟩ :=
    Nat.find_spec hex
  refine ⟨y, hy, hysolve, hychosen, ?_⟩
  by_contra hdependent
  obtain ⟨z, hz, hzsolve, hzchosen, hsmaller⟩ :=
    rationalNormalized_dependentSupport_shrink
      A b unitRow y chosen hunit hy hysolve hychosen
        hdependent
  have hzGood : Good (rationalPositiveSupport z).card :=
    ⟨z, hz, hzsolve, hzchosen, rfl⟩
  have hminimal : least ≤ (rationalPositiveSupport z).card :=
    Nat.find_min' hex hzGood
  omega

end SymPlGH.Core
