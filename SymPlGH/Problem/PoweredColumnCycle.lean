module

public import SymPlGH.Problem.Native.NativeNeutralSeries
public import SymPlGH.Problem.CycleKernelAlgebra
public import PlanarHom.TwoTerminalParallelDegree

/-!
# Neutral four-cycle for the classes of powered columns

The two paths have exchanged direct and inverse bundles. Every vertex has
degree equal to the power times the period. The open signature is the
squared modulus of the powered-column pairing, computed in the original
field by actual parallel edge occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal
open scoped BigOperators Classical Matrix

/-- The private vertices of the powered column cycle. -/
abbrev PoweredColumnCyclePrivate :=
  ((PUnit : Type) ⊕ (Empty ⊕ Empty)) ⊕ ((PUnit : Type) ⊕ (Empty ⊕ Empty))

/-- A two-path square, with its two terminals on the column shore
of the displayed rectangular interaction. -/
def poweredColumnCycle (power period : ℕ) :
    TwoTerminal PoweredColumnCyclePrivate
      ((Fin (power * (period - 1)) ⊕ Fin power) ⊕ (Fin power ⊕ Fin (power * (period - 1)))) :=
  let inverse := power * (period - 1)
  ((TwoTerminal.parallelEdges inverse).series (TwoTerminal.parallelEdges power)).parallel
    ((TwoTerminal.parallelEdges power).series (TwoTerminal.parallelEdges inverse))

/-- The neutral four-cycle of powered columns as a shore-typed series of parallel edge bundles. -/
def poweredColumnCycleTyped (power period : ℕ) :
    ShoreTyped (poweredColumnCycle power period) true true :=
  let inverse := power * (period - 1)
  ((ShoreTyped.parallelEdges inverse true).series (ShoreTyped.parallelEdges power false)).parallel
    ((ShoreTyped.parallelEdges power true).series (ShoreTyped.parallelEdges inverse false))

/-- The two paths occupy disjoint lanes of an outer-cofacial strip. -/
theorem poweredColumnCycle_planarEdgeGadget (power period : ℕ) :
    PlanarEdgeGadget (poweredColumnCycle power period) :=
  let inverse := power * (period - 1)
  (((StripDrawing.parallelEdges inverse).series (StripDrawing.parallelEdges power)).parallel
    ((StripDrawing.parallelEdges power).series (StripDrawing.parallelEdges inverse))).planarEdgeGadget

private theorem bundlePath_degree_terminal (a b : ℕ) (v : Bool) :
    ((TwoTerminal.parallelEdges a).series (TwoTerminal.parallelEdges b)).degree (.inl v) =
      if v then b else a := by
  cases v
  · simpa [seriesLeft] using degree_seriesLeft (TwoTerminal.parallelEdges a)
      (TwoTerminal.parallelEdges b) (.inl false)
  · simpa [seriesRight] using degree_seriesRight (TwoTerminal.parallelEdges a)
      (TwoTerminal.parallelEdges b) (.inl true)

private theorem bundlePath_degree_centre (a b : ℕ) :
    ((TwoTerminal.parallelEdges a).series (TwoTerminal.parallelEdges b)).degree
      (.inr (.inl PUnit.unit)) = a + b := by
  simpa [seriesLeft] using degree_seriesLeft (TwoTerminal.parallelEdges a)
    (TwoTerminal.parallelEdges b) (.inl true)

/-- All four vertices have the same incidence degree, including when
the inverse bundles have size zero. -/
theorem poweredColumnCycle_degree (power period : ℕ) (positive : 0 < period)
    (v : Bool ⊕ PoweredColumnCyclePrivate) :
    (poweredColumnCycle power period).degree v = power * period := by
  have degree : power * (period - 1) + power = power * period := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel positive]
  have reverse := (Nat.add_comm power (power * (period - 1))).trans degree
  rcases v with (b | ((a | (e | e)) | (a | (e | e))))
  · cases b
    · simpa only [poweredColumnCycle, degree_parallel_terminal, bundlePath_degree_terminal,
        Bool.false_eq_true, ↓reduceIte] using degree
    · simpa only [poweredColumnCycle, degree_parallel_terminal, bundlePath_degree_terminal,
        ↓reduceIte] using reverse
  · cases a
    simp [poweredColumnCycle, degree_parallel_left, bundlePath_degree_centre, degree]
  · exact e.elim
  · exact e.elim
  · cases a
    simpa only [poweredColumnCycle, degree_parallel_right, bundlePath_degree_centre] using reverse
  · exact e.elim
  · exact e.elim

/-- Empty mark words are legal at the two private centres and the two
exposed terminal degrees have residue zero. -/
theorem poweredColumnCycle_residue {q r : ℕ} {P : Presentation r q}
    (R : ResiduePalette P) (power period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period) :
    (∀ b, R.leftOrder ∣ (poweredColumnCycle power period).degree (.inl b)) ∧
      (poweredColumnCycleTyped power period).PrivateResidueLaw R (fun _ => []) (fun _ => []) := by
  have left := dvd_trans leftPeriod (dvd_mul_left period power)
  have right := dvd_trans rightPeriod (dvd_mul_left period power)
  refine ⟨fun b => ?_, fun i => ?_⟩
  · exact Eq.mp (congrArg (fun n => R.leftOrder ∣ n)
      (poweredColumnCycle_degree power period positive (.inl b)).symm) left
  · have degree := poweredColumnCycle_degree power period positive (.inr i)
    have divisibleLeft : R.leftOrder ∣ (poweredColumnCycle power period).degree (.inr i) :=
      degree.symm ▸ left
    have divisibleRight : R.rightOrder ∣ (poweredColumnCycle power period).degree (.inr i) :=
      degree.symm ▸ right
    split
    · exact (Nat.mod_eq_zero_of_dvd divisibleLeft).symm
    · exact (Nat.mod_eq_zero_of_dvd divisibleRight).symm

section Value

variable {L R K : Type} [Fintype L] [Fintype R] [CommSemiring K]

private theorem bundle_physicalSum (n : ℕ) (s : Bool) (A : Matrix L R K) (u v : L ⊕ R) :
    (ShoreTyped.parallelEdges n s).privateMarkedPhysicalSum A (fun _ _ => 1) u v =
      symmetricShoreTable A u v ^ n := by
  simp [ShoreTyped.privateMarkedPhysicalSum, TwoTerminal.parallelEdges, TwoTerminal.extend]

private theorem bundlePath_privateMarkedPhysicalSum
    (a b : ℕ) (A : Matrix L R K) (x y : R) :
    ((ShoreTyped.parallelEdges a true).series
      (ShoreTyped.parallelEdges b false)).privateMarkedPhysicalSum A (fun _ _ => 1)
      (.inr x) (.inr y) = ∑ i : L, A i x ^ a * A i y ^ b := by
  have unitWeight : (fun (_ : (PUnit : Type) ⊕ (Empty ⊕ Empty)) (_ : L ⊕ R) => (1 : K)) =
      Sum.elim (fun _ _ => 1) (Sum.elim (fun _ _ => 1) (fun _ _ => 1)) := by
    funext v c
    rcases v with (⟨⟩ | (e | e)) <;> rfl
  rw [unitWeight, ShoreTyped.privateMarkedPhysicalSum_series]
  simp [bundle_physicalSum, Fintype.sum_sum_type, sumColourShore, symmetricShoreTable,
    forwardShoreTable]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun z => A i x ^ a * z)
  simpa only [symmetricShoreTable, Matrix.add_apply, forwardShoreTable, Matrix.transpose_apply,
    add_zero] using bundle_physicalSum b false A (.inl i) (.inr y)

/-- The physical square is the product of the two ordered pairings
whose terms are computed by the edge bundles. -/
theorem poweredColumnCycle_privateMarkedPhysicalSum
    (power period : ℕ) (A : Matrix L R K) (x y : R) :
    (poweredColumnCycleTyped power period).privateMarkedPhysicalSum A (fun _ _ => 1)
      (.inr x) (.inr y) =
      (∑ i : L, A i x ^ (power * (period - 1)) * A i y ^ power) *
        (∑ i : L, A i y ^ (power * (period - 1)) * A i x ^ power) := by
  have unitWeight :
      (fun (_ : PoweredColumnCyclePrivate) (_ : L ⊕ R) => (1 : K)) =
      Sum.elim (fun _ _ => 1) (fun _ _ => 1) := by
    funext v c
    cases v <;> rfl
  let first := (ShoreTyped.parallelEdges (power * (period - 1)) true).series
    (ShoreTyped.parallelEdges power false)
  let second := (ShoreTyped.parallelEdges power true).series
    (ShoreTyped.parallelEdges (power * (period - 1)) false)
  change (first.parallel second).privateMarkedPhysicalSum A (fun _ _ => 1) (.inr x) (.inr y) = _
  rw [unitWeight, ShoreTyped.privateMarkedPhysicalSum_parallel]
  rw [show first.privateMarkedPhysicalSum A (fun _ _ => 1) (.inr x) (.inr y) = _ from
    bundlePath_privateMarkedPhysicalSum _ _ A x y,
    show second.privateMarkedPhysicalSum A (fun _ _ => 1) (.inr x) (.inr y) = _ from
    bundlePath_privateMarkedPhysicalSum _ _ A x y]
  apply congrArg (_ * ·)
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end Value

/-- Hermitian pairing of two entrywise powered columns. -/
def poweredColumnPairing {L R : Type} [Fintype L] (H : Matrix L R ℂ) (power : ℕ) (x y : R) :
    ℂ := ∑ i, star (H i x ^ power) * H i y ^ power

/-- The finite-order inverse bundles implement complex conjugation,
without requiring any conjugation operation in the exact field. -/
theorem poweredColumnCycle_embed {L R K : Type} [Fintype L] [Fintype R] [CommSemiring K]
    (φ : K →+* ℂ) (A : Matrix L R K) (H : Matrix L R ℂ)
    (read : ∀ i x, φ (A i x) = H i x) (power period : ℕ) (positive : 0 < period)
    (torsion : ∀ i x, H i x ^ period = 1) (x y : R) :
    φ ((poweredColumnCycleTyped power period).privateMarkedPhysicalSum A (fun _ _ => 1)
        (.inr x) (.inr y)) = poweredColumnPairing H power x y * poweredColumnPairing H power y x := by
  have inverse (i : L) (x : R) : H i x ^ (power * (period - 1)) = star (H i x ^ power) := by
    rw [pow_mul]
    apply (SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power _ period positive _).symm
    rw [← pow_mul, Nat.mul_comm power, pow_mul, torsion, one_pow]
  simp only [poweredColumnCycle_privateMarkedPhysicalSum, map_mul, map_sum, map_pow, read,
    inverse, poweredColumnPairing]

/-- Proportional powered columns contribute the squared cardinality
of the row shore. Orthogonal columns contribute zero. -/
theorem poweredColumnCycle_embed_eq_classIndicator
    {L R C K : Type} [Fintype L] [Fintype R] [CommSemiring K]
    (φ : K →+* ℂ) (A : Matrix L R K) (H : Matrix L R ℂ)
    (read : ∀ i x, φ (A i x) = H i x) (power period : ℕ) (positive : 0 < period)
    (torsion : ∀ i x, H i x ^ period = 1) (classOf : R → C)
    (proportional : ∀ x y, classOf x = classOf y →
      ∃ ratio : ℂ, ratio ∈ unitary ℂ ∧ ∀ i, H i y ^ power = ratio * H i x ^ power)
    (orthogonal : ∀ x y, classOf x ≠ classOf y → poweredColumnPairing H power x y = 0)
    (x y : R) :
    φ ((poweredColumnCycleTyped power period).privateMarkedPhysicalSum A (fun _ _ => 1)
        (.inr x) (.inr y)) = if classOf x = classOf y then (Fintype.card L : ℂ) ^ 2 else 0 := by
  rw [poweredColumnCycle_embed φ A H read power period positive torsion]
  by_cases same : classOf x = classOf y
  · obtain ⟨ratio, unit, entries⟩ := proportional x y same
    have each (i : L) : star (H i x ^ power) * H i x ^ power = 1 := by
      rw [star_pow, ← mul_pow]
      have norm := Complex.norm_eq_one_of_pow_eq_one (torsion i x) positive.ne'
      have conjugate : star (H i x) * H i x = 1 := by
        change (starRingEnd ℂ) (H i x) * H i x = 1
        rw [← Complex.inv_eq_conj norm, inv_mul_cancel₀]
        exact fun zero => by rw [zero, norm_zero] at norm; exact zero_ne_one norm
      rw [conjugate, one_pow]
    have pair : poweredColumnPairing H power x y = (Fintype.card L : ℂ) * ratio := by
      unfold poweredColumnPairing
      calc
        _ = ∑ _i : L, ratio := by
          apply Finset.sum_congr rfl
          intro i _
          rw [entries i, ← mul_left_comm ratio, each i, mul_one]
        _ = _ := by simp
    have reverse : poweredColumnPairing H power y x = star (poweredColumnPairing H power x y) := by
      simp only [poweredColumnPairing, star_sum, star_mul, star_star]
    rw [ite_eq_left same, reverse, pair, star_mul]
    have cast : star (Fintype.card L : ℂ) = (Fintype.card L : ℂ) := by simp
    rw [cast]
    have normRatio := Unitary.mul_star_self_of_mem unit
    calc
      _ = ((Fintype.card L : ℂ) * (Fintype.card L : ℂ)) * (ratio * star ratio) := by ring
      _ = _ := by rw [normRatio, mul_one, pow_two]
  · rw [ite_eq_right same, orthogonal x y same, zero_mul]

end SymPlGH.TwoSorted
