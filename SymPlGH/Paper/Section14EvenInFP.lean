module

public import SymPlGH.Paper.FiniteType.Evaluators
public import SymPlGH.Structure.Primary.RootedEntrance

/-!
# Theorems 14.1 and 15.1 without a condition on the field

A two-power cyclic datum of finite type (a closed weighted Hadamard matrix whose entries have
two-power order) has its value in FP, with no condition on the field of its frame. Its value
reduces to the residue language of its local palette, and that language reduces to a two-power
cyclic datum over an extension with a conjugation and the square roots, which is even or has a
weight at an odd degree; the evaluators of Theorems 14.1 and 15.1 at such a frame finish.

* `FramedCyclicPresentation.valueInFP_of_twoPower`: every two-power cyclic datum of finite type
  is in FP.
* `evenCyclicEvaluators`: Theorem 14.1, the even case, with no condition on the field.
* `oddWeightCyclicEvaluators`: Theorem 15.1, a nonzero product of weights of one side whose
  degrees add up to `1`, with no further condition.
* `oddCyclicEvaluators`: Theorem 15.1 in the form of `OddCyclicEvaluators`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EvenInFP

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget
open SymPlGH.TwoSorted.TwinPhaseCompletionData (HasLocalTagOneWord HasUnmarkedOddLeaf)

/-- A cyclic datum has at least one colour: its root `√q` is nonzero. -/
theorem FramedCyclicPresentation.colours_pos {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {frame : FramedProductData P R} {period : ℕ} (C : FramedCyclicPresentation frame period) :
    0 < q := by
  rcases Nat.eq_zero_or_pos q with zero | positive
  · exfalso
    have read := C.readRoot
    have vanish : ((Real.sqrt (q : ℝ) : ℝ) : ℂ) = 0 := by
      rw [zero, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero]
    rw [vanish] at read
    exact C.rootNonzero ((map_eq_zero _).mp read)
  · exact positive

/-- **Every two-power cyclic datum of finite type is in FP**, with no condition on the field
of its frame (Theorems 14.1 and 15.1). -/
theorem FramedCyclicPresentation.valueInFP_of_twoPower {q : ℕ} {P : Presentation q q}
    {R : ResiduePalette P} {frame : FramedProductData P R} {s : ℕ}
    (C : FramedCyclicPresentation frame (2 ^ s)) (raw : C.HasFiniteRawType) : C.ValueInFP := by
  have positive : 0 < q := FramedCyclicPresentation.colours_pos C
  let roots : ProductRootResources frame.presentation :=
    ⟨C.tagPeriod, C.tag_period_positive, C.leftRoots, C.tagPeriod, C.tag_period_positive, C.rightRoots⟩
  have finite (n : ℕ) (word : Fin n → Bool) :
      (unmarkedRays (FramedCyclicPresentation.localPalette frame (2 ^ s)) word).Finite :=
    (unmarkedRays_finite_iff_all_charges _ word).mpr (C.finiteRawType_iff_local.mp raw n word)
  obtain ⟨L, embed, _, conj, sqrts, frame', s', cyclic, orders, raw', ⟨query⟩, branch⟩ :=
    exists_paidDyadicProductCyclicFrame_atRoots (R := FramedCyclicPresentation.localPalette frame (2 ^ s))
      roots positive (C.local_isHadamard positive) finite s
      (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) C.entryPeriodic
  have atRoots : frame'.ConjugationRoots := ⟨conj, sqrts⟩
  have solve : cyclic.ValueInFP := by
    rcases branch with ⟨word, outlet⟩ | evenDatum
    · exact SymPlGH.Paper.FiniteType.oddCyclicEvaluatorsAtRoots cyclic raw' word outlet atRoots orders
    · exact SymPlGH.Paper.FiniteType.evenCyclicEvaluatorsAtRoots cyclic evenDatum raw' atRoots
  exact C.toLocalFiniteQuery.fp_of_targetFP (query.fp_of_targetFP solve)

/-- **Theorem 14.1** (the even case is in FP): an even two-power cyclic datum of finite type
(a closed even weighted Hadamard matrix whose entries have two-power order, of finite type)
has its value on planar instances computable in polynomial time. -/
theorem evenCyclicEvaluators : SymPlGH.Evaluation.Sorted.EvenCyclicEvaluators := by
  intro q P R frame period C even raw
  obtain ⟨a, rfl⟩ := even.entryPower
  exact FramedCyclicPresentation.valueInFP_of_twoPower C raw

/-- **Theorem 15.1** (a weight at an odd degree: in FP): a two-power cyclic datum of finite type
(a closed weighted Hadamard matrix of finite type whose entries have two-power order) in which
some product of weights of one side whose degrees add up to `1` is nonzero has its value on
planar instances computable in polynomial time. -/
theorem oddWeightCyclicEvaluators {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {frame : FramedProductData P R} {s : ℕ} (C : FramedCyclicPresentation frame (2 ^ s))
    (raw : C.HasFiniteRawType)
    (_word : HasLocalTagOneWord (FramedCyclicPresentation.localPalette frame (2 ^ s))) :
    C.ValueInFP :=
  FramedCyclicPresentation.valueInFP_of_twoPower C raw

/-- Theorem 15.1 in the form of `OddCyclicEvaluators`. -/
theorem oddCyclicEvaluators : SymPlGH.TwoSorted.OddCyclicEvaluators :=
  fun C raw _ _ => FramedCyclicPresentation.valueInFP_of_twoPower C raw

end SymPlGH.Paper.EvenInFP
