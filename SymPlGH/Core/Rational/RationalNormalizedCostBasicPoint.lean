module

public import SymPlGH.Core.Rational.RationalNormalizedSmallWitness

/-!
# Cost nonincreasing support reduction for normalized rational systems

A feasible point can be moved to one with independent positive
columns while preserving every equation and without increasing any
supplied linear cost. This is the basic-point reduction used to bound
a positive optimum in a phase-I rational LP.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

private theorem exists_positive_of_sum_zero
    {n : ℕ} (v : Fin n → ℚ)
    (hsum : ∑ j, v j = 0)
    (hne : ∃ j, v j ≠ 0) :
    ∃ j, 0 < v j := by
  by_contra h
  have hnonneg : ∀ j, 0 ≤ -v j := by
    intro j
    exact neg_nonneg.mpr (le_of_not_gt (by
      intro hj
      exact h ⟨j, hj⟩))
  have hsumNeg : (∑ j, -v j) = 0 := by
    simpa only [Finset.sum_neg_distrib, hsum, neg_zero]
  have hallzero :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun j => -v j)
      (by simp [hnonneg])).mp hsumNeg
  obtain ⟨j, hj⟩ := hne
  exact hj (neg_eq_zero.mp
    (hallzero j (Finset.mem_univ j)))

/-- A null direction with nonpositive cost derivative reduces the
positive support without increasing linear cost. -/
theorem rationalNormalized_costedSupportReductionStep
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (x cost v : Fin n → ℚ)
    (hx : ∀ j, 0 ≤ x j)
    (hsolve : A *ᵥ x = b)
    (hvrows : ∀ row : Fin m,
      ∑ j : Fin n, A row j * v j = 0)
    (hvsum : ∑ j : Fin n, v j = 0)
    (hvsupport : ∀ j, x j = 0 → v j = 0)
    (hvnonzero : ∃ j, v j ≠ 0)
    (hcost : (∑ j : Fin n, cost j * v j) ≤ 0) :
    ∃ y : Fin n → ℚ,
      (∀ j, 0 ≤ y j) ∧
      A *ᵥ y = b ∧
      (∑ j : Fin n, cost j * y j) ≤
        ∑ j : Fin n, cost j * x j ∧
      (rationalPositiveSupport y).card <
        (rationalPositiveSupport x).card := by
  classical
  obtain ⟨chosen, hvchosen⟩ :=
    exists_positive_of_sum_zero v hvsum hvnonzero
  have hxchosen : 0 < x chosen := by
    have hne : x chosen ≠ 0 := by
      intro hz
      exact (ne_of_gt hvchosen) (hvsupport chosen hz)
    exact (hx chosen).lt_of_ne hne.symm
  obtain ⟨t, ht, hy, _, hkill, hzero⟩ :=
    rationalNormalized_supportReductionStep x v chosen
      hx hxchosen hvsum hvsupport hvnonzero hvchosen.le
  let y : Fin n → ℚ := fun j => x j + t * v j
  have hsubset : rationalPositiveSupport y ⊆
      rationalPositiveSupport x := by
    intro j hj
    have hyj : 0 < y j :=
      (mem_rationalPositiveSupport y j).mp hj
    by_contra hxj
    have hxzero : x j = 0 := by
      exact le_antisymm (le_of_not_gt
        (by simpa only [mem_rationalPositiveSupport] using hxj))
        (hx j)
    exact (ne_of_gt hyj) (hzero j hxzero)
  obtain ⟨killed, hkilled, hkilledZero⟩ := hkill
  have hstrict : rationalPositiveSupport y ⊂
      rationalPositiveSupport x := by
    apply (Finset.ssubset_iff_of_subset hsubset).mpr
    refine ⟨killed, (mem_rationalPositiveSupport x killed).mpr
      hkilled, ?_⟩
    exact (mem_rationalPositiveSupport y killed).not.mpr
      (by simp [y, hkilledZero])
  refine ⟨y, hy,
    (rationalMatrix_mulVec_perturbation A x v t hvrows).trans
      hsolve, ?_, Finset.card_lt_card hstrict⟩
  have hcostEq :
      (∑ j : Fin n, cost j * y j) =
        (∑ j : Fin n, cost j * x j) +
          t * (∑ j : Fin n, cost j * v j) := by
    change (∑ j : Fin n, cost j * (x j + t * v j)) = _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hcostEq]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hcost]

/-- If the positive columns of a feasible point are dependent, one
can shrink its support while preserving feasibility and not
increasing a supplied linear cost. -/
theorem rationalNormalized_dependentSupport_costedShrink
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (unitRow : Fin m)
    (x cost : Fin n → ℚ)
    (hunit : ∀ j, A unitRow j = 1)
    (hx : ∀ j, 0 ≤ x j)
    (hsolve : A *ᵥ x = b)
    (hdependent : ¬ LinearIndepOn ℚ
      (fun j : Fin n => fun r : Fin m => A r j)
      (rationalPositiveSupport x)) :
    ∃ y : Fin n → ℚ,
      (∀ j, 0 ≤ y j) ∧
      A *ᵥ y = b ∧
      (∑ j : Fin n, cost j * y j) ≤
        ∑ j : Fin n, cost j * x j ∧
      (rationalPositiveSupport y).card <
        (rationalPositiveSupport x).card := by
  classical
  obtain ⟨v, hvrows, hvsum, hvsupport, hvnonzero⟩ :=
    rationalNormalized_kernelDirection_of_dependentSupport
      A x unitRow hunit hdependent
  by_cases hcost : (∑ j : Fin n, cost j * v j) ≤ 0
  · exact rationalNormalized_costedSupportReductionStep
      A b x cost v hx hsolve hvrows hvsum hvsupport
      hvnonzero hcost
  · let w : Fin n → ℚ := fun j => -v j
    have hwrows : ∀ row : Fin m,
        ∑ j : Fin n, A row j * w j = 0 := by
      intro row
      have h := congrArg Neg.neg (hvrows row)
      simpa only [w, mul_neg, ← Finset.sum_neg_distrib,
        neg_zero] using h
    have hwsum : (∑ j : Fin n, w j) = 0 := by
      simpa only [w, Finset.sum_neg_distrib, hvsum, neg_zero]
    have hwsupport : ∀ j, x j = 0 → w j = 0 := by
      intro j hj
      simp [w, hvsupport j hj]
    have hwnonzero : ∃ j, w j ≠ 0 := by
      obtain ⟨j, hj⟩ := hvnonzero
      exact ⟨j, neg_ne_zero.mpr hj⟩
    have hwcost : (∑ j : Fin n, cost j * w j) ≤ 0 := by
      have hneg :
          (∑ j : Fin n, cost j * w j) =
            -(∑ j : Fin n, cost j * v j) := by
        simp only [w, mul_neg, ← Finset.sum_neg_distrib]
      rw [hneg]
      exact neg_nonpos.mpr (le_of_not_ge hcost)
    exact rationalNormalized_costedSupportReductionStep
      A b x cost w hx hsolve hwrows hwsum hwsupport
      hwnonzero hwcost

/-- Every feasible normalized rational point has a feasible
independent-support point with no greater linear cost. -/
theorem rationalNormalized_exists_independentSupport_cost_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (unitRow : Fin m)
    (x cost : Fin n → ℚ)
    (hunit : ∀ j, A unitRow j = 1)
    (hx : ∀ j, 0 ≤ x j)
    (hsolve : A *ᵥ x = b) :
    ∃ y : Fin n → ℚ,
      (∀ j, 0 ≤ y j) ∧
      A *ᵥ y = b ∧
      (∑ j : Fin n, cost j * y j) ≤
        ∑ j : Fin n, cost j * x j ∧
      LinearIndepOn ℚ
        (fun j : Fin n => fun r : Fin m => A r j)
        (rationalPositiveSupport y) := by
  classical
  let Good : ℕ → Prop := fun size =>
    ∃ y : Fin n → ℚ,
      (∀ j, 0 ≤ y j) ∧ A *ᵥ y = b ∧
      (∑ j : Fin n, cost j * y j) ≤
        ∑ j : Fin n, cost j * x j ∧
      (rationalPositiveSupport y).card = size
  have hex : ∃ size, Good size :=
    ⟨(rationalPositiveSupport x).card,
      x, hx, hsolve, le_refl _, rfl⟩
  let least := Nat.find hex
  obtain ⟨y, hy, hysolve, hycost, hycard⟩ :=
    Nat.find_spec hex
  refine ⟨y, hy, hysolve, hycost, ?_⟩
  by_contra hdependent
  obtain ⟨z, hz, hzsolve, hzcost, hsmaller⟩ :=
    rationalNormalized_dependentSupport_costedShrink
      A b unitRow y cost hunit hy hysolve hdependent
  have hzGood : Good (rationalPositiveSupport z).card :=
    ⟨z, hz, hzsolve, hzcost.trans hycost, rfl⟩
  have hminimal : least ≤ (rationalPositiveSupport z).card :=
    Nat.find_min' hex hzGood
  omega

/-- Feasible points with the same independent positive support have
the same coordinates. -/
theorem rationalNormalized_independentSupport_unique
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (x y : Fin n → ℚ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hxsolve : A *ᵥ x = b) (hysolve : A *ᵥ y = b)
    (hsupport : rationalPositiveSupport x =
      rationalPositiveSupport y)
    (hind : LinearIndepOn ℚ
      (fun j : Fin n => fun r : Fin m => A r j)
      (rationalPositiveSupport x)) :
    x = y := by
  classical
  let s := rationalPositiveSupport x
  have houtside (j : Fin n) (hj : j ∉ s) :
      x j = 0 ∧ y j = 0 := by
    have hnotx : ¬ 0 < x j := by
      simpa only [s, mem_rationalPositiveSupport] using hj
    have hnoty : ¬ 0 < y j := by
      have hj' : j ∉ rationalPositiveSupport y := by
        simpa only [← hsupport] using hj
      simpa only [mem_rationalPositiveSupport] using hj'
    exact ⟨le_antisymm (le_of_not_gt hnotx) (hx j),
      le_antisymm (le_of_not_gt hnoty) (hy j)⟩
  have hlin :
      (∑ j ∈ s, (x j - y j) •
        (fun r : Fin m => A r j)) = 0 := by
    ext row
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    have hfull :
        (∑ j : Fin n, (x j - y j) * A row j) = 0 := by
      calc
        _ = (∑ j : Fin n, A row j * x j) -
              (∑ j : Fin n, A row j * y j) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by
          have hxe := congrFun hxsolve row
          have hye := congrFun hysolve row
          change (∑ j : Fin n, A row j * x j) = b row at hxe
          change (∑ j : Fin n, A row j * y j) = b row at hye
          rw [hxe, hye]
          ring
    have hrestrict :
        (∑ j ∈ s, (x j - y j) * A row j) =
          ∑ j : Fin n, (x j - y j) * A row j := by
      apply Finset.sum_subset
        (Finset.filter_subset
          (s := (Finset.univ : Finset (Fin n)))
          (p := fun j => 0 < x j)) ?_
      intro j _ hj
      have hj' : j ∉ s := hj
      obtain ⟨hxj, hyj⟩ := houtside j hj'
      simp [hxj, hyj]
    rw [hrestrict]
    exact hfull
  have hzero :=
    (linearIndepOn_iff'.mp hind) s
      (fun j => x j - y j) (by intro j hj; exact hj) hlin
  funext j
  by_cases hj : j ∈ s
  · have := hzero j hj
    linarith
  · obtain ⟨hxj, hyj⟩ := houtside j hj
    rw [hxj, hyj]

/-- Any nonempty normalized rational system has a basic feasible
point minimizing an arbitrary rational linear cost over all feasible
points. The argument uses finiteness of independent supports. -/
theorem rationalNormalized_exists_minCost_basicPoint
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (unitRow : Fin m)
    (cost : Fin n → ℚ)
    (hunit : ∀ j, A unitRow j = 1)
    (hne : ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) :
    ∃ y : Fin n → ℚ,
      (∀ j, 0 ≤ y j) ∧
      A *ᵥ y = b ∧
      LinearIndepOn ℚ
        (fun j : Fin n => fun r : Fin m => A r j)
        (rationalPositiveSupport y) ∧
      ∀ x : Fin n → ℚ,
        (∀ j, 0 ≤ x j) →
        A *ᵥ x = b →
          (∑ j : Fin n, cost j * y j) ≤
            ∑ j : Fin n, cost j * x j := by
  classical
  let Basic : Type := {y : Fin n → ℚ //
    (∀ j, 0 ≤ y j) ∧ A *ᵥ y = b ∧
      LinearIndepOn ℚ
        (fun j : Fin n => fun r : Fin m => A r j)
        (rationalPositiveSupport y)}
  have hsupportInjective :
      Function.Injective
        (fun z : Basic => rationalPositiveSupport z.1) := by
    intro x y hsame
    apply Subtype.ext
    exact rationalNormalized_independentSupport_unique
      A b x.1 y.1 x.2.1 y.2.1 x.2.2.1 y.2.2.1
      hsame x.2.2.2
  letI : Finite Basic :=
    Finite.of_injective
      (fun z : Basic => rationalPositiveSupport z.1)
      hsupportInjective
  letI : Fintype Basic := Fintype.ofFinite Basic
  obtain ⟨x, hx, hxsolve⟩ := hne
  obtain ⟨z, hz, hzsolve, _, hzind⟩ :=
    rationalNormalized_exists_independentSupport_cost_le
      A b unitRow x cost hunit hx hxsolve
  have hbasicNonempty : (Finset.univ : Finset Basic).Nonempty :=
    ⟨⟨z, hz, hzsolve, hzind⟩, Finset.mem_univ _⟩
  obtain ⟨best, _, hbest⟩ :=
    Finset.exists_min_image
      (Finset.univ : Finset Basic)
      (fun w : Basic => ∑ j : Fin n, cost j * w.1 j)
      hbasicNonempty
  refine ⟨best.1, best.2.1, best.2.2.1, best.2.2.2,
    ?_⟩
  intro x hx hxsolve
  obtain ⟨z, hz, hzsolve, hzcost, hzind⟩ :=
    rationalNormalized_exists_independentSupport_cost_le
      A b unitRow x cost hunit hx hxsolve
  have hle :=
    hbest (⟨z, hz, hzsolve, hzind⟩ : Basic)
      (Finset.mem_univ _)
  exact hle.trans hzcost

/-- Every coordinate of a feasible independent-support point has a
quadratic bit bound in the complete augmented rational source. -/
theorem rationalNormalized_basicPoint_coordinate_bitSize_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℚ)
    (hy : ∀ j, 0 ≤ y j)
    (hysolve : A *ᵥ y = b)
    (hyindependent : LinearIndepOn ℚ
      (fun j : Fin n => fun r : Fin m => A r j)
      (rationalPositiveSupport y))
    (j : Fin n) :
    ratBitEncoding.size (y j) ≤
      128 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2 := by
  classical
  let support := rationalPositiveSupport y
  let e : Fin support.card ≃ support :=
    (Finset.equivFin support).symm
  let columns : Fin support.card → Fin n :=
    fun k => (e k).val
  let selected : Fin support.card → ℚ :=
    fun k => y (columns k)
  have hcols : LinearIndependent ℚ
      (fun k : Fin support.card =>
        fun r : Fin m => A r (columns k)) := by
    have hli : LinearIndependent ℚ
        (fun k : support => fun r : Fin m => A r k) :=
      hyindependent
    exact hli.comp e e.injective
  have hselectedSolve : ∀ r : Fin m,
      ∑ k : Fin support.card,
        A r (columns k) * selected k = b r := by
    intro r
    have hfull := congrFun hysolve r
    change (∑ k : Fin n, A r k * y k) = b r at hfull
    have hsupport :
        (∑ k : Fin n, A r k * y k) =
          ∑ k ∈ support, A r k * y k := by
      apply (Finset.sum_subset (Finset.filter_subset
        (s := (Finset.univ : Finset (Fin n)))
        (p := fun k => 0 < y k)) ?_).symm
      intro k _ hk
      have hnot : ¬ 0 < y k := by
        intro hp
        exact hk ((mem_rationalPositiveSupport y k).mpr hp)
      have hzero : y k = 0 :=
        le_antisymm (le_of_not_gt hnot) (hy k)
      simp [hzero]
    rw [hsupport] at hfull
    have hsum :
        (∑ k : Fin support.card,
          A r (columns k) * selected k) =
            ∑ k ∈ support, A r k * y k := by
      calc
        (∑ k : Fin support.card,
          A r (columns k) * selected k) =
            ∑ t : support, A r t * y t := by
          apply Fintype.sum_equiv e
          intro k
          rfl
        _ = ∑ k ∈ support, A r k * y k := by
          rw [← support.sum_attach]
          simp
    rw [hsum]
    exact hfull
  by_cases hj : j ∈ support
  · let index : Fin support.card := e.symm ⟨j, hj⟩
    have hcolumn : columns index = j := by
      simp [columns, index]
    have hsize :=
      rationalAugmented_independentColumns_coordinate_bitSize_le
        A b columns selected hcols hselectedSolve index
    simpa only [selected, hcolumn] using hsize
  · have hnot : ¬ 0 < y j := by
      intro hp
      exact hj ((mem_rationalPositiveSupport y j).mpr hp)
    have hzero : y j = 0 :=
      le_antisymm (le_of_not_gt hnot) (hy j)
    rw [hzero]
    have hzeroSize : ratBitEncoding.size (0 : ℚ) ≤ 128 := by
      decide
    have hbase : 1 ≤
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2 := by
      have hpos : 0 <
          ((listBitEncoding
            (listBitEncoding ratBitEncoding)).size
              (List.ofFn fun row : Fin m =>
                List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2 := by
        positivity
      omega
    omega

/-- A positive coordinate of an independent-support feasible point
itself satisfies the selected-minor source gap. -/
theorem rationalNormalized_basicPoint_positiveCoordinate_lower_bound
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℚ)
    (hy : ∀ j, 0 ≤ y j)
    (hysolve : A *ᵥ y = b)
    (hyindependent : LinearIndepOn ℚ
      (fun j : Fin n => fun r : Fin m => A r j)
      (rationalPositiveSupport y))
    (chosen : Fin n) (hchosen : 0 < y chosen) :
    (1 : ℚ) / (2 ^ (8 *
      ((listBitEncoding
        (listBitEncoding ratBitEncoding)).size
          (List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2) : ℕ) ≤
      y chosen := by
  classical
  let support := rationalPositiveSupport y
  let e : Fin support.card ≃ support :=
    (Finset.equivFin support).symm
  let columns : Fin support.card → Fin n :=
    fun j => (e j).val
  let selected : Fin support.card → ℚ :=
    fun j => y (columns j)
  have hchosenMem : chosen ∈ support :=
    (mem_rationalPositiveSupport y chosen).mpr hchosen
  let chosenIndex : Fin support.card :=
    e.symm ⟨chosen, hchosenMem⟩
  have hchosenEq : columns chosenIndex = chosen := by
    simp [columns, chosenIndex]
  have hcols : LinearIndependent ℚ
      (fun j : Fin support.card =>
        fun r : Fin m => A r (columns j)) := by
    have hli : LinearIndependent ℚ
        (fun j : support => fun r : Fin m => A r j) :=
      hyindependent
    exact hli.comp e e.injective
  have hselectedSolve : ∀ r : Fin m,
      ∑ j : Fin support.card,
        A r (columns j) * selected j = b r := by
    intro r
    have hfull := congrFun hysolve r
    change (∑ j : Fin n, A r j * y j) = b r at hfull
    have hsupport :
        (∑ j : Fin n, A r j * y j) =
          ∑ j ∈ support, A r j * y j := by
      apply (Finset.sum_subset
        (Finset.filter_subset
          (s := (Finset.univ : Finset (Fin n)))
          (p := fun j => 0 < y j)) ?_).symm
      intro j _ hj
      have hnot : ¬ 0 < y j := by
        intro hp
        exact hj ((mem_rationalPositiveSupport y j).mpr hp)
      have hzero : y j = 0 :=
        le_antisymm (le_of_not_gt hnot) (hy j)
      simp [hzero]
    rw [hsupport] at hfull
    have hsum :
        (∑ j : Fin support.card,
          A r (columns j) * selected j) =
            ∑ j ∈ support, A r j * y j := by
      calc
        (∑ j : Fin support.card,
          A r (columns j) * selected j) =
            ∑ t : support, A r t * y t := by
          apply Fintype.sum_equiv e
          intro j
          rfl
        _ = ∑ j ∈ support, A r j * y j := by
          rw [← support.sum_attach]
          simp
    rw [hsum]
    exact hfull
  have hgap :=
    rationalAugmented_independentColumns_positive_lower_bound
      A b columns selected hcols hselectedSolve
        chosenIndex
        (by simpa [selected, hchosenEq] using hchosen)
  simpa [selected, hchosenEq] using hgap

/-- The minimizer can be chosen with every coordinate's exact output
word bounded by the source word. -/
theorem rationalNormalized_exists_minCost_sourceBounded
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (unitRow : Fin m)
    (cost : Fin n → ℚ)
    (hunit : ∀ j, A unitRow j = 1)
    (hne : ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) :
    ∃ y : Fin n → ℚ,
      (∀ j, 0 ≤ y j) ∧
      A *ᵥ y = b ∧
      (∀ x : Fin n → ℚ,
        (∀ j, 0 ≤ x j) →
        A *ᵥ x = b →
          (∑ j : Fin n, cost j * y j) ≤
            ∑ j : Fin n, cost j * x j) ∧
      ∀ j : Fin n,
        ratBitEncoding.size (y j) ≤
          128 *
            ((listBitEncoding
              (listBitEncoding ratBitEncoding)).size
                (List.ofFn fun row : Fin m =>
                  List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2 := by
  obtain ⟨y, hy, hsolve, hind, hmin⟩ :=
    rationalNormalized_exists_minCost_basicPoint
      A b unitRow cost hunit hne
  exact ⟨y, hy, hsolve, hmin,
    rationalNormalized_basicPoint_coordinate_bitSize_le
      A b y hy hsolve hind⟩

end SymPlGH.Core
