module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneBitFlipMismatch

/-!
# Both values of an antipodal unary factor

After deleting one port of a two-port primitive block with a
nonzero normalized unary, the surviving factor has one port and an
antipodal anchor. Thus both of its Boolean entries are nonzero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- In a nonzero product of unaries, a coordinate whose unary has
both values nonzero may be changed to any Boolean value. -/
theorem caiFuSingletonFactorProduct_replace_nonzero
    {K Port : Type} [Field K] [Fintype Port]
    (unary : Port → Fin 2 → K)
    (bits : Port → Fin 2)
    (hvalue : caiFuSingletonFactorProduct unary bits ≠ 0)
    (pivot : Port)
    (hpivot : ∀ state : Fin 2, unary pivot state ≠ 0)
    (replacement : Fin 2) :
    caiFuSingletonFactorProduct unary
      (Function.update bits pivot replacement) ≠ 0 := by
  classical
  unfold caiFuSingletonFactorProduct at hvalue ⊢
  apply Finset.prod_ne_zero_iff.mpr
  intro port _
  by_cases hport : port = pivot
  · subst port
    simpa using hpivot replacement
  · have hold :=
      (Finset.prod_ne_zero_iff.mp hvalue)
        port (Finset.mem_univ port)
    simpa [Function.update, hport] using hold

/-- A genuine antipodal anchor on a singleton port set forces both
constant Boolean assignments to have nonzero values. -/
theorem caiFuSingletonAnchor_bothValues
    {K Port : Type} [Zero K]
    (factor : (Port → Fin 2) → K)
    (pivot : Port)
    (hunique : ∀ port : Port, port = pivot)
    (hanchor : CaiFuAntipodalTwoPointAnchor factor) :
    factor (fun _ => 0) ≠ 0 ∧
      factor (fun _ => 1) ≠ 0 := by
  obtain ⟨alpha, beta, hantipodal,
    _, halpha, hbeta, _⟩ := hanchor
  have hconstant (bits : Port → Fin 2) :
      bits = (fun _ => bits pivot) := by
    funext port
    rw [hunique port]
  have hα := hconstant alpha
  have hβ := hconstant beta
  have hne := hantipodal pivot
  have hcases : alpha pivot = 0 ∨
      alpha pivot = 1 := by omega
  rcases hcases with hzero | hone
  · have hbetaOne : beta pivot = 1 := by omega
    have hαzero : alpha = (fun _ => 0) := by
      rw [hα, hzero]
    have hβone : beta = (fun _ => 1) := by
      rw [hβ, hbetaOne]
    constructor
    · simpa only [hαzero] using halpha
    · simpa only [hβone] using hbeta
  · have hbetaZero : beta pivot = 0 := by omega
    have hαone : alpha = (fun _ => 1) := by
      rw [hα, hone]
    have hβzero : beta = (fun _ => 0) := by
      rw [hβ, hbetaZero]
    constructor
    · simpa only [hβzero] using hbeta
    · simpa only [hαone] using halpha

/-- For an old primitive block consisting of the deleted port and
one survivor, a nonzero unary deletion leaves a unary factor with
both entries nonzero. -/
theorem CaiFuPrimitivePresentation.deletePairBlock_bothValues
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : presentation.partition.r survivor removed)
    (hclass : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed ∨ port = survivor)
    (weight : K) (hweight : weight ≠ 0) :
    let restricted := caiFuRestrictedPartition
      presentation.partition removed
    let selected : Quotient restricted :=
      Quotient.mk restricted ⟨survivor, hsurvivor⟩
    presentation.deletedFactor removed weight selected
        (fun _ => 0) ≠ 0 ∧
      presentation.deletedFactor removed weight selected
        (fun _ => 1) ≠ 0 := by
  classical
  let restricted := caiFuRestrictedPartition
    presentation.partition removed
  let selected : Quotient restricted :=
    Quotient.mk restricted ⟨survivor, hsurvivor⟩
  have hselected : caiFuRestrictedQuotientMap
      presentation.partition removed selected =
        Quotient.mk presentation.partition removed :=
    Quotient.sound hrelated
  have hanchor : CaiFuAntipodalTwoPointAnchor
      (presentation.deletedFactor removed weight selected) := by
    simpa only [CaiFuPrimitivePresentation.deletedFactor,
      hselected, dite_true] using
      presentation.selectedDeletedFactor_anchor
        removed survivor hsurvivor hrelated
        weight hweight selected hselected
  let pivot : caiFuPartitionPorts restricted selected :=
    ⟨⟨survivor, hsurvivor⟩, rfl⟩
  have hunique : ∀ port :
      caiFuPartitionPorts restricted selected,
      port = pivot := by
    intro port
    exact caiFuRestrictedSelectedBlock_singleton_of_pair
      presentation.partition removed survivor
      hclass selected hselected port pivot
  exact caiFuSingletonAnchor_bothValues
    (presentation.deletedFactor removed weight selected)
    pivot hunique hanchor

end SymPlGH.Bridge
