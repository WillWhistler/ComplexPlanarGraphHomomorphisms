module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMiddleStarScaledActual

/-!
# Place an arbitrary retained tail port in the middle-star schedule

An original right row has one distinguished first physical port and
an ordered tail `Fin n`. For any selected tail port, its position is
the number of ports before it; the remaining ports form the suffix.
The resulting finite casts preserve the original physical order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Number of physical tail ports after a selected one. -/
def middleStarSplitAfter {n : ℕ} (selected : Fin n) : ℕ :=
  n - (selected.val + 1)

/-- A selected tail port splits its physical row into before,
selected, and after blocks without changing the arity. -/
theorem middleStarSplit_tailCount {n : ℕ}
    (selected : Fin n) :
    middleStarTailCount selected.val
      (middleStarSplitAfter selected) = n := by
  dsimp [middleStarTailCount, middleStarSplitAfter]
  have h := selected.isLt
  omega

/-- The split tail list has the same positions as the original
tail list, in the same order. -/
def middleStarSplitTailEquiv {n : ℕ}
    (selected : Fin n) :
    Fin (middleStarTailCount selected.val
      (middleStarSplitAfter selected)) ≃ Fin n :=
  finCongr (middleStarSplit_tailCount selected)

/-- The tail equivalence sends the surviving tail slot to the selected port. -/
@[simp] theorem middleStarSplit_tailEquiv_selected
    {n : ℕ} (selected : Fin n) :
    middleStarSplitTailEquiv selected
      (middleStarTailSurvivor selected.val
        (middleStarSplitAfter selected)) = selected := by
  apply Fin.ext
  rfl

/-- The complete physical source row has one first port followed
by the unchanged tail order. -/
theorem middleStarSplit_fullCount {n : ℕ}
    (selected : Fin n) :
    (selected.val + 2) + middleStarSplitAfter selected =
      n + 1 := by
  dsimp [middleStarSplitAfter]
  have h := selected.isLt
  omega

/-- The positions of the middle-star split are the positions of `Fin (n + 1)`. -/
def middleStarSplitFullEquiv {n : ℕ}
    (selected : Fin n) :
    Fin ((selected.val + 2) +
      middleStarSplitAfter selected) ≃ Fin (n + 1) :=
  finCongr (middleStarSplit_fullCount selected)

/-- The full equivalence sends the first slot to `0`. -/
@[simp] theorem middleStarSplit_fullEquiv_first
    {n : ℕ} (selected : Fin n) :
    middleStarSplitFullEquiv selected
      (middleStarFirst selected.val
        (middleStarSplitAfter selected)) = 0 := by
  apply Fin.ext
  rfl

/-- The full equivalence sends a tail slot to the successor of its tail position. -/
@[simp] theorem middleStarSplit_fullEquiv_tail
    {n : ℕ} (selected : Fin n)
    (tail : Fin (middleStarTailCount selected.val
      (middleStarSplitAfter selected))) :
    middleStarSplitFullEquiv selected
      (middleStarTailSlot selected.val
        (middleStarSplitAfter selected) tail) =
      (middleStarSplitTailEquiv selected tail).succ := by
  apply Fin.ext
  rfl

/-- Read the original tail assignment after the order-preserving
split cast. -/
def middleStarSplitOriginal
    {K : Type} [Field K] {n : ℕ}
    (selected : Fin n)
    (original : Fin 2 → (Fin n → Fin 2) → K) :
    Fin 2 →
      (Fin (middleStarTailCount selected.val
        (middleStarSplitAfter selected)) → Fin 2) → K :=
  fun first bits => original first
    (fun tail => bits
      ((middleStarSplitTailEquiv selected).symm tail))

/-- Reinterpreting the standard middle-star source through the
split cast reads exactly the original physical source row. -/
theorem middleStarSplit_standardSource
    {K : Type} [Field K] {n : ℕ}
    (selected : Fin n)
    (original : Fin 2 → (Fin n → Fin 2) → K)
    (bits : Fin (n + 1) → Fin 2) :
    middleStarStandardSource selected.val
        (middleStarSplitAfter selected)
        (middleStarSplitOriginal selected original)
        (bits ∘ (middleStarSplitFullEquiv selected)) =
      original (bits 0)
        (fun tail => bits tail.succ) := by
  unfold middleStarStandardSource
    middleStarSplitOriginal
  simp only [Function.comp_apply]
  rw [middleStarSplit_fullEquiv_first]
  congr 1

/-- The nonselected tail ports in the split and original names
correspond in their physical order. -/
def middleStarSplitClosedEquiv
    {n : ℕ} (selected : Fin n) :
    {tail : Fin (middleStarTailCount selected.val
      (middleStarSplitAfter selected)) //
      tail ≠ middleStarTailSurvivor selected.val
        (middleStarSplitAfter selected)} ≃
    {tail : Fin n // tail ≠ selected} :=
  (middleStarSplitTailEquiv selected).subtypeEquiv (by
    intro tail
    constructor
    · intro hmodel hold
      apply hmodel
      apply (middleStarSplitTailEquiv selected).injective
      simpa using hold
    · intro hold hmodel
      apply hold
      exact (congrArg (middleStarSplitTailEquiv selected)
        hmodel).trans
          (middleStarSplit_tailEquiv_selected selected))

/-- The split closed-port equivalence preserves each underlying
physical tail position. -/
@[simp] theorem middleStarSplit_closedEquiv_val
    {n : ℕ} (selected : Fin n)
    (port : {tail : Fin (middleStarTailCount selected.val
        (middleStarSplitAfter selected)) //
      tail ≠ middleStarTailSurvivor selected.val
        (middleStarSplitAfter selected)}) :
    (middleStarSplitClosedEquiv selected port).val =
      middleStarSplitTailEquiv selected port.val := rfl

/-- A closed-port assignment transfers along the physical split. -/
def middleStarSplitAssignmentEquiv
    {n : ℕ} (selected : Fin n) :
    ({tail : Fin (middleStarTailCount selected.val
      (middleStarSplitAfter selected)) //
      tail ≠ middleStarTailSurvivor selected.val
        (middleStarSplitAfter selected)} → Fin 2) ≃
    ({tail : Fin n // tail ≠ selected} → Fin 2) :=
  Equiv.arrowCongr (middleStarSplitClosedEquiv selected)
    (Equiv.refl (Fin 2))

/-- Filling the selected bit commutes with the order-preserving
tail cast. -/
theorem middleStarSplit_fillRemoved
    {n : ℕ} (selected : Fin n)
    (state : Fin 2)
    (remaining :
      {tail : Fin (middleStarTailCount selected.val
        (middleStarSplitAfter selected)) //
        tail ≠ middleStarTailSurvivor selected.val
          (middleStarSplitAfter selected)} → Fin 2) :
    (fun tail : Fin n =>
      caiFuFillRemovedPort
        (middleStarTailSurvivor selected.val
          (middleStarSplitAfter selected))
        state remaining
        ((middleStarSplitTailEquiv selected).symm tail)) =
      caiFuFillRemovedPort selected state
        (middleStarSplitAssignmentEquiv selected remaining) := by
  funext tail
  let e := middleStarSplitTailEquiv selected
  let modelSelected := middleStarTailSurvivor
    selected.val (middleStarSplitAfter selected)
  have hselected : e modelSelected = selected :=
    middleStarSplit_tailEquiv_selected selected
  by_cases htail : tail = selected
  · subst tail
    have hmodel : e.symm selected = modelSelected := by
      apply e.injective
      simpa using hselected.symm
    change caiFuFillRemovedPort modelSelected state
        remaining (e.symm selected) =
      caiFuFillRemovedPort selected state
        (middleStarSplitAssignmentEquiv selected remaining)
        selected
    rw [hmodel, caiFuFillRemovedPort_removed,
      caiFuFillRemovedPort_removed]
  · have hmodel : e.symm tail ≠ modelSelected := by
      intro heq
      apply htail
      calc
        tail = e (e.symm tail) := (e.apply_symm_apply tail).symm
        _ = e modelSelected := congrArg e heq
        _ = selected := hselected
    change caiFuFillRemovedPort modelSelected state
        remaining (e.symm tail) =
      caiFuFillRemovedPort selected state
        (middleStarSplitAssignmentEquiv selected remaining)
        tail
    rw [caiFuFillRemovedPort_other _ _ _ _ hmodel,
      caiFuFillRemovedPort_other _ _ _ _ htail]
    simp [middleStarSplitAssignmentEquiv,
      middleStarSplitClosedEquiv, e]

/-- A normalized product over all closed physical ports is
unchanged by the split cast. -/
theorem middleStarSplit_closedProduct
    {K : Type} [Field K] {n : ℕ}
    (selected : Fin n) (weight : Fin n → K)
    (remaining :
      {tail : Fin (middleStarTailCount selected.val
        (middleStarSplitAfter selected)) //
        tail ≠ middleStarTailSurvivor selected.val
          (middleStarSplitAfter selected)} → Fin 2) :
    (∏ port :
        {tail : Fin (middleStarTailCount selected.val
          (middleStarSplitAfter selected)) //
          tail ≠ middleStarTailSurvivor selected.val
            (middleStarSplitAfter selected)},
        if remaining port = 0 then 1 else
          weight (middleStarSplitTailEquiv selected port.val)) =
      ∏ port : {tail : Fin n // tail ≠ selected},
        if (middleStarSplitAssignmentEquiv selected
            remaining) port = 0 then 1 else weight port.val := by
  classical
  let e := middleStarSplitClosedEquiv selected
  let sourceFactor (port :
      {tail : Fin (middleStarTailCount selected.val
        (middleStarSplitAfter selected)) //
        tail ≠ middleStarTailSurvivor selected.val
          (middleStarSplitAfter selected)}) : K :=
    if remaining port = 0 then 1 else
      weight (middleStarSplitTailEquiv selected port.val)
  let targetFactor (port : {tail : Fin n // tail ≠ selected}) : K :=
    if (middleStarSplitAssignmentEquiv selected remaining)
        port = 0 then 1 else weight port.val
  change (∏ port, sourceFactor port) =
    ∏ port, targetFactor port
  exact Fintype.prod_equiv e sourceFactor targetFactor
    (by
      intro port
      simp [sourceFactor, targetFactor,
        middleStarSplitAssignmentEquiv,
        Equiv.arrowCongr, e])

/-- The normalized internal-variable star sum is invariant under
the split of an arbitrary selected physical tail port. -/
theorem middleStarSplit_internalSum
    {K : Type} [Field K] {n : ℕ}
    (selected : Fin n)
    (original : Fin 2 → (Fin n → Fin 2) → K)
    (weight : Fin n → K)
    (firstBit retainedBit : Fin 2) :
    (∑ internal :
        {tail : Fin (middleStarTailCount selected.val
          (middleStarSplitAfter selected)) //
          tail ≠ middleStarTailSurvivor selected.val
            (middleStarSplitAfter selected)} → Fin 2,
        (∏ port :
            {tail : Fin (middleStarTailCount selected.val
              (middleStarSplitAfter selected)) //
              tail ≠ middleStarTailSurvivor selected.val
                (middleStarSplitAfter selected)},
            if internal port = 0 then 1 else
              weight (middleStarSplitTailEquiv selected
                port.val)) *
          middleStarSplitOriginal selected original firstBit
            (caiFuFillRemovedPort
              (middleStarTailSurvivor selected.val
                (middleStarSplitAfter selected))
              retainedBit internal)) =
      ∑ internal : {tail : Fin n // tail ≠ selected} → Fin 2,
        (∏ port : {tail : Fin n // tail ≠ selected},
          if internal port = 0 then 1 else
            weight port.val) *
          original firstBit
            (caiFuFillRemovedPort selected retainedBit
              internal) := by
  classical
  exact Fintype.sum_equiv
    (middleStarSplitAssignmentEquiv selected)
    (fun internal =>
      (∏ port :
          {tail : Fin (middleStarTailCount selected.val
            (middleStarSplitAfter selected)) //
            tail ≠ middleStarTailSurvivor selected.val
              (middleStarSplitAfter selected)},
          if internal port = 0 then 1 else
            weight (middleStarSplitTailEquiv selected
              port.val)) *
        middleStarSplitOriginal selected original firstBit
          (caiFuFillRemovedPort
            (middleStarTailSurvivor selected.val
              (middleStarSplitAfter selected))
            retainedBit internal))
    (fun internal =>
      (∏ port : {tail : Fin n // tail ≠ selected},
        if internal port = 0 then 1 else
          weight port.val) *
        original firstBit
          (caiFuFillRemovedPort selected retainedBit
            internal))
    (by
      intro internal
      rw [middleStarSplit_closedProduct]
      congr 1
      unfold middleStarSplitOriginal
      rw [middleStarSplit_fillRemoved])

/-- Pull a unary weight back to the order-preserving split names. -/
def middleStarSplitWeight
    {K : Type} {n : ℕ} (selected : Fin n)
    (weight : Fin n → K) :
    Fin (middleStarTailCount selected.val
      (middleStarSplitAfter selected)) → K :=
  weight ∘ middleStarSplitTailEquiv selected

/-- The physical collar at any selected tail position is the
normalized internal-port star sum in the original tail names. -/
theorem middleStarSplit_contract_eq_internalSum
    {K : Type} [Field K] {n : ℕ}
    (selected : Fin n)
    (original : Fin 2 → (Fin n → Fin 2) → K)
    (weight : Fin n → K)
    (boundary : Fin 2 → Fin 2) :
    middleStarContract selected.val
        (middleStarSplitAfter selected)
        (middleStarStandardSource selected.val
          (middleStarSplitAfter selected)
          (middleStarSplitOriginal selected original))
        (middleStarBeforeProbe selected.val
          (middleStarSplitAfter selected)
          (middleStarSplitWeight selected weight))
        (middleStarAfterProbe selected.val
          (middleStarSplitAfter selected)
          (middleStarSplitWeight selected weight))
        boundary =
      ∑ internal : {tail : Fin n // tail ≠ selected} → Fin 2,
        (∏ port : {tail : Fin n // tail ≠ selected},
          if internal port = 0 then 1 else
            weight port.val) *
          original (boundary 0)
            (caiFuFillRemovedPort selected (boundary 1)
              internal) := by
  rw [middleStarContract_eq_internalStar]
  exact middleStarSplit_internalSum selected original weight
    (boundary 0) (boundary 1)

/-- For an arbitrary retained anchor, the physical collar has
exactly the compatible-case binary-core table. -/
theorem middleStarSplit_contract_eq_physicalBinaryCore
    {K : Type} [Field K] {n : ℕ}
    (partition : Setoid (Fin n))
    (original : Fin 2 → (Fin n → Fin 2) → K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (boundary : Fin 2 → Fin 2) :
    let selected := (anchor retained).val
    middleStarContract selected.val
        (middleStarSplitAfter selected)
        (middleStarStandardSource selected.val
          (middleStarSplitAfter selected)
          (middleStarSplitOriginal selected original))
        (middleStarBeforeProbe selected.val
          (middleStarSplitAfter selected)
          (middleStarSplitWeight selected
            (caiFuPhysicalUnaryWeight partition retained
              anchor initial final)))
        (middleStarAfterProbe selected.val
          (middleStarSplitAfter selected)
          (middleStarSplitWeight selected
            (caiFuPhysicalUnaryWeight partition retained
              anchor initial final)))
        boundary =
      caiFuPhysicalBinaryCore partition original retained
        anchor initial final (boundary 0) (boundary 1) := by
  classical
  dsimp only
  rw [middleStarSplit_contract_eq_internalSum]
  calc
    _ = caiFuStarInternalBinarySum partition original retained
        anchor initial final (boundary 0) (boundary 1) := by
      simp only [caiFuStarInternalBinarySum]
      apply Finset.sum_congr (by ext; simp)
      intro internal _
      congr 1
      apply Finset.prod_congr (by ext; simp)
      intro port _
      rfl
    _ = caiFuPortStarBinarySum partition original retained
        anchor initial final (boundary 0) (boundary 1) :=
      (caiFuPortStarBinarySum_eq_internalSum
        partition original retained anchor initial final
        (boundary 0) (boundary 1)).symm
    _ = caiFuDirectBinarySum partition original retained
        anchor initial final (boundary 0) (boundary 1) :=
      (caiFuDirectBinarySum_eq_portStar
        partition original retained anchor initial final
        (boundary 0) (boundary 1)).symm
    _ = caiFuPhysicalBinaryCore partition original retained
        anchor initial final (boundary 0) (boundary 1) :=
      (caiFuPhysicalBinaryCore_eq_directSum
        partition original retained anchor initial final
        (boundary 0) (boundary 1)).symm

/-- The actual projective collar is valid for any chosen retained
anchor in the original ordered tail, with no hypothesis fixing the
anchor to a preselected middle position. -/
theorem caiFuPhysicalBinaryCore_arbitraryAnchorScaledActual
    (P : SymPlGH.Statement.Presentation 2)
    {n : ℕ}
    (partition : Setoid (Fin n))
    (original : Fin 2 → (Fin n → Fin 2) → P.K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → P.K)
    (selected : Fin n)
    (hselected : selected = (anchor retained).val)
    (word : Fin ((selected.val + 2) +
      middleStarSplitAfter selected) → Bool)
    (beforeProbe : Fin selected.val → Fin 2 → P.K)
    (afterProbe : Fin (middleStarSplitAfter selected) →
      Fin 2 → P.K)
    (beforeScalar : Fin selected.val → P.K)
    (afterScalar : Fin (middleStarSplitAfter selected) → P.K)
    (hsource :
      middleStarStandardSource selected.val
        (middleStarSplitAfter selected)
        (middleStarSplitOriginal selected original) ∈
      actualBoundaryValues P.palette
        ((selected.val + 2) + middleStarSplitAfter selected)
        word)
    (hbefore : ∀ j : Fin selected.val,
      unaryBoundaryValue (beforeProbe j) ∈
        actualBoundaryValues P.palette 1
          ![!word (middleStarBefore selected.val
            (middleStarSplitAfter selected) j)])
    (hafter : ∀ j : Fin (middleStarSplitAfter selected),
      unaryBoundaryValue (afterProbe j) ∈
        actualBoundaryValues P.palette 1
          ![!word (retainedSuffixPort
            (selected.val + 2)
            (middleStarSplitAfter selected) j)])
    (hbeforeTable : ∀ j state,
      beforeProbe j state = beforeScalar j *
        middleStarBeforeProbe selected.val
          (middleStarSplitAfter selected)
          (middleStarSplitWeight selected
            (caiFuPhysicalUnaryWeight partition retained
              anchor initial final)) j state)
    (hafterTable : ∀ j state,
      afterProbe j state = afterScalar j *
        middleStarAfterProbe selected.val
          (middleStarSplitAfter selected)
          (middleStarSplitWeight selected
            (caiFuPhysicalUnaryWeight partition retained
              anchor initial final)) j state) :
    (fun boundary : Fin 2 → Fin 2 =>
      ((∏ j : Fin selected.val, beforeScalar j) *
        (∏ j : Fin (middleStarSplitAfter selected),
          afterScalar j)) *
        caiFuPhysicalBinaryCore partition original retained
          anchor initial final (boundary 0) (boundary 1)) ∈
      actualBoundaryValues P.palette 2
        (middleStarWord selected.val
          (middleStarSplitAfter selected) word) := by
  subst selected
  let selected := (anchor retained).val
  let weight := caiFuPhysicalUnaryWeight partition retained
    anchor initial final
  have hactual := actualBoundaryValues_middleStarContract
    P.palette selected.val (middleStarSplitAfter selected)
    word
    (middleStarStandardSource selected.val
      (middleStarSplitAfter selected)
      (middleStarSplitOriginal selected original))
    beforeProbe afterProbe hsource hbefore hafter
  have hvalue : middleStarContract selected.val
      (middleStarSplitAfter selected)
      (middleStarStandardSource selected.val
        (middleStarSplitAfter selected)
        (middleStarSplitOriginal selected original))
      beforeProbe afterProbe =
      (fun boundary : Fin 2 → Fin 2 =>
        ((∏ j : Fin selected.val, beforeScalar j) *
          (∏ j : Fin (middleStarSplitAfter selected),
            afterScalar j)) *
          caiFuPhysicalBinaryCore partition original retained
            anchor initial final (boundary 0) (boundary 1)) := by
    funext boundary
    calc
      _ = ((∏ j : Fin selected.val, beforeScalar j) *
            (∏ j : Fin (middleStarSplitAfter selected),
              afterScalar j)) *
          middleStarContract selected.val
            (middleStarSplitAfter selected)
            (middleStarStandardSource selected.val
              (middleStarSplitAfter selected)
              (middleStarSplitOriginal selected original))
            (middleStarBeforeProbe selected.val
              (middleStarSplitAfter selected)
              (middleStarSplitWeight selected weight))
            (middleStarAfterProbe selected.val
              (middleStarSplitAfter selected)
              (middleStarSplitWeight selected weight))
            boundary :=
        middleStarContract_scaledProbes selected.val
          (middleStarSplitAfter selected)
          (middleStarStandardSource selected.val
            (middleStarSplitAfter selected)
            (middleStarSplitOriginal selected original))
          beforeProbe
          (middleStarBeforeProbe selected.val
            (middleStarSplitAfter selected)
            (middleStarSplitWeight selected weight))
          afterProbe
          (middleStarAfterProbe selected.val
            (middleStarSplitAfter selected)
            (middleStarSplitWeight selected weight))
          beforeScalar afterScalar hbeforeTable hafterTable
          boundary
      _ = _ := by
        rw [middleStarSplit_contract_eq_physicalBinaryCore]
  rw [hvalue] at hactual
  exact hactual

end SymPlGH.Bridge
