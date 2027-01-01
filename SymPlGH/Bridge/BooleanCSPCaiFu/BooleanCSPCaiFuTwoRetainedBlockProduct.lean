module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPartitionAssignmentEquiv
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCommonPartitionTensorIdentity

/-!
# Two retained blocks in Cai–Fu's common tensor product

The common-partition tensor identity in Theorem 3.5 retains two
primitive blocks and contracts every other block. These lemmas
separate the two retained factors exactly and build a dependent
family of local assignments from the retained assignments and one
Boolean choice for every remaining block.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Split a finite product into two distinct designated factors and
the factors at all other indices. -/
theorem caiFuProduct_splitTwo
    {K Index : Type} [CommMonoid K] [Fintype Index]
    (factor : Index → K)
    (first second : Index)
    (hdistinct : first ≠ second) :
    (∏ index : Index, factor index) =
      factor first * factor second *
        ∏ index : Index,
          if index = first ∨ index = second then
            1 else factor index := by
  classical
  have hpoint : ∀ index : Index,
      factor index =
        (if index = first then factor index else 1) *
        (if index = second then factor index else 1) *
        (if index = first ∨ index = second then
          1 else factor index) := by
    intro index
    by_cases hfirst : index = first
    · subst index
      simp [hdistinct]
    by_cases hsecond : index = second
    · subst index
      simp [hfirst]
    simp [hfirst, hsecond]
  calc
    (∏ index : Index, factor index) =
      ∏ index : Index,
        (if index = first then factor index else 1) *
        (if index = second then factor index else 1) *
        (if index = first ∨ index = second then
          1 else factor index) := by
        apply Finset.prod_congr rfl
        intro index _
        exact hpoint index
    _ = _ := by
      simp only [Finset.prod_mul_distrib,
        Fintype.prod_ite_eq']

/-- A local assignment on every block, obtained by retaining two
chosen block assignments and selecting one of two antipodal
patterns on every other block. -/
noncomputable def caiFuTwoRetainedBlockAssignment
    {Port : Type} (partition : Setoid Port)
    (first second : Quotient partition)
    (firstBits : caiFuPartitionPorts partition first → Fin 2)
    (secondBits : caiFuPartitionPorts partition second → Fin 2)
    (alpha beta : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2)
    (choice : Quotient partition → Fin 2)
    (block : Quotient partition) :
    caiFuPartitionPorts partition block → Fin 2 :=
  if hfirst : block = first then
    hfirst.symm ▸ firstBits
  else if hsecond : block = second then
    hsecond.symm ▸ secondBits
  else if choice block = 0 then alpha block else beta block

/-- The two-block assignment agrees with the first bits on the first block. -/
@[simp] theorem caiFuTwoRetainedBlockAssignment_first
    {Port : Type} (partition : Setoid Port)
    (first second : Quotient partition)
    (firstBits : caiFuPartitionPorts partition first → Fin 2)
    (secondBits : caiFuPartitionPorts partition second → Fin 2)
    (alpha beta : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2)
    (choice : Quotient partition → Fin 2) :
    caiFuTwoRetainedBlockAssignment partition first second
      firstBits secondBits alpha beta choice first =
      firstBits := by
  classical
  simp [caiFuTwoRetainedBlockAssignment]

/-- The two-block assignment agrees with the second bits on the second block. -/
@[simp] theorem caiFuTwoRetainedBlockAssignment_second
    {Port : Type} (partition : Setoid Port)
    (first second : Quotient partition)
    (hdistinct : first ≠ second)
    (firstBits : caiFuPartitionPorts partition first → Fin 2)
    (secondBits : caiFuPartitionPorts partition second → Fin 2)
    (alpha beta : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2)
    (choice : Quotient partition → Fin 2) :
    caiFuTwoRetainedBlockAssignment partition first second
      firstBits secondBits alpha beta choice second =
      secondBits := by
  classical
  simp [caiFuTwoRetainedBlockAssignment,
    Ne.symm hdistinct]

/-- Outside the two retained blocks the family uses exactly the
chosen antipodal pattern. -/
theorem caiFuTwoRetainedBlockAssignment_other
    {Port : Type} (partition : Setoid Port)
    (first second block : Quotient partition)
    (hfirst : block ≠ first)
    (hsecond : block ≠ second)
    (firstBits : caiFuPartitionPorts partition first → Fin 2)
    (secondBits : caiFuPartitionPorts partition second → Fin 2)
    (alpha beta : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2)
    (choice : Quotient partition → Fin 2) :
    caiFuTwoRetainedBlockAssignment partition first second
      firstBits secondBits alpha beta choice block =
      if choice block = 0 then
        alpha block else beta block := by
  classical
  simp [caiFuTwoRetainedBlockAssignment,
    hfirst, hsecond]

/-- A two-entry vector for each block. The retained blocks carry a
zero pin, while other blocks carry their factor values at the two
antipodal assignments. -/
noncomputable def caiFuOtherBlockVector
    {K Port : Type} [Zero K] [One K]
    (partition : Setoid Port)
    (first second : Quotient partition)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (alpha beta : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2)
    (block : Quotient partition)
    (state : Fin 2) : K :=
  if block = first ∨ block = second then
    if state = 0 then 1 else 0
  else factor block
    (if state = 0 then alpha block else beta block)

/-- Multiplying the full tensor by the two retained-block zero pins
is exactly the product of the retained factors and all block
vectors. This identity holds even when a retained choice is one,
because both sides then vanish. -/
theorem caiFuTwoRetainedBlockProduct_eq
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (first second : Quotient partition)
    (hdistinct : first ≠ second)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (alpha beta : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2)
    (firstBits : caiFuPartitionPorts partition first → Fin 2)
    (secondBits : caiFuPartitionPorts partition second → Fin 2)
    (choice : Quotient partition → Fin 2) :
    (if choice first = 0 then (1 : K) else 0) *
      (if choice second = 0 then (1 : K) else 0) *
      (∏ block : Quotient partition,
        factor block
          (caiFuTwoRetainedBlockAssignment partition
            first second firstBits secondBits
            alpha beta choice block)) =
    factor first firstBits * factor second secondBits *
      (∏ block : Quotient partition,
        caiFuOtherBlockVector partition first second
          factor alpha beta block (choice block)) := by
  classical
  letI : Fintype (Quotient partition) :=
    Quotient.fintype partition
  let assigned := caiFuTwoRetainedBlockAssignment
    partition first second firstBits secondBits
      alpha beta choice
  let vector := caiFuOtherBlockVector
    partition first second factor alpha beta
  have hfactorSplit := caiFuProduct_splitTwo
    (fun block : Quotient partition =>
      factor block (assigned block))
    first second hdistinct
  have hvectorSplit := caiFuProduct_splitTwo
    (fun block : Quotient partition =>
      vector block (choice block))
    first second hdistinct
  have hother :
      (∏ block : Quotient partition,
        if block = first ∨ block = second then 1
        else factor block (assigned block)) =
      ∏ block : Quotient partition,
        if block = first ∨ block = second then 1
        else vector block (choice block) := by
    apply Finset.prod_congr rfl
    intro block _
    by_cases hfirst : block = first
    · simp [hfirst]
    by_cases hsecond : block = second
    · simp [hsecond]
    simp only [hfirst, hsecond, or_self,
      ite_false]
    change factor block
      (caiFuTwoRetainedBlockAssignment partition
        first second firstBits secondBits alpha beta
          choice block) =
      caiFuOtherBlockVector partition first second
        factor alpha beta block (choice block)
    rw [caiFuTwoRetainedBlockAssignment_other
      partition first second block hfirst hsecond
      firstBits secondBits alpha beta choice]
    simp [caiFuOtherBlockVector, hfirst, hsecond]
  have hassignedFirst : assigned first = firstBits :=
    caiFuTwoRetainedBlockAssignment_first
      partition first second firstBits secondBits
        alpha beta choice
  have hassignedSecond : assigned second = secondBits :=
    caiFuTwoRetainedBlockAssignment_second
      partition first second hdistinct firstBits
        secondBits alpha beta choice
  have hvectorFirst : vector first (choice first) =
      (if choice first = 0 then (1 : K) else 0) := by
    simp [vector, caiFuOtherBlockVector]
  have hvectorSecond : vector second (choice second) =
      (if choice second = 0 then (1 : K) else 0) := by
    simp [vector, caiFuOtherBlockVector,
      Ne.symm hdistinct]
  calc
    (if choice first = 0 then (1 : K) else 0) *
        (if choice second = 0 then (1 : K) else 0) *
        (∏ block : Quotient partition,
          factor block (assigned block)) =
      (if choice first = 0 then (1 : K) else 0) *
        (if choice second = 0 then (1 : K) else 0) *
        (factor first firstBits * factor second secondBits *
          ∏ block : Quotient partition,
            if block = first ∨ block = second then 1
            else factor block (assigned block)) := by
          rw [hfactorSplit, hassignedFirst,
            hassignedSecond]
          congr 1
          congr 1
          apply Finset.prod_congr rfl
          intro block _
          by_cases h : block = first ∨ block = second <;>
            simp [h]
    _ = factor first firstBits * factor second secondBits *
        ((if choice first = 0 then (1 : K) else 0) *
          (if choice second = 0 then (1 : K) else 0) *
          ∏ block : Quotient partition,
            if block = first ∨ block = second then 1
            else vector block (choice block)) := by
          rw [hother]
          ring
    _ = factor first firstBits * factor second secondBits *
        (∏ block : Quotient partition,
          vector block (choice block)) := by
          rw [hvectorSplit, hvectorFirst,
            hvectorSecond]
          congr 1
          congr 1
          apply Finset.prod_congr rfl
          intro block _
          by_cases h : block = first ∨ block = second <;>
            simp [h]

end SymPlGH.Bridge
