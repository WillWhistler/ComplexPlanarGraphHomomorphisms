module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTwoRetainedBlockProduct

/-!
# Physical common partition to Cai–Fu's two-block tensor identity

The two-retained-block assignment is converted back to physical
Boolean port bits. After multiplying by the two zero pins, the exact
common factorization equals a retained two-factor tensor times the
product of two-entry vectors on all blocks. Thus the pointwise
relation among the three contractions yields precisely the relation
consumed by the rank obstruction in Theorem 3.5.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The exact table value after retaining two common blocks and
pinning their auxiliary state bits to zero. -/
theorem caiFuTwoRetainedBlock_tableValue
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (scalar : K)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (hfactor : ∀ bits : Port → Fin 2,
      table bits = scalar *
        ∏ block : Quotient partition,
          factor block (fun port => bits port.val))
    (first second : Quotient partition)
    (hdistinct : first ≠ second)
    (alpha beta : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2)
    (firstBits : caiFuPartitionPorts partition first → Fin 2)
    (secondBits : caiFuPartitionPorts partition second → Fin 2)
    (choice : Quotient partition → Fin 2) :
    (if choice first = 0 then (1 : K) else 0) *
      (if choice second = 0 then (1 : K) else 0) *
      table ((caiFuPartitionAssignmentEquiv partition).symm
        (caiFuTwoRetainedBlockAssignment partition
          first second firstBits secondBits
          alpha beta choice)) =
    (scalar * factor first firstBits) *
      factor second secondBits *
      (∏ block : Quotient partition,
        caiFuOtherBlockVector partition first second
          factor alpha beta block (choice block)) := by
  rw [caiFuPartitionFactorization_onLocalAssignments
    partition table scalar factor hfactor]
  have hproduct := caiFuTwoRetainedBlockProduct_eq
    partition first second hdistinct factor alpha beta
      firstBits secondBits choice
  calc
    (if choice first = 0 then (1 : K) else 0) *
        (if choice second = 0 then (1 : K) else 0) *
        (scalar *
          ∏ block : Quotient partition,
            factor block
              (caiFuTwoRetainedBlockAssignment partition
                first second firstBits secondBits
                alpha beta choice block)) =
      scalar *
        ((if choice first = 0 then (1 : K) else 0) *
          (if choice second = 0 then (1 : K) else 0) *
          (∏ block : Quotient partition,
            factor block
              (caiFuTwoRetainedBlockAssignment partition
                first second firstBits secondBits
                alpha beta choice block))) := by ring
    _ = scalar *
        (factor first firstBits * factor second secondBits *
          ∏ block : Quotient partition,
            caiFuOtherBlockVector partition first second
              factor alpha beta block (choice block)) := by
          rw [hproduct]
    _ = _ := by ring

/-- The original three-table linear relation becomes exactly the
rank-obstruction relation on two retained common blocks and one
Boolean state per remaining block. -/
theorem caiFuCommonPartition_twoRetainedRelation
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (tableFirst tableSecond tableThird :
      (Port → Fin 2) → K)
    (scalarFirst scalarSecond scalarThird : K)
    (factorFirst factorSecond factorThird :
      (block : Quotient partition) →
        (caiFuPartitionPorts partition block → Fin 2) → K)
    (hfactorFirst : ∀ bits : Port → Fin 2,
      tableFirst bits = scalarFirst *
        ∏ block : Quotient partition,
          factorFirst block (fun port => bits port.val))
    (hfactorSecond : ∀ bits : Port → Fin 2,
      tableSecond bits = scalarSecond *
        ∏ block : Quotient partition,
          factorSecond block (fun port => bits port.val))
    (hfactorThird : ∀ bits : Port → Fin 2,
      tableThird bits = scalarThird *
        ∏ block : Quotient partition,
          factorThird block (fun port => bits port.val))
    (a b c : K)
    (hrelation : ∀ bits : Port → Fin 2,
      (b - a) * tableThird bits =
        (b - c) * tableFirst bits +
          (c - a) * tableSecond bits)
    (first second : Quotient partition)
    (hdistinct : first ≠ second)
    (alpha beta : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2)
    (firstBits : caiFuPartitionPorts partition first → Fin 2)
    (secondBits : caiFuPartitionPorts partition second → Fin 2)
    (choice : Quotient partition → Fin 2) :
    (b - a) *
      ((scalarThird * factorThird first firstBits) *
        factorThird second secondBits *
        ∏ block : Quotient partition,
          caiFuOtherBlockVector partition first second
            factorThird alpha beta block (choice block)) =
    (b - c) *
      ((scalarFirst * factorFirst first firstBits) *
        factorFirst second secondBits *
        ∏ block : Quotient partition,
          caiFuOtherBlockVector partition first second
            factorFirst alpha beta block (choice block)) +
    (c - a) *
      ((scalarSecond * factorSecond first firstBits) *
        factorSecond second secondBits *
        ∏ block : Quotient partition,
          caiFuOtherBlockVector partition first second
            factorSecond alpha beta block (choice block)) := by
  let localBits := caiFuTwoRetainedBlockAssignment
    partition first second firstBits secondBits
      alpha beta choice
  let bits := (caiFuPartitionAssignmentEquiv partition).symm
    localBits
  let pin : K :=
    (if choice first = 0 then 1 else 0) *
      (if choice second = 0 then 1 else 0)
  have h := hrelation bits
  have hpin := congrArg (fun value : K => pin * value) h
  have hfirstValue := caiFuTwoRetainedBlock_tableValue
    partition tableFirst scalarFirst factorFirst
    hfactorFirst first second hdistinct alpha beta
      firstBits secondBits choice
  have hsecondValue := caiFuTwoRetainedBlock_tableValue
    partition tableSecond scalarSecond factorSecond
    hfactorSecond first second hdistinct alpha beta
      firstBits secondBits choice
  have hthirdValue := caiFuTwoRetainedBlock_tableValue
    partition tableThird scalarThird factorThird
    hfactorThird first second hdistinct alpha beta
      firstBits secondBits choice
  dsimp [pin] at hpin
  calc
    (b - a) *
        ((scalarThird * factorThird first firstBits) *
          factorThird second secondBits *
          ∏ block : Quotient partition,
            caiFuOtherBlockVector partition first second
              factorThird alpha beta block
                (choice block)) =
      (if choice first = 0 then (1 : K) else 0) *
        (if choice second = 0 then (1 : K) else 0) *
        ((b - a) * tableThird bits) := by
          rw [← hthirdValue]
          ring
    _ = (if choice first = 0 then (1 : K) else 0) *
        (if choice second = 0 then (1 : K) else 0) *
        ((b - c) * tableFirst bits +
          (c - a) * tableSecond bits) := hpin
    _ = _ := by
      rw [← hfirstValue, ← hsecondValue]
      ring

end SymPlGH.Bridge
