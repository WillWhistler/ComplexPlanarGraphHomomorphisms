module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitiveTypeInvariance

/-!
# Signature-level Cai–Fu primitive type

A primitive presentation consists of a port partition, one factor
per block, an exact product equation, and a genuine antipodal
support pair on every non-singleton block. For nonzero tables the
partition and factor supports are unique, so pairwise compatible
type is independent of which primitive presentations were chosen.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A primitive tensor presentation of one Boolean signature table.
Unary factors are allowed on singleton blocks. -/
structure CaiFuPrimitivePresentation
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K) where
  partition : Setoid Port
  scalar : K
  factor : (block : Quotient partition) →
    (caiFuPartitionPorts partition block → Fin 2) → K
  table_eq : ∀ bits : Port → Fin 2,
    table bits = scalar *
      ∏ block : Quotient partition,
        factor block (fun port => bits port.val)
  nontrivial_anchor : ∀ block : Quotient partition,
    (∃ (firstPort secondPort : caiFuPartitionPorts
        partition block), firstPort ≠ secondPort) →
    CaiFuAntipodalTwoPointAnchor (factor block)

/-- Cai–Fu Definition 2.24 for nonzero signature tables: there are
primitive presentations whose partitions are geometrically
compatible and whose factors satisfy the whole-factor or coherent
singleton-pin support alternatives. Uniqueness below makes this
independent of presentation choice. -/
def CaiFuCompatibleType
    {K Port : Type} [Field K] [Fintype Port]
    (first second : (Port → Fin 2) → K) : Prop :=
  ∃ (firstPresentation : CaiFuPrimitivePresentation first)
    (secondPresentation : CaiFuPrimitivePresentation second)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstPresentation.partition
      secondPresentation.partition),
    CaiFuPrimitiveFactorPairCompatible
      firstPresentation.partition
      secondPresentation.partition hgeometry
      firstPresentation.factor secondPresentation.factor

/-- Compatible type is invariant under replacing either nonzero
signature's chosen primitive presentation. -/
theorem CaiFuCompatibleType.on_presentations
    {K Port : Type} [Field K] [Fintype Port]
    (first second : (Port → Fin 2) → K)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (hcompatible : CaiFuCompatibleType first second)
    (firstPresentation : CaiFuPrimitivePresentation first)
    (secondPresentation : CaiFuPrimitivePresentation second) :
    ∃ hgeometry : CaiFuPrimitivePartitionsCompatible
        firstPresentation.partition
        secondPresentation.partition,
      CaiFuPrimitiveFactorPairCompatible
        firstPresentation.partition
        secondPresentation.partition hgeometry
        firstPresentation.factor
        secondPresentation.factor := by
  obtain ⟨oldFirst, oldSecond, hgeometry, htype⟩ :=
    hcompatible
  rcases firstPresentation with
    ⟨firstPartition, firstScalar, firstFactor,
      hfirstFactor, hfirstPrimitive⟩
  rcases secondPresentation with
    ⟨secondPartition, secondScalar, secondFactor,
      hsecondFactor, hsecondPrimitive⟩
  rcases oldFirst with
    ⟨oldFirstPartition, oldFirstScalar, oldFirstFactor,
      holdFirstFactor, holdFirstPrimitive⟩
  rcases oldSecond with
    ⟨oldSecondPartition, oldSecondScalar, oldSecondFactor,
      holdSecondFactor, holdSecondPrimitive⟩
  have hfirstPartition := caiFuPrimitivePortPartitions_unique
    oldFirstPartition firstPartition first
    oldFirstScalar firstScalar
    oldFirstFactor firstFactor
    holdFirstFactor hfirstFactor hfirstNonzero
    holdFirstPrimitive hfirstPrimitive
  have hsecondPartition := caiFuPrimitivePortPartitions_unique
    oldSecondPartition secondPartition second
    oldSecondScalar secondScalar
    oldSecondFactor secondFactor
    holdSecondFactor hsecondFactor hsecondNonzero
    holdSecondPrimitive hsecondPrimitive
  subst oldFirstPartition
  subst oldSecondPartition
  have hfirstSupport : ∀ (block : Quotient firstPartition)
      (bits : caiFuPartitionPorts firstPartition block → Fin 2),
      firstFactor block bits ≠ 0 →
        oldFirstFactor block bits ≠ 0 := by
    intro block bits hvalue
    exact (caiFuPrimitiveFactors_support_unique
      firstPartition first oldFirstScalar firstScalar
      oldFirstFactor firstFactor holdFirstFactor
      hfirstFactor hfirstNonzero block bits).mpr hvalue
  have hsecondSupport : ∀ (block : Quotient secondPartition)
      (bits : caiFuPartitionPorts secondPartition block → Fin 2),
      secondFactor block bits ≠ 0 →
        oldSecondFactor block bits ≠ 0 := by
    intro block bits hvalue
    exact (caiFuPrimitiveFactors_support_unique
      secondPartition second oldSecondScalar secondScalar
      oldSecondFactor secondFactor holdSecondFactor
      hsecondFactor hsecondNonzero block bits).mpr hvalue
  exact ⟨hgeometry,
    CaiFuPrimitiveFactorPairCompatible.of_support_subset
      firstPartition secondPartition hgeometry
      oldFirstFactor firstFactor oldSecondFactor secondFactor
      hfirstSupport hsecondSupport htype⟩

/-- The semantic extraction from the repository's product-type
predicate supplies an actual primitive presentation of every
nonzero Boolean product-type signature. -/
theorem caiFuProductType_hasPrimitivePresentation
    {K : Type} [Field K]
    (sig : SymPlGH.Statement.Signature K 2)
    (hproduct : SymPlGH.GHStatement.IsBinaryProductType sig)
    (hnonzero : ∃ bits : Fin sig.arity → Fin 2,
      sig.table bits ≠ 0) :
    Nonempty (CaiFuPrimitivePresentation sig.table) := by
  obtain ⟨scalar, unary, relations, frame,
    portFactor, hsurjective, _, hfactor, _⟩ :=
    caiFuProductType_extractPrimitiveBlockFactorization
      sig hproduct hnonzero
  exact ⟨{
    partition := frame.primitivePortSetoid unary
    scalar := scalar
    factor := frame.primitiveBlockFactor unary
      hsurjective portFactor
    table_eq := hfactor
    nontrivial_anchor :=
      frame.primitiveBlockFactor_anchor_of_nontrivial
        unary hsurjective portFactor
  }⟩

end SymPlGH.Bridge
