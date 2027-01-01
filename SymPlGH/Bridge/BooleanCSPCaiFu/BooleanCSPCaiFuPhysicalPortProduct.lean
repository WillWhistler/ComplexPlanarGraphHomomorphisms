module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDirectBinarySum

/-!
# Reindexing common-block unary products by physical ports

Each physical port belongs to exactly one common primitive block.
The dependent product of local unary factors can therefore be
printed and reasoned about as one product over physical ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A physical port is the same datum as its common block together
with its membership in that block. -/
def caiFuPartitionPhysicalPortEquiv
    {Port : Type} (partition : Setoid Port) :
    (Σ block : Quotient partition,
      caiFuPartitionPorts partition block) ≃ Port where
  toFun item := item.2.val
  invFun port := ⟨Quotient.mk partition port, ⟨port, rfl⟩⟩
  left_inv := by
    intro item
    rcases item with ⟨block, port⟩
    have hblock : Quotient.mk partition port.val = block :=
      port.property
    apply Sigma.ext hblock
    apply (Subtype.heq_iff_coe_eq
      (fun x => by
        change Quotient.mk partition x =
          Quotient.mk partition port.val ↔
            Quotient.mk partition x = block
        rw [hblock])).mpr
    rfl
  right_inv := by intro port; rfl

/-- A dependent product over all common blocks and their local
physical ports is exactly one product over the original port set. -/
theorem caiFuPartitionLocalProduct_eq_physicalProduct
    {K Port : Type} [CommMonoid K] [Fintype Port]
    (partition : Setoid Port)
    (factor : (block : Quotient partition) →
      caiFuPartitionPorts partition block → K) :
    (∏ block : Quotient partition,
      ∏ port : caiFuPartitionPorts partition block,
        factor block port) =
      ∏ port : Port,
        factor (Quotient.mk partition port) ⟨port, rfl⟩ := by
  classical
  let e := caiFuPartitionPhysicalPortEquiv partition
  calc
    (∏ block : Quotient partition,
      ∏ port : caiFuPartitionPorts partition block,
        factor block port) =
        ∏ item : Σ block : Quotient partition,
            caiFuPartitionPorts partition block,
          factor item.1 item.2 :=
      (Fintype.prod_sigma' factor).symm
    _ = ∏ port : Port,
          factor (Quotient.mk partition port)
            ⟨port, rfl⟩ := by
      simpa [e, caiFuPartitionPhysicalPortEquiv]
        using (e.symm.prod_comp
          (fun item => factor item.1 item.2)).symm

/-- The normalized unary weight attached to one physical tail port.
The retained anchor stays open, so it has no unary factor. Other
retained-block ports carry `[1,1]`; every other block uses its chosen
initial weight except at its anchor, which uses its final weight. -/
noncomputable def caiFuPhysicalUnaryWeight
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (port : Port) : K :=
  let block := Quotient.mk partition port
  if block = retained then 1
  else if port = (anchor block).val then
    final block else initial block

/-- A product of normalized unary tables over common blocks is the
same product indexed once by every physical tail port. -/
theorem caiFuOtherBlockAssignmentWeight_eq_physicalUnaries
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (bits : Port → Fin 2) :
    caiFuOtherBlockAssignmentWeight partition retained
        anchor initial final bits =
      ∏ port : Port,
        if bits port = 0 then 1 else
          caiFuPhysicalUnaryWeight partition retained
            anchor initial final port := by
  classical
  rw [caiFuOtherBlockAssignmentWeight_eq_unaryProducts]
  have hblock :
      (∏ block : Quotient partition,
        if block = retained then 1 else
          ∏ port : caiFuPartitionPorts partition block,
            if bits port.val = 0 then 1
            else if port = anchor block then
              final block else initial block) =
      ∏ block : Quotient partition,
        ∏ port : caiFuPartitionPorts partition block,
          if block = retained then 1 else
            if bits port.val = 0 then 1
            else if port = anchor block then
              final block else initial block := by
    apply Finset.prod_congr rfl
    intro block _
    by_cases h : block = retained <;> simp [h]
  rw [hblock,
    caiFuPartitionLocalProduct_eq_physicalProduct]
  apply Finset.prod_congr rfl
  intro port _
  by_cases hretained :
      Quotient.mk partition port = retained
  · simp [hretained, caiFuPhysicalUnaryWeight]
  · simp only [hretained, ite_false,
      caiFuPhysicalUnaryWeight]
    by_cases hbit : bits port = 0
    · simp [hbit]
    · by_cases hanchor : port =
          (anchor (Quotient.mk partition port)).val
      · simp [hanchor]
      · have hlocal :
          (⟨port, rfl⟩ : caiFuPartitionPorts
            partition (Quotient.mk partition port)) ≠
              anchor (Quotient.mk partition port) := by
          intro heq
          exact hanchor (congrArg Subtype.val heq)
        simp [hbit, hanchor, hlocal]

/-- Every physical unary in the compatible construction is either
the free `[1,1]` weight or one of the three supplied palette weights. -/
theorem caiFuPhysicalUnaryWeight_memPalette
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (a b c : K)
    (hweights : ∀ block,
      (initial block = a ∨ initial block = b ∨
        initial block = c) ∧
      initial block ≠ 0 ∧
      (final block = a ∨ final block = b ∨
        final block = c))
    (port : Port) :
    caiFuPhysicalUnaryWeight partition retained
        anchor initial final port = 1 ∨
      caiFuPhysicalUnaryWeight partition retained
        anchor initial final port = a ∨
      caiFuPhysicalUnaryWeight partition retained
        anchor initial final port = b ∨
      caiFuPhysicalUnaryWeight partition retained
        anchor initial final port = c := by
  classical
  by_cases hretained : Quotient.mk partition port = retained
  · simp [caiFuPhysicalUnaryWeight, hretained]
  have hbase : caiFuPhysicalUnaryWeight partition retained
      anchor initial final port =
      (if port = (anchor (Quotient.mk partition port)).val
        then final (Quotient.mk partition port)
        else initial (Quotient.mk partition port)) := by
    simp only [caiFuPhysicalUnaryWeight,
      hretained, ite_false]
  rw [hbase]
  by_cases hanchor : port =
      (anchor (Quotient.mk partition port)).val
  · rw [ite_eq_left hanchor]
    exact Or.inr (hweights (Quotient.mk partition port)).2.2
  · rw [ite_eq_right hanchor]
    exact Or.inr (hweights (Quotient.mk partition port)).1

/-- A direct star-gadget sum: one original constraint, one unary
on each physical tail port, and two external Boolean colours. The
retained port's unary has weight one. -/
noncomputable def caiFuPortStarBinarySum
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (original : Fin 2 → (Port → Fin 2) → K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (firstBit retainedBit : Fin 2) : K :=
  ∑ bits : Port → Fin 2,
    (if bits (anchor retained).val = retainedBit then 1 else 0) *
      (∏ port : Port,
        if bits port = 0 then 1 else
          caiFuPhysicalUnaryWeight partition retained
            anchor initial final port) *
      original firstBit bits

/-- The common-block sum has exactly the ordinary star-gadget
weight, indexed once by the physical tail ports. -/
theorem caiFuDirectBinarySum_eq_portStar
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (original : Fin 2 → (Port → Fin 2) → K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (firstBit retainedBit : Fin 2) :
    caiFuDirectBinarySum partition original retained
        anchor initial final firstBit retainedBit =
      caiFuPortStarBinarySum partition original retained
        anchor initial final firstBit retainedBit := by
  classical
  unfold caiFuDirectBinarySum caiFuPortStarBinarySum
  apply Finset.sum_congr rfl
  intro bits _
  rw [caiFuFiniteBlockTailWeight_one,
    caiFuOtherBlockAssignmentWeight_eq_physicalUnaries]
  ring

end SymPlGH.Bridge
