module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSingletonGroupedProductDeletion

/-!
# Regrouping singleton primitive factors

When a fine primitive partition is discrete on one coarse block, its
fine blocks in that block are indexed exactly by the physical ports.
This equivalence identifies their grouped factor with a product of
unary factors in the same port order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Fine blocks inside a coarse block are the individual physical
ports when the fine relation is discrete there. -/
noncomputable def caiFuDiscreteFineBlocksEquiv
    {Port : Type} (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (coarseBlock : Quotient coarse)
    (hdiscrete : ∀ first second : Port,
      Quotient.mk coarse first = coarseBlock →
      fine.r first second → first = second) :
    caiFuPartitionPorts coarse coarseBlock ≃
      {block : Quotient fine //
        caiFuPartitionQuotientMap fine coarse hcontains block =
          coarseBlock} := by
  classical
  let forward : caiFuPartitionPorts coarse coarseBlock →
      {block : Quotient fine //
        caiFuPartitionQuotientMap fine coarse hcontains block =
          coarseBlock} :=
    fun port => ⟨Quotient.mk fine port.val, port.property⟩
  apply Equiv.ofBijective forward
  constructor
  · intro first second h
    apply Subtype.ext
    apply hdiscrete first.val second.val first.property
    exact Quotient.exact (congrArg Subtype.val h)
  · intro block
    obtain ⟨representative, hrep⟩ :=
      Quotient.exists_rep block.val
    have hcoarse : Quotient.mk coarse representative =
        coarseBlock := by
      change caiFuPartitionQuotientMap fine coarse hcontains
        (Quotient.mk fine representative) = coarseBlock
      rw [hrep]
      exact block.property
    refine ⟨⟨representative, hcoarse⟩, ?_⟩
    apply Subtype.ext
    exact hrep

/-- The grouped product can be indexed directly by the fine blocks
that map into the chosen coarse block. -/
theorem caiFuGroupedPartitionFactor_eq_subtypeProduct
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient coarse)
    (localBits : caiFuPartitionPorts coarse coarseBlock → Fin 2) :
    caiFuGroupedPartitionFactor fine coarse hcontains
      factor coarseBlock localBits =
    ∏ block : {block : Quotient fine //
        caiFuPartitionQuotientMap fine coarse hcontains block =
          coarseBlock},
      factor block.val
        (fun port => localBits
          (caiFuFinePortToCoarsePort fine coarse hcontains
            block.val coarseBlock block.property port)) := by
  classical
  unfold caiFuGroupedPartitionFactor
  let s : Finset (Quotient fine) := Finset.univ.filter
    (fun block =>
      caiFuPartitionQuotientMap fine coarse hcontains block =
        coarseBlock)
  let f : Quotient fine → K := fun block =>
    if hblock : caiFuPartitionQuotientMap fine coarse
        hcontains block = coarseBlock then
      factor block
        (fun port => localBits
          (caiFuFinePortToCoarsePort fine coarse
            hcontains block coarseBlock hblock port))
    else 1
  have hs : ∀ block : Quotient fine,
      block ∈ s ↔
        caiFuPartitionQuotientMap fine coarse hcontains block =
          coarseBlock := by
    intro block
    simp [s]
  change (∏ block : Quotient fine, f block) = _
  have hfilter :
      (∏ block : Quotient fine, f block) =
        ∏ block ∈ s, f block := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro block _
    by_cases hblock :
        caiFuPartitionQuotientMap fine coarse
          hcontains block = coarseBlock <;>
      simp [f, hblock]
  rw [hfilter]
  calc
    (∏ block ∈ s, f block) =
        ∏ block : {block : Quotient fine //
          caiFuPartitionQuotientMap fine coarse hcontains block =
            coarseBlock}, f block.val :=
      Finset.prod_subtype s hs f
    _ = _ := by
      apply Finset.prod_congr rfl
      intro block _
      simp [f, block.property]

/-- A grouped factor over a coarse block split into fine singleton
blocks is exactly the product of its physical unary factors. -/
theorem caiFuGroupedPartitionFactor_eq_singletonProduct
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient coarse)
    (hdiscrete : ∀ first second : Port,
      Quotient.mk coarse first = coarseBlock →
      fine.r first second → first = second)
    (localBits : caiFuPartitionPorts coarse coarseBlock → Fin 2) :
    caiFuGroupedPartitionFactor fine coarse hcontains
      factor coarseBlock localBits =
    caiFuSingletonFactorProduct
      (fun port state =>
        factor (Quotient.mk fine port.val) (fun _ => state))
      localBits := by
  classical
  let equiv := caiFuDiscreteFineBlocksEquiv fine coarse
    hcontains coarseBlock hdiscrete
  rw [caiFuGroupedPartitionFactor_eq_subtypeProduct]
  unfold caiFuSingletonFactorProduct
  rw [← Equiv.prod_comp equiv]
  apply Finset.prod_congr rfl
  intro port _
  change factor (Quotient.mk fine port.val)
      (fun finePort => localBits
        (caiFuFinePortToCoarsePort fine coarse hcontains
          (Quotient.mk fine port.val) coarseBlock
          port.property finePort)) =
    factor (Quotient.mk fine port.val) (fun _ => localBits port)
  congr 1
  funext finePort
  have hrelated : fine.r port.val finePort.val :=
    Quotient.exact finePort.property.symm
  have heq : port.val = finePort.val :=
    hdiscrete port.val finePort.val port.property hrelated
  apply congrArg localBits
  apply Subtype.ext
  exact heq.symm

end SymPlGH.Bridge
