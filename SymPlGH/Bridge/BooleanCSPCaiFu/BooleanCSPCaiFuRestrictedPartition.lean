module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitiveDeleteTensor

/-!
# Quotient blocks after deleting a port

Restrict the primitive port equivalence relation to the surviving
ports. If the deleted port's old block has another port, every old
block is still represented. The restricted quotient is then exactly
equivalent to the original quotient, which is the geometry needed
to transport primitive factors through one-port unary contraction.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- Restriction of a physical port partition after deleting one
specified port. -/
def caiFuRestrictedPartition
    {Port : Type} (partition : Setoid Port)
    (removed : Port) :
    Setoid {port : Port // port ≠ removed} where
  r first second := partition.r first.val second.val
  iseqv := {
    refl := by intro first; exact partition.iseqv.refl first.val
    symm := by intro first second h; exact partition.iseqv.symm h
    trans := by
      intro first second third hfirst hsecond
      exact partition.iseqv.trans hfirst hsecond
  }

/-- Every restricted block has the original block containing the
same physical ports. -/
def caiFuRestrictedQuotientMap
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed)) :
    Quotient partition :=
  Quotient.liftOn block
    (fun port : {port : Port // port ≠ removed} =>
      Quotient.mk partition port.val)
    (by intro first second h; exact Quotient.sound h)

/-- The restricted quotient map sends the class of a surviving port to its class in the original
    partition. -/
@[simp] theorem caiFuRestrictedQuotientMap_mk
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (port : {port : Port // port ≠ removed}) :
    caiFuRestrictedQuotientMap partition removed
      (Quotient.mk
        (caiFuRestrictedPartition partition removed) port) =
      Quotient.mk partition port.val := rfl

/-- Deleting a port never merges two previously distinct primitive
blocks. -/
theorem caiFuRestrictedQuotientMap_injective
    {Port : Type} (partition : Setoid Port)
    (removed : Port) :
    Function.Injective
      (caiFuRestrictedQuotientMap partition removed) := by
  intro first second heq
  induction first using Quotient.inductionOn with
  | _ firstPort =>
    induction second using Quotient.inductionOn with
    | _ secondPort =>
      apply Quotient.sound
      have horiginal :
          Quotient.mk partition firstPort.val =
            Quotient.mk partition secondPort.val := by
        simpa only [caiFuRestrictedQuotientMap_mk]
          using heq
      have hrel : partition.r firstPort.val
          secondPort.val := Quotient.exact horiginal
      exact hrel

/-- If the deleted port's block has one surviving port, every old
block has a surviving representative. -/
theorem caiFuRestrictedQuotientMap_surjective
    {Port : Type} (partition : Setoid Port)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : partition.r survivor removed) :
    Function.Surjective
      (caiFuRestrictedQuotientMap partition removed) := by
  intro block
  induction block using Quotient.inductionOn with
  | _ port =>
    by_cases hport : port = removed
    · subst port
      refine ⟨Quotient.mk
        (caiFuRestrictedPartition partition removed)
          ⟨survivor, hsurvivor⟩, ?_⟩
      exact Quotient.sound hrelated
    · exact ⟨Quotient.mk
        (caiFuRestrictedPartition partition removed)
          ⟨port, hport⟩, rfl⟩

/-- When the deleted block survives, deletion induces a bijection
between the old and new primitive block indices. -/
noncomputable def caiFuRestrictedQuotientEquiv
    {Port : Type} (partition : Setoid Port)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : partition.r survivor removed) :
    Quotient (caiFuRestrictedPartition partition removed) ≃
      Quotient partition :=
  Equiv.ofBijective
    (caiFuRestrictedQuotientMap partition removed)
    ⟨caiFuRestrictedQuotientMap_injective
      partition removed,
      caiFuRestrictedQuotientMap_surjective
        partition removed survivor hsurvivor hrelated⟩

/-- A port of a restricted quotient block is also a port of its
original quotient block. -/
def caiFuRestrictedBlockPortMap
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed)) :
    caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed) block →
      caiFuPartitionPorts partition
        (caiFuRestrictedQuotientMap
          partition removed block) := by
  intro port
  refine ⟨port.val.val, ?_⟩
  have hblock := congrArg
    (caiFuRestrictedQuotientMap partition removed)
    port.property
  simpa only [caiFuRestrictedQuotientMap_mk]
    using hblock

/-- The restricted block port map keeps the underlying port. -/
@[simp] theorem caiFuRestrictedBlockPortMap_val
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (port : caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed) block) :
    (caiFuRestrictedBlockPortMap
      partition removed block port).val = port.val.val := rfl

/-- On every block other than the one containing the deleted port,
the restricted and original local port types are equivalent. -/
noncomputable def caiFuRestrictedOtherBlockPortEquiv
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hother : caiFuRestrictedQuotientMap
      partition removed block ≠
        Quotient.mk partition removed) :
    caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed) block ≃
      caiFuPartitionPorts partition
        (caiFuRestrictedQuotientMap
          partition removed block) := by
  classical
  let forward := caiFuRestrictedBlockPortMap
    partition removed block
  apply Equiv.ofBijective forward
  constructor
  · intro first second hvalue
    apply Subtype.ext
    apply Subtype.ext
    simpa [forward, caiFuRestrictedBlockPortMap]
      using congrArg Subtype.val hvalue
  · intro oldPort
    have hne : oldPort.val ≠ removed := by
      intro heq
      apply hother
      simpa [heq] using oldPort.property.symm
    let newPort : {port : Port // port ≠ removed} :=
      ⟨oldPort.val, hne⟩
    have hnewBlock : Quotient.mk
        (caiFuRestrictedPartition partition removed)
        newPort = block := by
      apply caiFuRestrictedQuotientMap_injective
        partition removed
      simpa only [caiFuRestrictedQuotientMap_mk]
        using oldPort.property
    refine ⟨⟨newPort, hnewBlock⟩, ?_⟩
    apply Subtype.ext
    rfl

/-- The restricted port equivalence on another block keeps the underlying port. -/
@[simp] theorem caiFuRestrictedOtherBlockPortEquiv_val
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hother : caiFuRestrictedQuotientMap
      partition removed block ≠
        Quotient.mk partition removed)
    (port : caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed) block) :
    ((caiFuRestrictedOtherBlockPortEquiv
      partition removed block hother port).val) =
        port.val.val := rfl

/-- For a block not containing `removed`, the inverse port equivalence after restriction leaves the
    underlying port unchanged. -/
@[simp] theorem caiFuRestrictedOtherBlockPortEquiv_symm_val
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hother : caiFuRestrictedQuotientMap
      partition removed block ≠
        Quotient.mk partition removed)
    (port : caiFuPartitionPorts partition
      (caiFuRestrictedQuotientMap
        partition removed block)) :
    ((caiFuRestrictedOtherBlockPortEquiv
      partition removed block hother).symm port).val.val =
        port.val := by
  have h := congrArg Subtype.val
    ((caiFuRestrictedOtherBlockPortEquiv
      partition removed block hother).apply_symm_apply port)
  simpa only [caiFuRestrictedOtherBlockPortEquiv_val]
    using h

/-- The restricted local ports of the deleted block are exactly its
old local ports with the deleted position removed. -/
noncomputable def caiFuRestrictedSelectedBlockPortEquiv
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed block =
        Quotient.mk partition removed) :
    caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed) block ≃
      {port : caiFuPartitionPorts partition
        (Quotient.mk partition removed) //
        port.val ≠ removed} := by
  classical
  let forward :
      caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed) block →
      {port : caiFuPartitionPorts partition
        (Quotient.mk partition removed) //
        port.val ≠ removed} := fun port =>
    ⟨⟨port.val.val, by
        have h := congrArg
          (caiFuRestrictedQuotientMap partition removed)
          port.property
        simpa only [caiFuRestrictedQuotientMap_mk,
          hselected] using h⟩,
      port.val.property⟩
  apply Equiv.ofBijective forward
  constructor
  · intro first second hvalue
    apply Subtype.ext
    apply Subtype.ext
    simpa [forward] using
      congrArg (fun port => port.val.val) hvalue
  · intro oldPort
    let newPort : {port : Port // port ≠ removed} :=
      ⟨oldPort.val.val, oldPort.property⟩
    have hnewBlock : Quotient.mk
        (caiFuRestrictedPartition partition removed)
        newPort = block := by
      apply caiFuRestrictedQuotientMap_injective
        partition removed
      simpa only [caiFuRestrictedQuotientMap_mk,
        hselected] using oldPort.val.property
    refine ⟨⟨newPort, hnewBlock⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rfl

end SymPlGH.Bridge
