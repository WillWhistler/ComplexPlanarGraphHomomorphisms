module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDiscreteGroupedFactor

/-!
# Common primitive geometry under deletion

The pairwise common partition is the union of the two compatible
primitive relations. Restricting its physical ports commutes with
taking that union. This identifies the surviving common block used
by the selected-factor proof of Cai–Fu Theorem 3.5.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- Mapping a surviving fine block into its surviving coarse block
and then to the old quotient equals mapping to the old fine quotient
first. This is the block-index square behind grouped-factor
deletion. -/
theorem caiFuRestrictedQuotientMap_naturality
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition fine removed)) :
    caiFuRestrictedQuotientMap coarse removed
        (caiFuPartitionQuotientMap
          (caiFuRestrictedPartition fine removed)
          (caiFuRestrictedPartition coarse removed)
          (fun {_ _} h => hcontains h) block) =
      caiFuPartitionQuotientMap fine coarse hcontains
        (caiFuRestrictedQuotientMap fine removed block) := by
  induction block using Quotient.inductionOn with
  | _ port => rfl

/-- A fine partition that is discrete on a coarse block remains
discrete on the surviving coarse block after one physical port is
removed. -/
theorem caiFuDiscreteBlock_restrict
    {Port : Type}
    (fine coarse : Setoid Port)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : coarse.r survivor removed)
    (hdiscrete : ∀ first second : Port,
      Quotient.mk coarse first =
        Quotient.mk coarse removed →
      fine.r first second → first = second)
    (first second : {port : Port // port ≠ removed})
    (hblock : Quotient.mk
        (caiFuRestrictedPartition coarse removed) first =
      Quotient.mk
        (caiFuRestrictedPartition coarse removed)
          ⟨survivor, hsurvivor⟩)
    (hrel : (caiFuRestrictedPartition fine removed).r
      first second) :
    first = second := by
  have hfirstSurvivor : coarse.r first.val survivor :=
    (Quotient.exact hblock :
      (caiFuRestrictedPartition coarse removed).r
        first ⟨survivor, hsurvivor⟩)
  have hfirstRemoved : coarse.r first.val removed :=
    coarse.iseqv.trans hfirstSurvivor hrelated
  apply Subtype.ext
  exact hdiscrete first.val second.val
    (Quotient.sound hfirstRemoved) hrel

/-- In the discrete side of a coarse block, the removed port is a
singleton primitive factor, including globally outside the chosen
coarse block. -/
theorem caiFuDiscreteBlock_removedSingleton
    {Port : Type}
    (fine coarse : Setoid Port)
    (removed : Port)
    (hdiscrete : ∀ first second : Port,
      Quotient.mk coarse first =
        Quotient.mk coarse removed →
      fine.r first second → first = second) :
    ∀ port : Port, fine.r removed port → port = removed := by
  intro port hrel
  exact (hdiscrete removed port rfl hrel).symm

/-- A port of the surviving selected coarse block is the same
physical port in the old coarse block. -/
def caiFuDeletedSelectedCoarsePortToOld
    {Port : Type}
    (coarse : Setoid Port)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : coarse.r survivor removed)
    (port : caiFuPartitionPorts
      (caiFuRestrictedPartition coarse removed)
      (Quotient.mk
        (caiFuRestrictedPartition coarse removed)
          ⟨survivor, hsurvivor⟩)) :
    caiFuPartitionPorts coarse
      (Quotient.mk coarse removed) :=
  ⟨port.val.val, by
    have hsurvivorBlock :
        Quotient.mk coarse port.val.val =
          Quotient.mk coarse survivor := by
      have h := congrArg
        (caiFuRestrictedQuotientMap coarse removed)
        port.property
      simpa only [caiFuRestrictedQuotientMap_mk] using h
    exact hsurvivorBlock.trans (Quotient.sound hrelated)⟩

/-- A port of the survivor's class after deleting `removed` is sent to the same underlying port. -/
@[simp] theorem caiFuDeletedSelectedCoarsePortToOld_val
    {Port : Type}
    (coarse : Setoid Port)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : coarse.r survivor removed)
    (port : caiFuPartitionPorts
      (caiFuRestrictedPartition coarse removed)
      (Quotient.mk
        (caiFuRestrictedPartition coarse removed)
          ⟨survivor, hsurvivor⟩)) :
    (caiFuDeletedSelectedCoarsePortToOld coarse
      removed survivor hsurvivor hrelated port).val =
        port.val.val := rfl

/-- A whole fine block remains whole on the surviving common block
when one of its ports is removed and the block has a surviving port. -/
theorem caiFuWholeFineBlock_restrict
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : fine.r survivor removed)
    (hwhole : CaiFuWholeFineBlock fine coarse hcontains
      (Quotient.mk coarse removed)) :
    CaiFuWholeFineBlock
      (caiFuRestrictedPartition fine removed)
      (caiFuRestrictedPartition coarse removed)
      (fun {_ _} h => hcontains h)
      (Quotient.mk
        (caiFuRestrictedPartition coarse removed)
          ⟨survivor, hsurvivor⟩) := by
  obtain ⟨wholeBlock, hmap, hunique⟩ := hwhole
  apply caiFuWholeFineBlock_of_class_eq
    (caiFuRestrictedPartition fine removed)
    (caiFuRestrictedPartition coarse removed)
    (fun {_ _} h => hcontains h)
    (Quotient.mk
      (caiFuRestrictedPartition coarse removed)
        ⟨survivor, hsurvivor⟩)
    ⟨survivor, hsurvivor⟩ rfl
  intro port
  constructor
  · intro hcoarse
    have hcoarseOld : coarse.r removed port.val :=
      coarse.iseqv.trans
        (coarse.iseqv.symm (hcontains hrelated))
        hcoarse
    have hportBlock :
        caiFuPartitionQuotientMap fine coarse hcontains
            (Quotient.mk fine port.val) =
          Quotient.mk coarse removed := by
      exact Quotient.sound (coarse.iseqv.symm hcoarseOld)
    have hremovedBlock :
        caiFuPartitionQuotientMap fine coarse hcontains
            (Quotient.mk fine removed) =
          Quotient.mk coarse removed := rfl
    have hportFine :
        Quotient.mk fine port.val =
          Quotient.mk fine removed :=
      (hunique _ hportBlock).trans
        (hunique _ hremovedBlock).symm
    exact fine.iseqv.trans hrelated
      (Quotient.exact hportFine.symm)
  · intro hfine
    exact hcontains hfine

/-- If a coarse block through a chosen port is whole, its unique
fine block is the fine block of that same physical port. -/
theorem caiFuWholeFineBlock_selected_unique
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (anchor : Port)
    (hwhole : CaiFuWholeFineBlock fine coarse hcontains
      (Quotient.mk coarse anchor)) :
    ∀ block : Quotient fine,
      caiFuPartitionQuotientMap fine coarse hcontains block =
        Quotient.mk coarse anchor →
      block = Quotient.mk fine anchor := by
  obtain ⟨wholeBlock, _, hunique⟩ := hwhole
  intro block hblock
  exact (hunique block hblock).trans
    (hunique (Quotient.mk fine anchor) rfl).symm

/-- The physical-port equivalence for a whole block selected by a
particular port. -/
noncomputable def caiFuWholeFinePortEquivAt
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (anchor : Port)
    (hwhole : CaiFuWholeFineBlock fine coarse hcontains
      (Quotient.mk coarse anchor)) :
    caiFuPartitionPorts fine
        (Quotient.mk fine anchor) ≃
      caiFuPartitionPorts coarse
        (Quotient.mk coarse anchor) :=
  caiFuWholeFinePortEquiv fine coarse hcontains
    (Quotient.mk coarse anchor)
    (Quotient.mk fine anchor) rfl
    (caiFuWholeFineBlock_selected_unique
      fine coarse hcontains anchor hwhole)

/-- The whole fine port equivalence keeps the underlying port. -/
@[simp] theorem caiFuWholeFinePortEquivAt_val
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (anchor : Port)
    (hwhole : CaiFuWholeFineBlock fine coarse hcontains
      (Quotient.mk coarse anchor))
    (port : caiFuPartitionPorts fine
      (Quotient.mk fine anchor)) :
    (caiFuWholeFinePortEquivAt fine coarse
      hcontains anchor hwhole port).val = port.val := rfl

/-- Selecting the same surviving physical port before or after
passing from a whole fine block to its common coarse block gives
the same old coarse port. -/
theorem caiFuWholeDeletedPort_square
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : fine.r survivor removed)
    (hwholeOld : CaiFuWholeFineBlock fine coarse hcontains
      (Quotient.mk coarse removed))
    (hwholeNew : CaiFuWholeFineBlock
      (caiFuRestrictedPartition fine removed)
      (caiFuRestrictedPartition coarse removed)
      (fun {_ _} h => hcontains h)
      (Quotient.mk
        (caiFuRestrictedPartition coarse removed)
          ⟨survivor, hsurvivor⟩))
    (newPort : caiFuPartitionPorts
      (caiFuRestrictedPartition fine removed)
      (Quotient.mk
        (caiFuRestrictedPartition fine removed)
          ⟨survivor, hsurvivor⟩)) :
    let oldEquiv := caiFuWholeFinePortEquivAt
      fine coarse hcontains removed hwholeOld
    let newEquiv := caiFuWholeFinePortEquivAt
      (caiFuRestrictedPartition fine removed)
      (caiFuRestrictedPartition coarse removed)
      (fun {_ _} h => hcontains h)
      ⟨survivor, hsurvivor⟩ hwholeNew
    let fineSelected := caiFuRestrictedSelectedPortEquiv
      fine removed
      (Quotient.mk
        (caiFuRestrictedPartition fine removed)
          ⟨survivor, hsurvivor⟩)
      (Quotient.sound hrelated)
    let coarseSelected := caiFuRestrictedSelectedPortEquiv
      coarse removed
      (Quotient.mk
        (caiFuRestrictedPartition coarse removed)
          ⟨survivor, hsurvivor⟩)
      (Quotient.sound (hcontains hrelated))
    oldEquiv (fineSelected newPort).val =
      (coarseSelected (newEquiv newPort)).val := by
  dsimp
  apply Subtype.ext
  rfl

end SymPlGH.Bridge
