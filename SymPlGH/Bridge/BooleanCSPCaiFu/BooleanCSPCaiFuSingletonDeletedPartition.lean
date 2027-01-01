module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeWeightSelection

/-!
# Deleting a singleton primitive block

If the deleted physical port is an entire primitive block, the
restricted quotient has one fewer block. It is equivalent to the
old quotient with that singleton block excluded.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- When the removed port is alone in its primitive class, no
restricted quotient block maps to its old class. -/
theorem caiFuRestrictedQuotientMap_ne_singletonRemoved
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (hsingleton : ∀ port : Port,
      partition.r removed port → port = removed)
    (block : Quotient
      (caiFuRestrictedPartition partition removed)) :
    caiFuRestrictedQuotientMap partition removed block ≠
      Quotient.mk partition removed := by
  induction block using Quotient.inductionOn with
  | _ port =>
    intro h
    have hrel : partition.r removed port.val :=
      Quotient.exact h.symm
    exact port.property (hsingleton port.val hrel)

/-- After removing a singleton primitive block, the new quotient
is equivalent to all old blocks except the removed block. -/
noncomputable def caiFuRestrictedSingletonQuotientEquiv
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (hsingleton : ∀ port : Port,
      partition.r removed port → port = removed) :
    Quotient (caiFuRestrictedPartition partition removed) ≃
      {block : Quotient partition //
        block ≠ Quotient.mk partition removed} := by
  classical
  let forward : Quotient
      (caiFuRestrictedPartition partition removed) →
      {block : Quotient partition //
        block ≠ Quotient.mk partition removed} :=
    fun block =>
      ⟨caiFuRestrictedQuotientMap partition removed block,
        caiFuRestrictedQuotientMap_ne_singletonRemoved
          partition removed hsingleton block⟩
  apply Equiv.ofBijective forward
  constructor
  · intro first second heq
    apply caiFuRestrictedQuotientMap_injective
      partition removed
    exact congrArg Subtype.val heq
  · intro oldBlock
    obtain ⟨block, hblock⟩ := oldBlock
    induction block using Quotient.inductionOn with
    | _ port =>
      have hport : port ≠ removed := by
        intro h
        subst port
        exact hblock rfl
      refine ⟨Quotient.mk
        (caiFuRestrictedPartition partition removed)
        ⟨port, hport⟩, ?_⟩
      apply Subtype.ext
      rfl

/-- When `removed` forms a singleton block, the restricted singleton quotient equivalence sends a
    block to its image under the restricted quotient map. -/
@[simp] theorem caiFuRestrictedSingletonQuotientEquiv_val
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (hsingleton : ∀ port : Port,
      partition.r removed port → port = removed)
    (block : Quotient
      (caiFuRestrictedPartition partition removed)) :
    (caiFuRestrictedSingletonQuotientEquiv
      partition removed hsingleton block).val =
      caiFuRestrictedQuotientMap partition removed block := rfl

end SymPlGH.Bridge
