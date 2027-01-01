module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSignatureCommonRefinement

/-!
# Global assignments as localBits assignments on partition blocks

A port partition gives a genuine equivalence between a Boolean
assignment on all physical ports and one Boolean assignment on each
block's physical ports. This is the exact coordinate conversion
needed to transport Cai–Fu Lemma 2.25's common factorization into
the blockwise tensor identity of Theorem 3.5.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Global Boolean assignments and dependent families of localBits
block assignments are equivalent. -/
noncomputable def caiFuPartitionAssignmentEquiv
    {Port : Type} (partition : Setoid Port) :
    (Port → Fin 2) ≃
      ((block : Quotient partition) →
        caiFuPartitionPorts partition block → Fin 2) where
  toFun bits block port := bits port.val
  invFun localBits port :=
    localBits (Quotient.mk partition port) ⟨port, rfl⟩
  left_inv bits := by
    funext port
    rfl
  right_inv localBits := by
    funext block port
    rcases port with ⟨port, hblock⟩
    cases hblock
    rfl

/-- The partition assignment equivalence reads the bit of each port in its block. -/
@[simp] theorem caiFuPartitionAssignmentEquiv_apply
    {Port : Type} (partition : Setoid Port)
    (bits : Port → Fin 2)
    (block : Quotient partition)
    (port : caiFuPartitionPorts partition block) :
    (caiFuPartitionAssignmentEquiv partition bits)
      block port = bits port.val :=
  rfl

/-- The inverse partition assignment equivalence reads the local bit of each port in its block. -/
@[simp] theorem caiFuPartitionAssignmentEquiv_symm_apply
    {Port : Type} (partition : Setoid Port)
    (localBits : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2)
    (port : Port) :
    ((caiFuPartitionAssignmentEquiv partition).symm
      localBits) port =
      localBits (Quotient.mk partition port) ⟨port, rfl⟩ :=
  rfl

/-- A table factored over a port partition becomes the literal
product of its localBits factor tables when evaluated on a dependent
family of block assignments. -/
theorem caiFuPartitionFactorization_onLocalAssignments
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
    (localBits : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2) :
    table ((caiFuPartitionAssignmentEquiv partition).symm
      localBits) =
      scalar *
        ∏ block : Quotient partition,
          factor block (localBits block) := by
  classical
  rw [hfactor]
  congr 1
  apply Finset.prod_congr rfl
  intro block _
  congr 1
  funext port
  have h := congrFun
    (congrFun
      ((caiFuPartitionAssignmentEquiv partition).apply_symm_apply localBits)
      block) port
  simpa using h

end SymPlGH.Bridge
