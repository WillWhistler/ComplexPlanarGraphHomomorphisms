module

public import SymPlGH.Core.ProbeHalfBraidCableNaturality

/-!
# Uniqueness of the transported code exchange

The common ordered current is nonzero. Its crossed cable is onto,
so either comparison determines the same exchange on the code
indices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {U V X : Type*} [Fintype U] [Fintype V] [Fintype X]
  [DecidableEq U] [DecidableEq V] [DecidableEq X] [Nonempty X]

/-- The transported half braid is unique. -/
theorem ProbeHalfBraid.transport_eq
    {cross transported : Matrix (V × U) (U × V) ℂ}
    {p : Matrix (X × U) (U × X) ℂ} {q : Matrix (X × V) (V × X) ℂ}
    (h : ProbeHalfBraid cross p q)
    (onto : successiveCablePassage p q * (successiveCablePassage p q)ᴴ = 1)
    (read : successiveCablePassage q p * (cross ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ transported) * successiveCablePassage p q) :
    transported = cross := by
  have natural := (probeHalfBraid_iff_cableNatural _ _ _).mp h
  change successiveCablePassage q p * (cross ⊗ₖ (1 : Matrix X X ℂ)) =
    ((1 : Matrix X X ℂ) ⊗ₖ cross) * successiveCablePassage p q at natural
  have comparison := congrArg (· * (successiveCablePassage p q)ᴴ) (read.symm.trans natural)
  simp only [Matrix.mul_assoc, onto, Matrix.mul_one] at comparison
  obtain ⟨x⟩ := ‹Nonempty X›
  ext v u
  simpa only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul] using
    congrFun (congrFun comparison (x,v)) (x,u)

end SymPlGH.CopyPartition
