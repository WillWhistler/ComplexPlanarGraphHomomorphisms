module

public import SymPlGH.Core.LocalCopyNaturality
public import SymPlGH.Core.CopyUnitPlacement
public import SymPlGH.Core.Physical.PhysicalExchangeRepresentation

/-!
# Relabelling the colours of a code

See Lemma 13.19 (a code is determined by its self-passage on the COPY basis; nothing depends
on the names of the basis points). Relabelling the colours of a code along a bijection `e : C ≃ D`
carries its self-passage `R` to `R' = R` read on relabelled pairs (`relabelPorts`). The laws of the
opening of words (involution, self-adjointness, the fixed copied diagonal, the adjacent braid
relation, naturality for the COPY and the unit flip) pass to `R'`. This lets the opening of words on
`Fin (n + 2)` colours (`WordOpening`) be applied to any code with `n + 2` points, for instance the
fused code of a code family at full width.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix

variable {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] (e : C ≃ D)

/-- Relabel the colours on every wire of a cable. -/
def wireRelabel (n : ℕ) : (Fin n → D) ≃ (Fin n → C) := Equiv.arrowCongr (Equiv.refl (Fin n)) e.symm

/-- **The relabelled self-passage.** -/
def relabelPorts (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) : Matrix (Fin 2 → D) (Fin 2 → D) ℂ :=
  R.submatrix (wireRelabel e 2) (wireRelabel e 2)

variable {e}

/-- Localization commutes with the relabelling of colours. -/
theorem localizeMatrix_relabel {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : I ↪ J) (M : Matrix (I → C) (I → C) ℂ) :
    localizeMatrix f (M.submatrix (Equiv.arrowCongr (Equiv.refl I) e.symm)
        (Equiv.arrowCongr (Equiv.refl I) e.symm)) =
      (localizeMatrix f M).submatrix (Equiv.arrowCongr (Equiv.refl J) e.symm)
        (Equiv.arrowCongr (Equiv.refl J) e.symm) := by
  ext a b
  rw [Matrix.submatrix_apply, localizeMatrix_apply, localizeMatrix_apply]
  have off : EqualOffPorts f a b ↔
      EqualOffPorts f (Equiv.arrowCongr (Equiv.refl J) e.symm a) (Equiv.arrowCongr (Equiv.refl J) e.symm b) := by
    constructor
    · intro h j hj
      show e.symm (a j) = e.symm (b j)
      rw [h j hj]
    · intro h j hj
      have : e.symm (a j) = e.symm (b j) := h j hj
      exact e.symm.injective this
  by_cases h : EqualOffPorts f a b
  · have h' := off.mp h
    simp only [h, h', ↓reduceIte]
    rfl
  · have h' : ¬ EqualOffPorts f (Equiv.arrowCongr (Equiv.refl J) e.symm a)
        (Equiv.arrowCongr (Equiv.refl J) e.symm b) := fun h' => h (off.mpr h')
    simp only [h, h', ↓reduceIte]

local notation "g" n => Equiv.arrowCongr (Equiv.refl (Fin n)) (Equiv.symm e)

end SymPlGH.CopyPartition
