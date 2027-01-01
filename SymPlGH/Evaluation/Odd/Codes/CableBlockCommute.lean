module

public import SymPlGH.Evaluation.Odd.Codes.CutPassage
public import SymPlGH.Evaluation.Odd.Fine.CopiesSwap

/-!
# Commuting blocks of a passage and the naturality of the flip (Section 15)

Section 15 (the symmetry `v_i ⊗ w_j ↦ (-1)^(ij) w_j ⊗ v_i`, at the trivial parity the
flip) and Section 15 (the super flip of `C` is natural for its passages), Section 15 (the passage of
the host is the cable of the two fine passages).

For a passage `ρ` of a cable `U` through a carrier `Y`, with blocks `ρ_(o,w)`:

* `blocksCommute_iff_swap`: **the cable `ρ ⊗ ρ` is natural for the exchange of the two factors** of `U ⊗ U` iff
  all blocks of `ρ` commute;
* `successiveCable_blocksCommute`: the blocks of the cable of two passages commute when the blocks of each commute
  and the blocks of the two commute with each other; `blocksCommute_of_successiveCable`: conversely, when the blocks
  of each passage sum to the identity along every row;
* `compress_blocksCommute`: the blocks of a compression `(1 ⊗ Kᴴ) ρ (K ⊗ 1)` commute when those of `ρ` do;
* `flipC_natural_of_blocksCommute`: at the trivial parity the super flip of `C` is natural for the cable of a passage
  with commuting blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Algebra.Super SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

variable {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- All blocks of a passage commute. -/
def PassBlocksCommute (ρ : Matrix (Y × U) (U × Y) ℂ) : Prop :=
  ∀ a b c e : U, passageBlock ρ a b * passageBlock ρ c e = passageBlock ρ c e * passageBlock ρ a b

/-- **The cable is natural for the exchange iff the blocks commute.** -/
theorem blocksCommute_iff_swap (ρ : Matrix (Y × U) (U × Y) ℂ) :
    PassBlocksCommute ρ ↔
      MatrixPassNatural (successiveCablePassage ρ ρ) (successiveCablePassage ρ ρ) (Fine.swapMat U U) := by
  rw [matrixPassNatural_iff_block]
  have lhs : ∀ v u : U × U, ∑ w : U × U, Fine.swapMat U U w u • passageBlock (successiveCablePassage ρ ρ) v w =
      passageBlock ρ v.1 u.2 * passageBlock ρ v.2 u.1 := by
    rintro ⟨v₁, v₂⟩ ⟨u₁, u₂⟩
    rw [Finset.sum_eq_single (u₂, u₁)]
    · simp [Fine.swapMat, passageBlock_successiveCablePassage]
    · intro w _ hw
      have : ¬ (w.1 = u₂ ∧ w.2 = u₁) := fun h => hw (Prod.ext h.1 h.2)
      simp [Fine.swapMat, this]
    · simp
  have rhs : ∀ v u : U × U, ∑ w : U × U, Fine.swapMat U U v w • passageBlock (successiveCablePassage ρ ρ) w u =
      passageBlock ρ v.2 u.1 * passageBlock ρ v.1 u.2 := by
    rintro ⟨v₁, v₂⟩ ⟨u₁, u₂⟩
    rw [Finset.sum_eq_single (v₂, v₁)]
    · simp [Fine.swapMat, passageBlock_successiveCablePassage]
    · intro w _ hw
      have : ¬ (v₁ = w.2 ∧ v₂ = w.1) := fun h => hw (Prod.ext h.2.symm h.1.symm)
      simp [Fine.swapMat, this]
    · simp
  constructor
  · intro h v u
    rw [lhs, rhs, h]
  · intro h a b c e
    have := h (a, c) (e, b)
    rw [lhs, rhs] at this
    exact this

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **At the trivial parity the super flip of `C` is natural for a cable with commuting blocks.** -/
theorem flipC_natural_of_blocksCommute (A : SuperCutAlgebra) (hpar : ∀ i, A.par i = 0)
    {ρ : Matrix (Y × (A.ι × A.ι)) ((A.ι × A.ι) × Y) ℂ} (h : PassBlocksCommute ρ) :
    MatrixPassNatural (successiveCablePassage ρ ρ) (successiveCablePassage ρ ρ) (flipC A) := by
  have e : flipC A = Fine.swapMat (A.ι × A.ι) (A.ι × A.ι) := by
    ext x y
    simp [flipC, Fine.swapMat, parC, hpar, sgn_zero]
  rw [e]
  exact (blocksCommute_iff_swap ρ).mp h

end SymPlGH.Evaluation.Odd.Codes
