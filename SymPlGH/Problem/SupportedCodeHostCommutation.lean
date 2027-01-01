module

public import SymPlGH.Core.SplitExpectationCodeCommutative
public import SymPlGH.Problem.NativeFine.NativeFineMonodromyChannel
public import SymPlGH.Problem.Ordinary.OrdinaryCodeHostCommutation

/-!
# An actual anchored channel commutes with its common code

Each literal ancillary slice belongs to the multiplicity-one code.
Consequently the full placed host operator commutes with any fixed
code matrix at its retained site.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.SupportedAnchoredExpectation

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z] [Nonempty Z]
  {word : Fin n → Bool} {current : Fin n → R.PortCurrent}
  {J : Matrix (Fin n → Fin l ⊕ Fin r) (I × I) ℂ}
  {E : Matrix (I × I) (I × I) ℂ}

/-- The paid channel controls every ancillary coefficient at
the same host cut. -/
theorem commute_unitaryHost_of_common
    (D : SplitExpectationModel I E) (one : ∀ a, D.multiplicity a = 1)
    (common : ∀ B, SupportedAnchoredExpectation (I := I) R word current J B → B * E = E)
    (T : Matrix (I × Z) (I × Z) ℂ)
    (member : SupportedAnchoredExpectation (I := I) R word current J (unitaryHostChannel T))
    (X : Matrix I I ℂ) (fixed : D.commutantChannel *ᵥ entries X = entries X) :
    Commute T (X ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  apply PlacedUniformCodeModel.unitaryTensor_commutes_of_coefficients
  intro z
  have slice := kraus_mem_commonCode D common (unitaryHostKraus T) Fintype.card_pos member z
  exact D.commute_of_codeFixed one _ X slice fixed

end SymPlGH.TwoSorted.SupportedAnchoredExpectation
