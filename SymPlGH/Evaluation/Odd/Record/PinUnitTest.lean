module

public import SymPlGH.Evaluation.Odd.Record.MarkedMarginalPassed

/-!
# The unit test of a first marginal at every pin (Lemma 15.17)

Lemma 15.17 (the relative units: left multiplication by the relative unit at a pin is, through the embedding, the pin
indicator).

A candidate first marginal `F` (with markers `Q_p`) passes the **unit test at the pin `t`** when the relative unit
`P_t η` of the code of the centre acts, through `F`, as it acts by the centre: the junction block `Q_t` beside the
identity (`PinUnitTest`). For a map `f = E_Jᴴ R E_Z` with `R` commuting with the pin indicators and both embeddings
carrying the relative units to the pin indicators (`E P_t = Δ_t E`), `f` carries the relative units to the relative
units (`pinMask_intertwine`); so when `f` carries the unit to the unit and the relative unit of the comparison code at
every pin acts by its block, the unmarked marginal of `f` passes the unit test at every pin (`unit_of_every_pin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {X X' H H' Pn Y₁ Y₂ Hm : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype H]
  [DecidableEq H] [Fintype H'] [DecidableEq H'] [Fintype Pn] [DecidableEq Pn] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂] [Fintype Hm] [DecidableEq Hm]

/-- **The unit test of a marked first marginal at a pin**: the relative unit `P_t η` of the code of the centre acts
through `F` by the junction block `Q_t` beside the identity:
`Σ_z (P_t η)(z) Σ_(a, p) F((a, p), z) ρ_a (Q_p ⊗ 1) = Q_t ⊗ 1`. -/
def PinUnitTest (ηt : H → ℂ) (F : H' × Hm → H → ℂ) (ρ : H' → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (Q : Hm → Matrix Y₁ Y₁ ℂ) (Qt : Matrix Y₁ Y₁ ℂ) : Prop :=
  ∑ z, ηt z • ∑ x, F x z • (ρ x.1 * (Q x.2 ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) = Qt ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)

end SymPlGH.Evaluation.Odd.Record
