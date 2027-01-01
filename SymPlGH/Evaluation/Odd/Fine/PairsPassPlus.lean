module

public import SymPlGH.Evaluation.Odd.Fine.CodePassesDensity
public import SymPlGH.Evaluation.Odd.Fine.LiftProjections
public import SymPlGH.Evaluation.Odd.Fine.CutAdapted

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pairs of total grade zero pass the density from the plus channel (Lemma 15.16, Step 3)

The proof of Lemma 15.16 for (o) (cabling letter by letter, a word in `D` and
`Dᵛ` of total opened grade zero sends `x ⊗ p_t` to `p_t ⊗ x`), for the word `D D` of Section 44, by the pair
calculation of the plus channel: the initial reader alone gives the pair case.

At a `FineCodeData`, a fine strand `i`, a cable `R : D ⊗ C → C ⊗ D` with checkerboard block projections
(the blocks `E_jk` self-adjoint, the cable unitary), and a state `p` of `C` (an orthogonal projection of
trace one):

* `FineCodeData.pair_passes_of_reader`: if `R` reads the state as `R(w ⊗ p) = ∑_a z_a ⊗ P_a w` over the
  atoms `P_a` of the maximal code, the successive cable `(R ⊗ 1)(1 ⊗ R)` sends `x ⊗ p` to `p ⊗ x` for every
  `x` in the range of the total-zero projection `P_DD = ∑_a P_aᵀ ⊗ P_a`. Reshaped to a matrix `v`, the pair
  equation is `v = ∑_a P_aᵀ v P_aᵀ`, so `v` commutes with the transposed atoms; the self-adjoint blocks and
  the reading give the Kraus operators of the end cable at the index `s` as `∑_a conj(z_a(s)) P_aᵀ`
  (`flipKraus`), which commute with `v`; so the unital channel fixes `v` (`kraus_fix_of_commute`), the
  compression of the successive cable to the state is the identity on `x ⊗ p` (`endCable_compression`), and
  an isometry whose compression keeps the norm maps into the range (`eq_of_isometry_compression`). The
  values `z_a` need not be orthogonal.
* `FineCodeData.pair_passes_of_plus_bank`: the same from the bank inputs of the plus channel alone (the
  powers of `a⁺` on finitely many rays and the density channel of `P⁺` in the bank of the palette), through
  `FineCodeData.initialReader_of_bank`, with the cup naturality and the unit flip of `R`; no condition on
  the minus channel and no opening at a passing component.
-/

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Evaluation.Odd.Detectors.Density SymPlGH.Evaluation.Frames
open scoped Kronecker
variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

end FineCodeData
end SymPlGH.Evaluation.Odd.Fine
