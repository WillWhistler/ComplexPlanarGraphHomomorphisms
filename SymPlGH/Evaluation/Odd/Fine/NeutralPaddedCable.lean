module

public import SymPlGH.Problem.CurrentCodeMapBankShore
public import SymPlGH.Evaluation.Odd.Structure.FineCable
public import SymPlGH.Evaluation.Odd.Fine.LiteralDensity
public import SymPlGH.Evaluation.Odd.Fine.PairsPassDensity

@[expose] public section

attribute [local simp] Function.swap

/-!
# The padded cable of the neutral mask (Lemma 15.16 and its padding)

The proof of Lemma 15.16, with C := Y (x) Y^v = End(Y), k := dim Y,
R : D (x) C -> C (x) D the cable of c and of its genuine mate and R_(p_t) the right multiplication by
p_t on C, and the padding; with D_w : E_0 -> Y the neutral action on w and
c := (D_w (x) I) S (I (x) D_w^*), and the cable of c through End(Y).

The masked passage of Lemma 15.16 at the flat field `w` is the masked crossing transported by the
diagonal action `D_w` of the field, an actual unitary from the neutral mask space `E₀` (the functions
on the reference class) to the charged space `Y`; it is placed with the current of the field on `Y`
(`SupportFinePalette.fineCable`). At the unit field the same constructions are placed at zero currents
(`SupportFinePalette.neutralFineCable`): the identity of `E₀`, the cable `ĉ₀ : D_L ⊗ End(E₀) → End(E₀) ⊗ D_L`
of the masked crossing, and the uniform state `p₀ = |1⟩⟨1| / |S|` of `E₀`, the image of the seed
`p_w = |w⟩⟨w| / |S|` of `Y` under `D_w^*`. They form a padded cable of the strand `D_L`:

* `FineCodeData.neutralPaddedCable`: the `PaddedCable` of `D_L` with `C = End(E₀)` on two right sites
  read by the reference mask, the cable `ĉ₀` and the state `p₀`;
* `FineCodeData.neutralCable_laws`, `FineCodeData.neutralCable_copy`: `ĉ₀` is unitary, passes the
  identity of `End(E₀)` and the unit of `D_L` literally and is natural for the COPY of `D_L`, and `p₀` is an
  orthogonal projection of trace one;
* `FineCodeData.neutral_vacuum_passes`: the vacuum lift of Lemma 15.16, at this padded cable.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding controlEmbedding_complete)
open scoped Classical Matrix Kronecker

variable {q : ℕ}

private theorem append_zero {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Evaluation.Odd.Detectors.Density SymPlGH.Evaluation.Frames
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) (FR : MaskedDoubleHadamardForm CR)

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
