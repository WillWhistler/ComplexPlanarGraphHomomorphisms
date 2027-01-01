module

public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction
public import SymPlGH.Evaluation.Odd.Codes.PinSliceCut
public import SymPlGH.Evaluation.Odd.Record.CompReaderMiddle
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins
public import SymPlGH.Evaluation.Odd.Codes.PinReadAction
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The structural pin support of the turned action of the centre (Lemma 15.17)

Lemma 15.17 (the code `Z` of the centre: the span of its block units, which act on `S` as
orthogonal projections), Lemma 15.17 (reading the diagonal at the common reference: the turned action of the copy `i`
of the centre is the multiplication by its block unit, `κ(j_i ⊗ x) = x p_i`).

At the cell, for a code `K` on the host word with projection `e` (the code of the centre, `zWordCode`), the turned
action `A = centreTurnAct κ e` of the coordinates `(p, v)` of the opened host word ends in the junction block `Q_p` of
its pin (`hout`, given by `centreTurnAct_out`) and is fixed by the range of the code (`centreTurnAct_range`). If every
vector of the range acts by a combination of the junction blocks
(`Σ_w embR_(w a) A_w = Σ_p λ_(a p) Q_p`; at the centre the range is
spanned by the points `z_c`, and `z_c` acts by the block `Q_(σ c)` of one pin), then every coordinate acts by a
multiple of the block of its pin (`centreTurnAct_pinScalar`): `A_(p, v) = c_(p, v) Q_p`,
`c_(p, v) = Σ_a conj embR_((p, v) a) λ_(a p)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.HostY

variable {e : (HostY).obj ⟶ (HostY).obj}

/-- The junction blocks of `Wᵛ` at the copied pair are orthogonal idempotents. -/
theorem cellWvPinBlock_orth (p p' : oneSlotPt S) :
    cellWvPinBlock Y (cellPairPt S) p * cellWvPinBlock Y (cellPairPt S) p' =
      if p = p' then cellWvPinBlock Y (cellPairPt S) p else 0 :=
  (cellWvB_magic Y).rowProduct (cellPairPt S) p p'

end RNatCell

end SymPlGH.Evaluation.Odd.Record
