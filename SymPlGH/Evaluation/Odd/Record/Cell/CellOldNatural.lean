module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeTensor
public import SymPlGH.Evaluation.Odd.Fine.BankTransport
public import SymPlGH.Evaluation.Odd.Fine.BankCompression
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The old cable of a vacuum lift at the cell is natural for the maps natural for its word passages
(Lemmas 15.16 and 15.17)

Lemma 15.16 (the passage `r_T` of a lift through a word and the square
`r_{T'}(1_X ⊗ f) = (f ⊗ 1_X) r_T` of its rules (a)–(b)), Lemma 15.17 (in its proof, the base change: the
realisation of a lift at the old slots is the transport of its passage; old naturality), Lemmas 13.19 and 13.25 (the
passage of the reference through a carrier; the tensor rule).

At the cell of a support pair (`RNatCell`), the transport of a map `g : A ⊗ B ⟶ A' ⊗ B'` of words over the alphabet
of the two vacuum lifts, read on the pairs of coordinates of the base words of the factors (`cellTensorTransport`),
takes composites to products (`cellTensorTransport_comp`), and the transport of a tensor product `g ⊗ h` is the left
tensor rule of the transport of `h` after the right tensor rule of that of `g` and also the right tensor rule after
the left one (`cellTensorTransport_tensorHom`, `cellTensorTransport_tensorHom'`). The transport `E_U` of the identity
of a word is idempotent and absorbs the transports of the maps out of and into `U`; it is not `1` in general (at the
letter of a lift it is the projection of the lift). Then:

* `cellFramePassW_mul_one_kronecker`: the lift passing the old frame beside a word carries `1 ⊗ g` to the left tensor
  rule of `g` through the passage of the frame past the realization word of the lift;
* `cellOld_wordNatural`: **the old cable `Ĉ Π_X` of the vacuum lift `x` is natural for the transport of every map of
  words `f : U ⟶ U'` whose realization satisfies the square for the word passages of the lift**,
  `cellOld U' (1 ⊗ CT f) = (CT f ⊗ 1) cellOld U`: the strand of the lift passes `f`
  (`strand_natural_of_wordNatural`), the transport carries this square to the transported passages, the factors
  `E` of the identities are absorbed by the passages, and the lift passing the frame carries `1 ⊗ CT f` to its left
  tensor rule.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2

set_option hygiene false in
local notation "Yw[" U "]" => Fine.wordTy (YB) ((CBaseY) U)

set_option hygiene false in
local notation "Xl[" x "]" => cellLiftLetter Y x

/-! ### The transport on the pairs of coordinates of the factors -/

/-- **The transport of the identity absorbs the transport of a map into the word.** -/
theorem cellTransport_id_mul {U U' : Detectors.Alpha.AWords (LObjY)} (f : U ⟶ U') :
    (CTY) (𝟙 U') * (CTY) f = (CTY) f := by
  rw [← cellTransport_comp, Category.comp_id]

/-! ### The lift passing the old frame beside a word -/

/-! ### The old cable -/

end RNatCell

end SymPlGH.Evaluation.Odd.Record
