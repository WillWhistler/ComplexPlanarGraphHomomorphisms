module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadTensor
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedPassage
public import SymPlGH.Evaluation.Odd.Fine.MergedCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The old cable of the vacuum lifts at the cell and its merge law (Lemmas 15.17 and 15.16)

Lemma 15.17 (in its proof, the base change: the realisation of a lift at the first pair of slots of `K` is
`X^1 := F_B(U X)`; old naturality: the maps defining the representative of a chain are natural for the passages of
another copy `B`; (b): independent products and identified slots; (d): `F_R(X_)` is the direct sum over the position
pairs `c` of the transported `X^c`, each with its passage), Lemma 15.16 (the passage `r_T` of a
lift through a word), Lemma 13.19 (the passage of the reference through a carrier; the passage through a word
is the successive passage through its letters).

At the cell of a support pair (`RNatCell`), for the vacuum lift `x` of the cell (the letter `Xl` of the alphabet of the
two vacuum lifts, with the coordinates `Xc` of its realization word) and a word `U` over the alphabet (coordinates `Yw`
of its base word):

* `cellLetterPass x U` (`Ĉ`): the transport (`cellTransport`) of the passage of the strand of the lift through `U`, in
  the coordinates `(T × Yw) × Xc ← T × (Xc × Yw)`, `T = Fin k` the old regular frame;
* `cellFramePass x` (`Π_X`): the lift passing the old regular frame, the adjoint of the passage `compPass` of the frame
  through the carrier of `Xc`; `cellFramePassOn x p` (`Π′_X`): the lift passing the old frame and then `p` adjoined
  pairs, the second by `slotPairsPass`;
* `cellOld x U := Ĉ * Π_X`: **the old cable** of the lift through the opened word;
* `cellOldOn x p U`: **the cable through the frame with `p` adjoined pairs**, the sum over the merges `m_c` of the
  copies of `Ĉ` (Lemma 15.17) followed by `Π′_X`;
* `cellCable_merge`: **the merge law** `cellOldOn (1 ⊗ (m_c ⊗ 1)) = ((m_c ⊗ 1) ⊗ 1) cellOld`, from the naturality of
  the passage of the frame for the merges (`adjoinedPass_adjoint_merge`: COPY by the magic blocks, the exchanges by
  the braid relations, Lemma 13.19) and the orthogonality of the merges; `cellCable_merge_adjoint`: its adjoint form,
  with no unitarity; `cellCable_merge_assoc`: the same with the word regrouped (`Yw ≃ W × V`);
* `cellOldOf x J U`, `cellCable_mergeOf`, `cellCable_mergeOf_adjoint`: the same for a finite type `J` of pairs;
* `cellOld_adjoint_mul`, `cellOld_mul_adjoint`, `cellOldOn_adjoint_mul`, `cellOldOn_mul_adjoint`: the cables are partial
  isometries with the initial and final projections of `Ĉ`, carried by the merges (the passages of the frames are
  unitary); `cellOldOn_unitary_of`: unitary when `Ĉ` is.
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

/-! ### The old cable -/

/-- **The letter of the vacuum lift `x` of the cell.** -/
abbrev cellLiftLetter (x : Bool) : Detectors.Alpha.AWords (LObjY) := FreeMonoidalCategory.of (Sum.inr (Sum.inr x))

/-- **The carrier of the realization word of the vacuum lift `x`**: the carrier of its base word. -/
abbrev cellLiftCar (x : Bool) : S.outer.Carrier (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) :=
  Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))

/-! ### The merge law -/

/-! ### A finite type of pairs -/

/-- **The merges of the pairs `J`** are isometries with orthogonal ranges summing to the identity. -/
theorem cell_merge_family_of (J : Type) [Fintype J] [DecidableEq J] (eJ : J ≃ Fin (Fintype.card J)) : MergeFamily
    (mergeCoord S.outer Y.O J eJ) :=
  ⟨mergeCoord_adjoint_mul S.outer Y.O J eJ, mergeCoord_sum S.outer Y.O J eJ⟩

/-! ### The cables are partial isometries -/

end RNatCell

end SymPlGH.Evaluation.Odd.Record
