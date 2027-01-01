module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCableTensor
public import SymPlGH.Evaluation.Odd.Record.CableReindex
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passage of a vacuum strand through a tensor product of words, on the pairs of coordinates (Lemma 15.17)

Lemmas 13.19, 15.16 and 15.17.

At the cell, when the identities of `U` and `V` transport to `1`, the transport of the passage of the strand of the
vacuum lift `x` through `U ⊗ V`, read on the pairs of coordinates of the base words, is the left tensor rule of its
passage through `V` through the compressed passage of the base word of `U`, after the right tensor rule of its passage
through `U` (`cellTransport_strand_tensor_pairs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.ExtCY_2 Notation.RngY
  Notation.WAY Notation.CBaseY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2
  Notation.bw

/-- **The transport of a map beside a word on its left, as a transport**, when the identity of the word transports
to `1`. -/
theorem cellTransport_whiskerLeft_reix (U : Detectors.Alpha.AWords (LObjY)) {V W : Detectors.Alpha.AWords (LObjY)}
    (h : V ⟶ W) (hU : (CTY) (𝟙 U) = 1) :
    (CTY) (U ◁ h) = reix ((WAY) ((AlphY).rword U) ((AlphY).rword V)) ((WAY) ((AlphY).rword U) ((AlphY).rword W))
      (openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort Y.O.res.ι)
        ((CTY) h)) := by
  have e1 : (CTY) (U ◁ h) = (CTY) (𝟙 U ⊗ₘ h) := congrArg _ (MonoidalCategory.id_tensorHom U h).symm
  exact e1.trans ((reix_eq_of_submatrix _ _ _ _ rfl).trans (congrArg (reix _ _) (cellPairMat_whiskerLeft Y U h hU)))

/-- **The transport of a map beside a word on its right, as a transport**, when the identity of the word transports
to `1`. -/
theorem cellTransport_whiskerRight_reix {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W)
    (V : Detectors.Alpha.AWords (LObjY)) (hV : (CTY) (𝟙 V) = 1) :
    (CTY) (g ▷ V) = reix ((WAY) ((AlphY).rword U) ((AlphY).rword V)) ((WAY) ((AlphY).rword W) ((AlphY).rword V))
      (openWhiskerRight _ ((CTY) g)) := by
  have e1 : (CTY) (g ▷ V) = (CTY) (g ⊗ₘ 𝟙 V) := congrArg _ (MonoidalCategory.tensorHom_id g V).symm
  exact e1.trans ((reix_eq_of_submatrix _ _ _ _ rfl).trans (congrArg (reix _ _) (cellPairMat_whiskerRight Y g V hV)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
