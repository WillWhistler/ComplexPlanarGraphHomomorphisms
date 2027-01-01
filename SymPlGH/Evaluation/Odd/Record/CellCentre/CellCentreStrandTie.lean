module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableNat
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Family
public import SymPlGH.Decision.Spaces.Pair.StrandDetectors
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortRealized
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOldCable
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOld
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The strand of a vacuum lift through the word of the code of the centre, inverted (Section 15)

Lemma 15.16 (the passage of a lift through a word is the passage through its
realization word, compressed), Section 15 (the realization of a letter; the symmetry of the lifts),
Lemma 15.17 (the mutual symmetries of the bundles), Lemma 15.16 (the host is the cable of the strands).

* `split_of_isometry`, `adjoint_eq_of_comp`: two facts of dagger categories;
* `RNatCell.liftIota`, `RNatCell.liftKappa`, `RNatCell.liftIota_kappa`: the realization of the letter of the lift `x`
  in the word of its realization list, split by its reverse;
* `RNatCell.cellStrand_pass_liftLetter`, `RNatCell.cellStrand_liftRange`, `RNatCell.cellHost_pass_liftLetter`: the
  strands and the host pass the letter of the lift as the compression of their passages through the word of its
  realization list;
* `RNatCell.cellStrandAdj_host`: **the inverse of the passage of the strand of `x` through the host (the word of the
  code of the centre) is the passage of the host through the word of the realization list of `x`, compressed by the
  realization of the lift**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Split

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] (dg : MonoidalDagger 𝒞)

end Split

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY

/-- The word of the realization list of the lift `x` in the reading at the pair has the realization list as its
realization list. -/
theorem liftWire_rword (x : Bool) :
    (AlphY).rword ((RY).wire ((AlphY).rword (cellLiftLetter Y x))).obj = (AlphY).rword (cellLiftLetter Y x) :=
  (congrArg (AlphY).rword (wire_obj (LObjY) (cellWireWords Y) (fun _ => rfl) _)).trans
    (Record.rword_wire _ _ _ _ _ _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
