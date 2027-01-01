module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopySupportSum
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockRoot
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The copies of the centre of the cell sum to the realized unit of the host (Lemma 15.17)

Lemma 15.17 (the code of the centre has the unit of the host divided by `d_B^(1/2)`).

With the square root `√d_B` of the block dimension in the field of the record (`cellBlockRoot`), the copies of the
centre of the cell at the slots of its sort sum to the realized unit of the uncut host
(`sum_centreCopy_eq_hostUnit`): they sum to `√d_B` times the realized unit of the code of the centre, which is the
realized unit of the uncut host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.CRY Notation.YB
  Notation.PcY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CentresOneY Notation.LiftsY_2 Notation.URealY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.EDagY Notation.U₀Y_2

section HostSum

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws

/-- **The copies of the centre of the cell sum to the realized unit of the uncut host** (Lemma 15.17), at
the root `√d_B` of the block dimension in the field of the record. -/
theorem sum_centreCopy_eq_hostUnit {zs : N.τ} {hZ : N.G.code zs = (zWordCode Y).codeR}
    (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) :
    ∑ i, centreCopy E hK hO hF (cellBlockRoot Y X) i = cellHostUnit Y N R' X E hK hO (wholeHostCode Y) :=
  (sum_centreCopy_unit E hK hO hF (cellBlockRoot Y X)).trans
    (hU_conv Y N R' X E hK hO (cellBlockRoot Y X) (cellBlockRoot_spec Y X)).symm

end HostSum

end SymPlGH.Evaluation.Odd.Record.RNatCell
