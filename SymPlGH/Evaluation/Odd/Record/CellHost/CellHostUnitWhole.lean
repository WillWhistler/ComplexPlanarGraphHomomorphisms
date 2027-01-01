module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitScale
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.Cut.CutNestedCups
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The realized unit of the host of the cell and its slot twists (Lemma 15.17)

Lemma 15.17.

The unit of the realized host of the cell (`cellHostUnit` at `wholeHostCode`) is the scale `b` of the unit times the
realized unscaled unit (`cellHostUnit_wholeHostCode`), which is `1/q` times the nested cups of the record cut on their
inner wires at the realized positions of the two probes (`realNat_hostUnit₀_inv_q`); the cut is that of `M_b = bW`,
so the unit of `M_b` is the identity of `bW`. A slot twist carries the realized unscaled unit to the same nested cups
cut at the twisted positions (`otwist_realNat_hostUnit₀`); the nested cup of the record is the nested cup of the wire
letter `Wᵛ` (`sideCupRec_eq_nestedCupOf`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.cw Notation.YB Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY
  Notation.ExtCY_2 Notation.EDagY Notation.crWord Notation.RY Notation.Cfc Notation.EWY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y

/-- **The unit of the realized host of the cell** (Lemma 15.17): the scale `b` of the unit times the realized
unscaled unit. -/
theorem cellHostUnit_wholeHostCode :
    cellHostUnit Y N R' X E hK hO (wholeHostCode Y) =
      X.ι (wholeHostCode Y).b_field.choose • realNat Y N R' X E hK hO (Unit₀Y) (CellWordCode.hu (wholeHostCode Y)) :=
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
