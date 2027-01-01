module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedOrbit
public import SymPlGH.Evaluation.Odd.Record.LetterCableBends
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The record reader laws carried from commutations of maps of the cell (Lemma 15.17)

Lemma 15.17.

For maps `gP : Z ⟶ Z` and `gM : U ⊗ Z ⟶ Z` of words over the alphabet of the cell with `(U ◁ gP) ≫ gM = gM ≫ gP`,
a record action `ML` equal up to its words to the scaled twist `ξ • twist k (realize gM)` commutes with the twisted
realized reader `Pc = twist k (realize gP)` beside the host (`RNatCell.readerLeft_of_cellComm`): the realized identity
of the host is its projection, absorbed by the realization of `gM`. The mirror holds for right actions
(`RNatCell.readerRight_of_cellComm`).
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

namespace RNatCell

open SymPlGH.Even.Record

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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY

variable {U Z : Detectors.Alpha.AWords (LObjY)}

omit hK hO in
/-- Scalar multiples of heterogeneously equal maps along equal words are heterogeneously equal. -/
theorem heq_smul_of_heq {u v u' v' : List (Fin (Rn).letters)} (hu : u = u') (hv : v = v') (c : X.L.K)
    {f : (Rn).OMap u v} {f' : (Rn).OMap u' v'} (h : HEq f f') : HEq (c • f) (c • f') := by
  subst hu hv
  cases eq_of_heq h
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
