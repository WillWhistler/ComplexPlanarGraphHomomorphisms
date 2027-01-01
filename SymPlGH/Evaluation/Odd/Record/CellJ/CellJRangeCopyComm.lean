module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyTotalZero
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyCut
public import SymPlGH.Evaluation.Odd.Structure.BlockUnits
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The multiplications by the copies commute with the realized range `J′ = (Λ ⊗ Λ) T₀` (Lemma 15.17)

Lemma 15.17 and its proof (multiplication on either side by a block unit preserves loops
by the two module laws, so on opened copies these are commuting orthogonal projections; the grade
projections are kept by the crossings).

At the cell, for a code on a word `U` realized as a host of opened maps, the loop projection `Λ`, the vacuum `P` and
the total-zero projection `T`, and an opened state `x` (a copy of the centre) in the ranges of `Λ` and of `P`, the
readings of `L_x` and `R_x` commute with the reading of the realized `J′ = (Λ ⊗ Λ) T` on either letter:

* the outer cases (`L_x` on the first letter, `R_x` on the second) from the module laws of `Λ` and the vacuum laws of
  `T` (`cellJRange_stateLMul_whiskerRight_comm`, `cellJRange_stateRMul_whiskerLeft_comm`);
* the middle cases (`R_x` on the first letter, `L_x` on the second) from these, the range of `J′` in that of `Λ ⊗ Λ`,
  and `Λ L_x = Λ R_x` on the range of `Λ` (`cellCopy_comm_of_crossed`)
  (`cellJRange_stateRMul_whiskerRight_comm`, `cellJRange_stateLMul_whiskerLeft_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY SymPlGH.Evaluation.Odd.Record.Notation.EDagY
  Notation.cw

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

set_option hygiene false in
local notation "cwU" => cellWordEquiv Y N R' X E U

set_option hygiene false in
local notation "pr2" => (RecordDatum.appendIdx (cwU) (cwU)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm

set_option hygiene false in
local notation "tL3" => (RecordDatum.appendIdx (pr2) (cwU)).trans
  ((WAY) ((AlphY).rword U ++ (AlphY).rword U) ((AlphY).rword U)).symm

set_option hygiene false in
local notation "tR3" => (RecordDatum.appendIdx (cwU) (pr2)).trans
  ((WAY) ((AlphY).rword U) ((AlphY).rword U ++ (AlphY).rword U)).symm

open scoped Notation.RN Notation.RA

set_option hygiene false in
local notation "MH" => cellHostMul Y N R' X E hK hO K

set_option hygiene false in
local notation "EH" => cellHostE Y N R' X E hK hO K

set_option hygiene false in
local notation "oc" => RecordDatum.ocomp (RLaws)

set_option hygiene false in
local notation "ot" => RecordDatum.otensor (RLaws)

open scoped Notation.aK

set_option hygiene false in
local notation "mapA" => List.map_append (f := cw) (l₁ := (AlphY).rword U) (l₂ := (AlphY).rword U)

open scoped Notation.wR

set_option hygiene false in
local notation "HW" => (⟨cellHostWord Y N R' X E U⟩ : RecordDatum.WordCat (RLaws))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
