module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPassMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyCut
public import SymPlGH.Evaluation.Odd.Structure.BlockUnits
public import SymPlGH.Evaluation.Odd.Structure.NativeSpan
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The multiplications by the states of the vacuum commute with the realized total-zero projection (Lemma 15.17)

See Lemma 15.17.

At the cell, for a code on a word `U` (projection `e`, product `μ`) realized as a host of opened maps, an actual
vacuum `P : U ⟶ U` and an actual pair map `T : U ⊗ U ⟶ U ⊗ U` with the vacuum laws
`(((P ⊗ e) μ) ⊗ e) T = α (P ⊗ T) α⁻¹ (μ ⊗ e)` and `(e ⊗ ((e ⊗ P) μ)) T = α⁻¹ (T ⊗ P) α (e ⊗ μ)`:

* `realNat_vacLeft_law`, `realNat_vacRight_law`: the vacuum laws of the realized maps;
* `stateLMul_whiskerRight_comm_realNat`, `stateRMul_whiskerLeft_comm_realNat`: **for an opened state `x` with
  `P x = x`, the left multiplication by `x` on the first letter and the right multiplication by `x` on the second
  letter commute with the reading of the realized `T`**.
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

without_info_trees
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

without_info_trees
open scoped SymPlGH.Evaluation.Odd.Record.Notation.Rn

without_info_trees
open scoped SymPlGH.Evaluation.Odd.Record.Notation.RLaws

without_info_trees
open scoped Notation.YB_2

without_info_trees
open scoped Notation.RngY_2

without_info_trees
open scoped Notation.ExtCY

without_info_trees
open scoped Notation.WAY_3

without_info_trees
open scoped Notation.LObjY_2

without_info_trees
open scoped Notation.AlphY_2

without_info_trees
open scoped Notation.EActY_2

without_info_trees
open scoped Notation.cw

without_info_trees
variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

without_info_trees
set_option hygiene false in
local macro "cwU" : term => `(cellWordEquiv Y N R' X E U)

without_info_trees
set_option hygiene false in
local macro "pr2" : term =>
  `((RecordDatum.appendIdx (cwU) (cwU)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)

without_info_trees
set_option hygiene false in
local macro "tL3" : term => `((RecordDatum.appendIdx (pr2) (cwU)).trans
  ((WAY) ((AlphY).rword U ++ (AlphY).rword U) ((AlphY).rword U)).symm)

without_info_trees
set_option hygiene false in
local macro "tR3" : term => `((RecordDatum.appendIdx (cwU) (pr2)).trans
  ((WAY) ((AlphY).rword U) ((AlphY).rword U ++ (AlphY).rword U)).symm)

without_info_trees
set_option hygiene false in
local macro "RN" : term => `(realNat Y N R' X E hK hO)

without_info_trees
set_option hygiene false in
local macro "RA" : term => `(realNatAt Y N R' X E hK hO)

without_info_trees
set_option hygiene false in
local macro "MH" : term => `(cellHostMul Y N R' X E hK hO K)

without_info_trees
set_option hygiene false in
local macro "EH" : term => `(cellHostE Y N R' X E hK hO K)

without_info_trees
set_option hygiene false in
local macro "oc" : term => `(RecordDatum.ocomp (RLaws))

without_info_trees
set_option hygiene false in
local macro "ot" : term => `(RecordDatum.otensor (RLaws))

without_info_trees
set_option hygiene false in
local macro "aK" : term => `(X.ι K.a_field.choose)

without_info_trees
set_option hygiene false in
local macro "hwU" : term => `(cellHostWord Y N R' X E U)

without_info_trees
set_option hygiene false in
local macro "mapA" : term => `(List.map_append (f := cw) (l₁ := (AlphY).rword U) (l₂ := (AlphY).rword U))

without_info_trees

/-! ### The supports of the realized maps -/

without_info_trees

/-! ### The readings -/

without_info_trees
end RNatCell

end SymPlGH.Evaluation.Odd.Record
