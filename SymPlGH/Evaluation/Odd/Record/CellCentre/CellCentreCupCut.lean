module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCupZ
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutOpened
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.LetterMapUnit
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSupp
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCoherence
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPassMul
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.R.RNatChainUnit
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSelfCable
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyPass
public import SymPlGH.Evaluation.Odd.Record.LetterCableState
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyFix
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostOpenedLaws
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreWirePass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassMovesColumns
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPremises
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The realization of the cup map of the centre is the end cut of the copies (Lemma 15.17)

See Section 15.

* `realNat_cupCut_code`: for a code over the field of the record, with natural realized projection and product, and
  a map `S` carried to the cut cable through the realization word, the realization of
  `M = λ⁻¹ (Δ ▷ U) α (U ◁ S) α⁻¹ (μ ▷ U) μ` for the cup `Δ = u μ^* (e ⊗ 1)` is `κ Σ_i μ (1 ⊗ c_i) μ (c_i ⊗ 1)`.
* `realNat_cupCut_centre`: the same for the code of the centre of the cell and the self-passage of the host after the
  centre projection, with the realized passages of the host through the letters (`hostPassOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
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
  Notation.PcY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CentresOneY Notation.EDagY Notation.AWY

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.cw Notation.HostY

section Code

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)
  {zs : N.τ} {hZ : N.G.code zs = K.codeR} (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)

/-- **The realized passages of the host through the letters**: the realized passage of the host at the letters of
the wire, zero at the other letters. -/
def hostPassOf (c : Fin (Rn).letters) :
    (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U) :=
  if h : c = cw false then h ▸ cellHostWirePass Y N R' X E hK hO K Pp false
  else if h' : c = cw true then h' ▸ cellHostWirePass Y N R' X E hK hO K Pp true
  else 0

end Code

section Centre

variable {zs : N.τ} {hZ : N.G.code zs = (zWordCode Y).codeR} (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X)
  (root : X.L.K)

end Centre

section Cell

set_option hygiene false in
local notation "NS" => openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L

open scoped Notation.NZ

set_option maxHeartbeats 2800000

set_option maxHeartbeats 400000

end Cell

set_option maxHeartbeats 200000

end SymPlGH.Evaluation.Odd.Record.RNatCell
