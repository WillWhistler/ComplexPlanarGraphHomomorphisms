module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCup
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyOrth
public import SymPlGH.Decision.Bounded.Normal
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreField
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreIdemCell
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBundlePass
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreOldProducer
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The realized cup of the centre of the cell (Lemma 15.17)

Lemma 15.17 (`b (Z ⊗ 1) w = Σ_i p_i ⊗ p_i`), Lemma 15.23.

* `realNatAt_centreCup_jSrc`: the realized cup `u (μ^*) (e ⊗ 1)` of a code over the field of the record, on the
  coordinates of the juxtaposed record words, is `κ Σ_i c_i ⊗ c_i`.
* `realNatAt_zCup`: the same for the code of the centre of the cell, with the copies scaled by `√d_B`, when the
  entries of the code of the centre lie in the field of the record.
* `realNatAt_centreCup_cell`: the same for a new code of the cell realized in opened words, where the copies are
  opened bimodule maps (`obimod_centreCopy_cell`).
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
  Notation.PcY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CentresOneY Notation.EDagY Notation.AWY

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.cw

/-- The cup `u (μ^*) (e ⊗ 1)` of a code. -/
abbrev CellWordCode.cup {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (_ : CellWordCode Y U e mu u) :
    𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U ⊗ U :=
  u ≫ (AWY).adjoint mu ≫ (e ▷ U)

section Generic

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {zs : N.τ} {hZ : N.G.code zs = K.codeR} (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)

end Generic

variable {zs : N.τ} {hZ : N.G.code zs = (zWordCode Y).codeR} (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X)
  (root : X.L.K)

section Cell

open scoped Notation.DtK

end Cell

end SymPlGH.Evaluation.Odd.Record.RNatCell
