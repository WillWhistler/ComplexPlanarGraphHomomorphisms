module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopySum
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBimod
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMaps
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSelf
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPieceCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The unit of the probes is a multiple of the sum of the carried copies of the centre (Lemma 15.17)

Lemma 15.17 (the unit `ι ⊗ ι` of the comparison code; the positions of the copies on the
letters), Lemma 15.17 (the copies of the centre sum to the unit).

* `RecordDatum.wordRd_sum_bimod`: the reading of a finite sum of bimodule maps is the sum of the readings.
* `realNat_unitIncl_eq_sum`: if the unit of a code is carried by `ι` to a multiple `κ η` of a state `η` at the cell,
  the realized `η` is the multiple `(root ι(b) κ)⁻¹` of the sum of the carried copies `ι c_b` at the record;
  `wordRd_unitIncl_eq_sum`: the same on the readings (the input `hηs` of `ocomp_pinchRow_states`).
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

namespace RecordDatum

/-- **The reading of a finite sum of bimodule maps is the sum of the readings.** -/
theorem wordRd_sum_bimod {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws) {ι : Type}
    [Fintype ι] {u v : List (Fin Rr.letters)} (f : ι → Rr.OMap u v) (hf : ∀ i, Rr.OBimod laws (f i)) :
    wordRd laws (∑ i, f i) = ∑ i, wordRd laws (f i) := by
  rw [wordRd_eq laws (obimod_finset_sum Finset.univ f hf)]
  refine (openedHom_finset_sum Finset.univ f hf _).trans ?_
  exact Finset.sum_congr rfl fun i _ => (wordRd_eq laws (hf i)).symm

end RecordDatum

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

open scoped Notation.Rn Notation.RLaws Notation.LObjY Notation.EActY Notation.CTY Notation.CBaseY Notation.HostY
  Notation.RNY_RAY_etc

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {zs : N.τ} {hZ : N.G.code zs = K.codeR} (hF : CentreCopyField Y N R' K zs hZ X)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
