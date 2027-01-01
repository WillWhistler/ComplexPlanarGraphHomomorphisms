module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistTheta
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMaps
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized native twist has a left inverse on the projection of the host (Lemmas 15.16 and 15.17)

Lemma 15.16 (the twisted vacuum `C_0 = D_0 ⊗_τ A_0`), Lemma 15.17.

For a code on the word `B_true ⊗ B_false` of the two vacua of the host, the projection of the realized host absorbs
the adjoint of the realized native twist followed by the twist (`RNatCell.cellHostE_twist_adj`), at the base and at
every vacuum of a slot orbit (`RNatCell.mapAt_cellHostE_twistTheta_adj`): the premise `θ' ≫ θ ≫ E = E` of the mirror
up to the twist, with `θ'` the adjoint of `θ`.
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



variable {e : blockWord Y true ⊗ blockWord Y false ⟶ blockWord Y true ⊗ blockWord Y false}
  {mu : (blockWord Y true ⊗ blockWord Y false) ⊗ (blockWord Y true ⊗ blockWord Y false) ⟶
    blockWord Y true ⊗ blockWord Y false}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ blockWord Y true ⊗ blockWord Y false}
  (K : CellWordCode Y (blockWord Y true ⊗ blockWord Y false) e mu u)

/-- **The projection of the realized host absorbs the adjoint of the realized twist followed by the twist.** -/
theorem cellHostE_twist_adj :
    RecordDatum.ocomp (RLaws) (cellHostE Y N R' X E hK hO K)
        (RecordDatum.ocomp (RLaws) (cellTwistRec Y N R' X E hK hO)
          (RecordDatum.oadj (RLaws) (cellTwistRec Y N R' X E hK hO))) =
      cellHostE Y N R' X E hK hO K := by
  rw [cellTwistRec_adj_comp]
  have h := ocomp_realNatAt Y N R' X E hK hO ((EActY).id_mem _)
    (CellWordCode.he K) (cellWordEquiv Y N R' X E (blockWord Y true ⊗ blockWord Y false))
    (cellWordEquiv Y N R' X E (blockWord Y true ⊗ blockWord Y false))
    (cellWordEquiv Y N R' X E (blockWord Y true ⊗ blockWord Y false))
  have h2 := realNatAt_congr Y N R' X E hK hO (Category.id_comp e) ((EActY).comp_mem ((EActY).id_mem _)
    (CellWordCode.he K)) (CellWordCode.he K) (cellWordEquiv Y N R' X E (blockWord Y true ⊗ blockWord Y false))
    (cellWordEquiv Y N R' X E (blockWord Y true ⊗ blockWord Y false))
  exact h.trans h2

open scoped Notation.Rb_3 Notation.lawsb_3

set_option maxHeartbeats 800000 in
/-- **At every vacuum of a slot orbit the projection of the realized host absorbs the adjoint of the twist followed
by the twist**, the slot twists of the base identity. -/
theorem mapAt_cellHostE_twistTheta_adj (O : RecordDatum.SlotOrbit (Rb)) (p : O.V) :
    RecordDatum.ocomp (lawsb) (O.mapAt (lawsb) (cellHostE Y N R' X E hK hO K) p)
        (RecordDatum.ocomp (lawsb) (cellTwistTheta Y N R' X E hK hO O p)
          (RecordDatum.oadj (lawsb) (cellTwistTheta Y N R' X E hK hO O p))) =
      O.mapAt (lawsb) (cellHostE Y N R' X E hK hO K) p := by
  have lT : (Rb).LeftLinear (cellTwistRec Y N R' X E hK hO) := (Rn).leftLinear_leftExtend (RLaws) _
  have lE : (Rb).LeftLinear (cellHostE Y N R' X E hK hO K) := (Rn).leftLinear_leftExtend (RLaws) _
  unfold cellTwistTheta RecordDatum.SlotOrbit.mapAt
  rw [← RecordDatum.otwist_oadj, ← RecordDatum.otwist_ocomp (lawsb) _ lT,
    ← RecordDatum.otwist_ocomp (lawsb) _ lE]
  exact congrArg (RecordDatum.otwist (lawsb) (O.shift p)) (cellHostE_twist_adj Y N R' X E hK hO K)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
