module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized native twist of the two vacua of the host of the cell (Lemmas 15.16 and 15.17)

Section 15 (the induced crossings), Lemma 15.16 (the twisted vacuum
`C_0 = D_0 ⊗_τ A_0`), Lemma 15.17 (the Frobenius cup of the vacuum pairs each block with itself through
the twist).

* `RNatCell.cellTwistMap`: **the native twist** `κ : B_false ⊗ B_true → B_true ⊗ B_false` of the two vacua of the host
  (the passage of the vacuum `false` through the word of the vacuum `true`); it is actual (`cellTwistMap_actual`), and
  so is its adjoint;
* `RNatCell.cellTwistRec`: **its realization at the record**, a map of the host word `[d, dᵛ]⁴` to itself;
* `RNatCell.cellTwistTheta`: **the twist at the vacuum `p` of a slot orbit**, the slot twist of the realized native
  twist by the permutation carrying the base to `p`, read at the bent datum;
* `RNatCell.cellTwistRec_adj_comp`: the adjoint of the realized twist followed by it is the realized identity of
  `B_true ⊗ B_false`, the realized projection of the two blocks.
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



/-- **The native twist of the two vacua of the host** (Lemma 15.16): the passage of the vacuum `false`
through the word of the vacuum `true`. -/
abbrev cellTwistMap : blockWord Y false ⊗ blockWord Y true ⟶ blockWord Y true ⊗ blockWord Y false :=
  (PassY).nativeTwist

/-- The native twist map is actual. -/
theorem cellTwistMap_actual : (cellTwistMap Y).hom ∈ (EActY).actual :=
  Detectors.Alpha.liftVacPassages_actual (D := ExtY) (S := (ExtY).side) (side := id)
    (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
    (FixY) (HutY) Y.vacLaw (VacY) false (blockWord Y true)

/-- The adjoint of the native twist map is actual. -/
theorem cellTwistMap_adjoint_actual :
    ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellTwistMap Y)).hom ∈ (EActY).actual :=
  (EActY).adjoint_mem (cellTwistMap_actual Y)

/-- **The realized native twist** at the record, on the host word. -/
abbrev cellTwistRec : (Rn).OMap (cellWord Y N R' X E (blockWord Y false ⊗ blockWord Y true))
    (cellWord Y N R' X E (blockWord Y true ⊗ blockWord Y false)) :=
  realNat Y N R' X E hK hO (cellTwistMap Y) (cellTwistMap_actual Y)

/-- **The adjoint of the realized twist followed by the realized twist** is the realized identity of the two blocks
in the order of the host. -/
theorem cellTwistRec_adj_comp :
    RecordDatum.ocomp (RLaws) (cellTwistRec Y N R' X E hK hO)
        (RecordDatum.oadj (RLaws) (cellTwistRec Y N R' X E hK hO)) =
      realNat Y N R' X E hK hO (𝟙 (blockWord Y true ⊗ blockWord Y false)) ((EActY).id_mem _) := by
  have hu : (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellTwistMap Y) ≫ cellTwistMap Y =
      𝟙 (blockWord Y true ⊗ blockWord Y false) := (PassY).unitary false _
  have h1 := oadj_realNatAt Y N R' X E hK hO (cellTwistMap_actual Y) (cellTwistMap_adjoint_actual Y)
    (cellWordEquiv Y N R' X E (blockWord Y false ⊗ blockWord Y true))
    (cellWordEquiv Y N R' X E (blockWord Y true ⊗ blockWord Y false))
  have h2 := ocomp_realNatAt Y N R' X E hK hO (cellTwistMap_adjoint_actual Y) (cellTwistMap_actual Y)
    (cellWordEquiv Y N R' X E (blockWord Y true ⊗ blockWord Y false))
    (cellWordEquiv Y N R' X E (blockWord Y false ⊗ blockWord Y true))
    (cellWordEquiv Y N R' X E (blockWord Y true ⊗ blockWord Y false))
  have h3 := realNatAt_congr Y N R' X E hK hO hu ((EActY).comp_mem (cellTwistMap_adjoint_actual Y)
    (cellTwistMap_actual Y)) ((EActY).id_mem _) (cellWordEquiv Y N R' X E (blockWord Y true ⊗ blockWord Y false))
    (cellWordEquiv Y N R' X E (blockWord Y true ⊗ blockWord Y false))
  exact ((congrArg (RecordDatum.ocomp (RLaws) (cellTwistRec Y N R' X E hK hO)) h1).trans h2).trans h3

open scoped Notation.Rb_3 Notation.lawsb_3

/-- **The twist at the vacuum `p` of a slot orbit**: the slot twist of the realized native twist by the permutation
carrying the base to `p`, read at the bent datum. -/
abbrev cellTwistTheta (O : RecordDatum.SlotOrbit (Rb)) (p : O.V) :=
  O.mapAt (lawsb) (cellTwistRec Y N R' X E hK hO) p

end RNatCell

end SymPlGH.Evaluation.Odd.Record
