module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreIdemCell
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The copies of the centre of the cell are fixed by the involution (Lemma 15.17, `CopyCutData.c_star`)

Lemma 15.17 and Section 13 (the involution of a special dagger Frobenius
algebra, `x ↦ (x^* ⊗ 1) m^* η`).

* `RecordDatum.star_of_costate`: a bimodule state is fixed by the involution when `η^* m (c ⊗ 1) = c^*`;
* `cellHost_coproductUnit`: the coproduct of the unit of the realized host is the realization of `u μ†`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

end SymPlGH.Evaluation.Odd.Record.RecordDatum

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
  Notation.PcY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CentresOneY

section Star

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.EDagY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The coproduct of the unit of the realized host** is the realization of `u μ†`, scaled by `ā b`. -/
theorem cellHost_coproductUnit :
    RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (cellHostMul Y N R' X E hK hO K))
        (cellHostUnit Y N R' X E hK hO K) =
      ((Rn).conj (X.ι K.a_field.choose) * X.ι K.b_field.choose) •
        realNatAt Y N R' X E hK hO (u ≫ (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint mu)
          ((EActY).comp_mem (CellWordCode.hu K) ((EActY).adjoint_mem (CellWordCode.hmu K)))
          (cellWordEquiv Y N R' X E (𝟙_ _))
          ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
            ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) := by
  have hma := (EActY).adjoint_mem (CellWordCode.hmu K)
  have h1 : RecordDatum.oadj (RLaws) (cellHostMul Y N R' X E hK hO K) =
      (Rn).conj (X.ι K.a_field.choose) • realNatAt Y N R' X E hK hO
        ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint mu) hma (cellWordEquiv Y N R' X E U)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) :=
    (oadj_smul (RLaws) _ _).trans
      (congrArg ((Rn).conj (X.ι K.a_field.choose) • ·) (oadj_realNatAt Y N R' X E hK hO (CellWordCode.hmu K) hma _ _))
  have h2 := ocomp_realNatAt Y N R' X E hK hO (CellWordCode.hu K) hma (cellWordEquiv Y N R' X E (𝟙_ _))
    (cellWordEquiv Y N R' X E U)
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)
  refine (congrArg (fun f => RecordDatum.ocomp (RLaws) f (cellHostUnit Y N R' X E hK hO K)) h1).trans ?_
  refine (ocomp_smul_left (laws := RLaws) _ _ _).trans ?_
  refine (congrArg ((Rn).conj (X.ι K.a_field.choose) • ·) ((ocomp_smul_right (laws := RLaws) _ _ _).trans
    (congrArg (X.ι K.b_field.choose • ·) h2))).trans ?_
  exact smul_smul _ _ _

end Star

end SymPlGH.Evaluation.Odd.Record.RNatCell
