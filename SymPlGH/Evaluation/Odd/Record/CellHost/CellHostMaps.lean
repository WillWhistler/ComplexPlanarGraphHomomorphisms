module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The host of the cell at the record with the wire (Lemma 15.17)

Lemma 15.17 (a code is realized in the opened word of the letters of its realization),
Lemma 15.17.

A code on a word `U` over the alphabet of the cell (`CellWordCode`: a projection `e`, an unscaled product `mu` and an
unscaled unit `u`, actual, with the scales `a`, `b` in the field) is realized at the record of the datum with the wire
on the record word of `U` (`cellHostWord`): the projection `cellHostE`, the product `cellHostMul = a F(mu)` in the
coordinates of the juxtaposed record words, and the unit `cellHostUnit = b F(u)`. The laws of the code over the
alphabet give the support laws of the realized maps (`cellHostE_idem`, `cellHostE_adj`, `cellHostE_mul`,
`cellHostMul_tensorE`, `cellHostE_unit`), through the functoriality of the realization in given coordinates and its
monoidality.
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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY

/-- The realization in given coordinates depends only on the map. -/
theorem realNatAt_congr {U W : Detectors.Alpha.AWords (LObjY)} {g g' : U ⟶ W} (h : g = g')
    (hg : g.hom ∈ (EActY).actual) (hg' : g'.hom ∈ (EActY).actual) {x y : List (Fin (Rn).letters)}
    (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)) :
    realNatAt Y N R' X E hK hO g hg ex ey = realNatAt Y N R' X E hK hO g' hg' ex ey := by
  subst h
  rfl

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The host word of a code on a word over the alphabet of the cell**: the record word of the word. -/
abbrev cellHostWord (U : Detectors.Alpha.AWords (LObjY)) : List (Fin (Rn).letters) := cellWord Y N R' X E U

/-- **The projection of the realized host**: the realization of the projection of the code. -/
def cellHostE : (Rn).OMap (cellHostWord Y N R' X E U) (cellHostWord Y N R' X E U) :=
  realNat Y N R' X E hK hO e (CellWordCode.he K)

/-- **The product of the realized host**: the scale `a` times the realization of the unscaled product, in the
coordinates of the juxtaposed record words. -/
def cellHostMul : (Rn).OMap (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U) (cellHostWord Y N R' X E U) :=
  X.ι K.a_field.choose • realNatAt Y N R' X E hK hO mu (CellWordCode.hmu K)
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U)

/-- **The unit of the realized host**: the scale `b` times the realization of the unscaled unit. -/
def cellHostUnit : (Rn).OMap [] (cellHostWord Y N R' X E U) :=
  X.ι K.b_field.choose • realNat Y N R' X E hK hO u (CellWordCode.hu K)

/-- **The projection of the realized host is idempotent.** -/
theorem cellHostE_idem :
    RecordDatum.ocomp (RLaws) (cellHostE Y N R' X E hK hO K) (cellHostE Y N R' X E hK hO K) =
      cellHostE Y N R' X E hK hO K := by
  unfold cellHostE
  rw [realNat_eq_realNatAt, ocomp_realNatAt Y N R' X E hK hO (CellWordCode.he K) (CellWordCode.he K)]
  exact realNatAt_congr Y N R' X E hK hO (CellWordCode.e_idem K) _ (CellWordCode.he K) _ _

/-- **The projection of the realized host is self-adjoint.** -/
theorem cellHostE_adj : RecordDatum.oadj (RLaws) (cellHostE Y N R' X E hK hO K) = cellHostE Y N R' X E hK hO K :=
  have ha : ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint e).hom ∈ (EActY).actual :=
    (congrArg (fun f => f.hom ∈ (EActY).actual) (CellWordCode.e_adj K)).mpr (CellWordCode.he K)
  (oadj_realNat Y N R' X E hK hO (CellWordCode.he K) ha).trans
    (realNatAt_congr Y N R' X E hK hO (CellWordCode.e_adj K) ha (CellWordCode.he K)
      (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U))

/-- **The product of the realized host lands in the range of its projection.** -/
theorem cellHostE_mul :
    RecordDatum.ocomp (RLaws) (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K) =
      cellHostMul Y N R' X E hK hO K :=
  (ocomp_smul_right (laws := RLaws) _ _ _).trans (congrArg (X.ι K.a_field.choose • ·)
    ((ocomp_realNatAt Y N R' X E hK hO (CellWordCode.hmu K) (CellWordCode.he K) _
        (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      (realNatAt_congr Y N R' X E hK hO (CellWordCode.mul_proj K) _ (CellWordCode.hmu K) _ _)))

/-- **The product of the realized host is supported on the range of its projection.** -/
theorem cellHostMul_tensorE :
    RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO K)
        (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (cellHostE Y N R' X E hK hO K)) =
      cellHostMul Y N R' X E hK hO K :=
  (ocomp_smul_left (laws := RLaws) _ _ _).trans (congrArg (X.ι K.a_field.choose • ·)
    ((congrArg (RecordDatum.ocomp (RLaws) (realNatAt Y N R' X E hK hO mu (CellWordCode.hmu K)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U)))
      (otensor_realNat_eq_realNatAt Y N R' X E hK hO (CellWordCode.he K) (CellWordCode.he K))).trans
    ((ocomp_realNatAt Y N R' X E hK hO (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K))
        (CellWordCode.hmu K) _ _ (cellWordEquiv Y N R' X E U)).trans
      (realNatAt_congr Y N R' X E hK hO (CellWordCode.tensor_mul K) _ (CellWordCode.hmu K) _ _))))

/-- **The unit of the realized host lies in the range of its projection.** -/
theorem cellHostE_unit :
    RecordDatum.ocomp (RLaws) (cellHostE Y N R' X E hK hO K) (cellHostUnit Y N R' X E hK hO K) =
      cellHostUnit Y N R' X E hK hO K :=
  (ocomp_smul_right (laws := RLaws) _ _ _).trans (congrArg (X.ι K.b_field.choose • ·)
    ((ocomp_realNatAt Y N R' X E hK hO (CellWordCode.hu K) (CellWordCode.he K) _
        (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
      (realNatAt_congr Y N R' X E hK hO (CellWordCode.unit_proj K) _ (CellWordCode.hu K) _ _)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
