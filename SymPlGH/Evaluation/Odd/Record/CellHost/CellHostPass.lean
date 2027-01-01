module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostOpenedLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetters
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The realized passages of the host of the cell through the wire (Section 15)

See Section 15.

For passages of a code on a word through the letters `W` and `Wᵛ` (`LetterPasses`), the passage cut by the projection,
`(e ▷ W) p`, is a map of words over the alphabet of the cell between `U W` and `W U` (`cellPassMap`); its
realization in the coordinates of the juxtaposed record words is the passage of the realized host through the record
letter of the wire (`cellHostWirePass`). It is supported on the realized projection (`cellHostWirePass_supp`),
unitary on its range on both sides (`cellHostWirePass_unitary`, `cellHostWirePass_unitary'`) and passes the realized
unit as the unit flip (`cellHostWirePass_unit`). It is a cast of the realization of the cut passage
(`cellHostWirePass_eq_ocast`), hence an
opened bimodule map when that realization is natural for the passages through the words of the wire
(`obimod_cellHostWirePass`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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

/-! ### A passage cut by a projection -/

section CutPassage

without_info_trees
variable {Cc : Type*} [Category Cc] [MonoidalCategory Cc] [Preadditive Cc] [Linear ℂ Cc] {d : MonoidalDagger Cc}
  {A Lt : Cc} {e : A ⟶ A} (p : Structure.Passage d A Lt) (hi : e ≫ e = e) (ha : d.adjoint e = e)
  (hn : (e ▷ Lt) ≫ p.map = p.map ≫ (Lt ◁ e))

include hi ha in
/-- A passage cut by a projection, followed by its adjoint, is the projection beside the letter. -/
theorem cutLetterPass_comp_adjoint :
    ((e ▷ Lt) ≫ p.map) ≫ d.adjoint ((e ▷ Lt) ≫ p.map) = e ⊗ₘ 𝟙 Lt := by
  rw [d.adjoint_comp, d.adjoint_whiskerRight, ha, Category.assoc, ← Category.assoc p.map, p.unitary_left,
    Category.id_comp, ← comp_whiskerRight, hi, tensorHom_id]

include hi ha hn in
/-- The adjoint of a passage cut by a projection, followed by the cut passage, is the projection on the right. -/
theorem cutLetterPass_adjoint_comp :
    d.adjoint ((e ▷ Lt) ≫ p.map) ≫ ((e ▷ Lt) ≫ p.map) = 𝟙 Lt ⊗ₘ e := by
  rw [d.adjoint_comp, d.adjoint_whiskerRight, ha, Category.assoc, ← Category.assoc (e ▷ Lt), ← comp_whiskerRight,
    hi, hn, ← Category.assoc, p.unitary_right, Category.id_comp, id_tensorHom]

include hi hn in
/-- A passage cut by a projection is supported on the projection on both sides. -/
theorem cutLetterPass_supp : (e ⊗ₘ 𝟙 Lt) ≫ ((e ▷ Lt) ≫ p.map) ≫ (𝟙 Lt ⊗ₘ e) = (e ▷ Lt) ≫ p.map := by
  rw [tensorHom_id, id_tensorHom, Category.assoc, ← hn, ← Category.assoc (e ▷ Lt) (e ▷ Lt), ← comp_whiskerRight, hi,
    ← Category.assoc, ← comp_whiskerRight, hi]

/-- A passage cut by a projection, after a unit in the range of the projection, is the unit flip. -/
theorem cutLetterPass_unit {U₀ : 𝟙_ Cc ⟶ A} (hu : U₀ ≫ e = U₀)
    (hU : (U₀ ▷ Lt) ≫ p.map = (λ_ Lt).hom ≫ (ρ_ Lt).inv ≫ (Lt ◁ U₀)) :
    (λ_ Lt).inv ≫ (U₀ ⊗ₘ 𝟙 Lt) ≫ ((e ▷ Lt) ≫ p.map) = (ρ_ Lt).inv ≫ (𝟙 Lt ⊗ₘ U₀) := by
  rw [tensorHom_id, ← Category.assoc (U₀ ▷ Lt), ← comp_whiskerRight, hu, hU, Iso.inv_hom_id_assoc, id_tensorHom]

omit p hi ha hn in
/-- The adjoint of the inverse right unitor followed by the inverse right unitor is the identity. -/
theorem adjoint_rightUnitor_inv_comp_inv (Z : Cc) : d.adjoint (ρ_ Z).inv ≫ (ρ_ Z).inv = 𝟙 _ := by
  rw [← d.adjoint_rightUnitor, d.adjoint_adjoint, d.adjoint_rightUnitor, Iso.hom_inv_id]

end CutPassage

namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.cwW

without_info_trees
open scoped Notation.srcI

without_info_trees
open scoped Notation.tgtI

without_info_trees
open scoped Notation.crWord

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
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

/-- **The wire letter `W` (`false`) or `Wᵛ` (`true`)** as a word over the alphabet of the cell. -/
def wireLetterWord (b : Bool) : Detectors.Alpha.AWords (LObjY) := FreeMonoidalCategory.of (Sum.inl b)

/-- The coordinates of the record word of a word followed by a letter of the wire, on the base word of the
juxtaposition. -/
abbrev passSrcIdx (U : Detectors.Alpha.AWords (LObjY)) (b : Bool) :
    WordIdx (Rn).letterDim (cellWord Y N R' X E U ++ cellWord Y N R' X E (wireLetterWord Y b)) ≃
      Fine.wordTy (YB) ((CBaseY) (U ⊗ wireLetterWord Y b)) :=
  (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E (wireLetterWord Y b))).trans
    ((WAY) ((AlphY).rword U) ((AlphY).rword (wireLetterWord Y b))).symm

/-- The coordinates of the record word of a letter of the wire followed by a word, on the base word of the
juxtaposition. -/
abbrev passTgtIdx (U : Detectors.Alpha.AWords (LObjY)) (b : Bool) :
    WordIdx (Rn).letterDim (cellWord Y N R' X E (wireLetterWord Y b) ++ cellWord Y N R' X E U) ≃
      Fine.wordTy (YB) ((CBaseY) (wireLetterWord Y b ⊗ U)) :=
  (RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b)) (cellWordEquiv Y N R' X E U)).trans
    ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword U)).symm

/-- **The passage of a code on a word through a letter of the wire, cut by the projection**, as a map of words over
the alphabet of the cell. -/
def cellPassMap (b : Bool) : U ⊗ wireLetterWord Y b ⟶ wireLetterWord Y b ⊗ U :=
  InducedCategory.homMk ((e.hom ▷ _) ≫ (Pp.pass b).map)

include K in
/-- The realized passages of the host through the wire are actual. -/
theorem cellPassMap_actual (b : Bool) : (cellPassMap Y Pp b).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerRight_mem _ (CellWordCode.he K)) (Pp.pass_actual b)

/-- **The passage of the realized host through the record letter of the wire**: the realization of the cut passage
in the coordinates of the juxtaposed record words. -/
def cellHostWirePass (b : Bool) : (Rn).OMap (cellHostWord Y N R' X E U ++ (cwW)) ((cwW) ++ cellHostWord Y N R' X E U) :=
  realNatAt Y N R' X E hK hO (cellPassMap Y Pp b) (cellPassMap_actual Y K Pp b)
    (srcI)
    (tgtI)

/-- The realization of the identity of a letter of the wire is the opened identity. -/
theorem realNat_id_wireLetter (b : Bool) (h1 : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y b)) ∈ (EActY).actual) :
    realNat Y N R' X E hK hO (𝟙 (wireLetterWord Y b)) h1 = RecordDatum.oid (RLaws) (cwW) := by
  have hr : (AlphY).rproj (wireLetterWord Y b) = 𝟙 _ :=
    adjoint_rightUnitor_inv_comp_inv (d := EDagY) ((ExtCY).letter b)
  have hT : (CTY) (𝟙 (wireLetterWord Y b)) = 1 :=
    (congrArg (cellTransportE Y) ((Detectors.Alpha.Realized.realize_id (AlphY) _).trans hr)).trans
      (cellTransportE_id_of_coiso Y (crWord ((AlphY).rword (wireLetterWord Y b))))
  exact (realMat_congr Y N R' X E hK hO hT _ MatOverL.one).trans
    (realMat_one Y N R' X E hK hO ((AlphY).rword (wireLetterWord Y b)))

include K in
/-- The cut passage followed by its adjoint is the projection beside the letter. -/
theorem cellPassMap_comp_adjoint (b : Bool) :
    cellPassMap Y Pp b ≫ (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellPassMap Y Pp b) =
      e ⊗ₘ 𝟙 (wireLetterWord Y b) :=
  InducedCategory.hom_ext (cutLetterPass_comp_adjoint (Pp.pass b)
    (congrArg InducedCategory.Hom.hom (CellWordCode.e_idem K))
    (congrArg InducedCategory.Hom.hom (CellWordCode.e_adj K)))

include K in
/-- The adjoint of the cut passage followed by the cut passage is the projection beside the letter on the right. -/
theorem cellPassMap_adjoint_comp (b : Bool) :
    (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellPassMap Y Pp b) ≫ cellPassMap Y Pp b =
      𝟙 (wireLetterWord Y b) ⊗ₘ e :=
  InducedCategory.hom_ext (cutLetterPass_adjoint_comp (Pp.pass b)
    (congrArg InducedCategory.Hom.hom (CellWordCode.e_idem K))
    (congrArg InducedCategory.Hom.hom (CellWordCode.e_adj K)) (Pp.natE b))

include K in
/-- The cut passage is supported on the projection on both sides. -/
theorem cellPassMap_supp (b : Bool) :
    (e ⊗ₘ 𝟙 (wireLetterWord Y b)) ≫ cellPassMap Y Pp b ≫ (𝟙 (wireLetterWord Y b) ⊗ₘ e) = cellPassMap Y Pp b :=
  InducedCategory.hom_ext (cutLetterPass_supp (Pp.pass b) (congrArg InducedCategory.Hom.hom (CellWordCode.e_idem K))
    (Pp.natE b))

include K in
/-- The adjoints of the realized passages of the host through the wire are actual. -/
theorem cellPassMap_adjoint_actual (b : Bool) :
    ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellPassMap Y Pp b)).hom ∈ (EActY).actual :=
  (EActY).adjoint_mem (cellPassMap_actual Y K Pp b)

/-- **The passage of the realized host is unitary on the range of the projection beside the letter**:
`p† p = e ⊗ 1`. -/
theorem cellHostWirePass_unitary (b : Bool) :
    RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (cellHostWirePass Y N R' X E hK hO K Pp b))
        (cellHostWirePass Y N R' X E hK hO K Pp b) =
      RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (RecordDatum.oid (RLaws) (cwW)) := by
  have h1 : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have hT := actual_tensorHom_cell Y (CellWordCode.he K) h1
  exact (congrArg (fun A => RecordDatum.ocomp (RLaws) A (cellHostWirePass Y N R' X E hK hO K Pp b))
    (oadj_realNatAt Y N R' X E hK hO (cellPassMap_actual Y K Pp b) (cellPassMap_adjoint_actual Y K Pp b) _ _)).trans
    ((ocomp_realNatAt Y N R' X E hK hO (cellPassMap_actual Y K Pp b) (cellPassMap_adjoint_actual Y K Pp b)
      (srcI) (tgtI) (srcI)).trans
    ((realNatAt_congr Y N R' X E hK hO (cellPassMap_comp_adjoint Y K Pp b) _ hT _ _).trans
    ((otensor_realNat_eq_realNatAt Y N R' X E hK hO (CellWordCode.he K) h1).symm.trans
      (congrArg (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K))
        (realNat_id_wireLetter Y N R' X E hK hO b h1)))))

/-- **The passage of the realized host is unitary on the range of the projection on the other side**:
`p p† = 1 ⊗ e`. -/
theorem cellHostWirePass_unitary' (b : Bool) :
    RecordDatum.ocomp (RLaws) (cellHostWirePass Y N R' X E hK hO K Pp b)
        (RecordDatum.oadj (RLaws) (cellHostWirePass Y N R' X E hK hO K Pp b)) =
      RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cwW)) (cellHostE Y N R' X E hK hO K) := by
  have h1 : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have hT := actual_tensorHom_cell Y h1 (CellWordCode.he K)
  exact (congrArg (RecordDatum.ocomp (RLaws) (cellHostWirePass Y N R' X E hK hO K Pp b))
    (oadj_realNatAt Y N R' X E hK hO (cellPassMap_actual Y K Pp b) (cellPassMap_adjoint_actual Y K Pp b) _ _)).trans
    ((ocomp_realNatAt Y N R' X E hK hO (cellPassMap_adjoint_actual Y K Pp b) (cellPassMap_actual Y K Pp b)
      (tgtI) (srcI) (tgtI)).trans
    ((realNatAt_congr Y N R' X E hK hO (cellPassMap_adjoint_comp Y K Pp b) _ hT _ _).trans
    ((otensor_realNat_eq_realNatAt Y N R' X E hK hO h1 (CellWordCode.he K)).symm.trans
      (congrArg (fun A => RecordDatum.otensor (RLaws) A (cellHostE Y N R' X E hK hO K))
        (realNat_id_wireLetter Y N R' X E hK hO b h1)))))

/-- **The passage of the realized host is supported on the realized projection on both sides.** -/
theorem cellHostWirePass_supp (b : Bool) :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cwW))
        (cellHostE Y N R' X E hK hO K))
      (RecordDatum.ocomp (RLaws) (cellHostWirePass Y N R' X E hK hO K Pp b)
        (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (RecordDatum.oid (RLaws) (cwW)))) =
      cellHostWirePass Y N R' X E hK hO K Pp b := by
  have h1 : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have hL := actual_tensorHom_cell Y (CellWordCode.he K) h1
  have hR := actual_tensorHom_cell Y h1 (CellWordCode.he K)
  have eL : RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (RecordDatum.oid (RLaws) (cwW)) =
      realNatAt Y N R' X E hK hO (e ⊗ₘ 𝟙 (wireLetterWord Y b)) hL (srcI) (srcI) :=
    (congrArg (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K))
      (realNat_id_wireLetter Y N R' X E hK hO b h1).symm).trans
      (otensor_realNat_eq_realNatAt Y N R' X E hK hO (CellWordCode.he K) h1)
  have eR : RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cwW)) (cellHostE Y N R' X E hK hO K) =
      realNatAt Y N R' X E hK hO (𝟙 (wireLetterWord Y b) ⊗ₘ e) hR (tgtI) (tgtI) :=
    (congrArg (fun A => RecordDatum.otensor (RLaws) A (cellHostE Y N R' X E hK hO K))
      (realNat_id_wireLetter Y N R' X E hK hO b h1).symm).trans
      (otensor_realNat_eq_realNatAt Y N R' X E hK hO h1 (CellWordCode.he K))
  have hgL := (EActY).comp_mem hL (cellPassMap_actual Y K Pp b)
  refine (congrArg₂ (RecordDatum.ocomp (RLaws)) eR (congrArg (RecordDatum.ocomp (RLaws)
    (cellHostWirePass Y N R' X E hK hO K Pp b)) eL)).trans ?_
  refine (congrArg (RecordDatum.ocomp (RLaws) _) (ocomp_realNatAt Y N R' X E hK hO hL
    (cellPassMap_actual Y K Pp b) (srcI) (srcI) (tgtI))).trans ?_
  refine (ocomp_realNatAt Y N R' X E hK hO hgL hR (srcI) (tgtI) (tgtI)).trans ?_
  exact realNatAt_congr Y N R' X E hK hO ((Category.assoc _ _ _).trans (cellPassMap_supp Y K Pp b)) _
    (cellPassMap_actual Y K Pp b) _ _

/-- **The passage of the realized host is the realization of the cut passage along the identifications of the
juxtaposed record words.** -/
theorem cellHostWirePass_eq_ocast (b : Bool) :
    cellHostWirePass Y N R' X E hK hO K Pp b =
      RecordDatum.ocast (Rn)
        (List.map_append (f := cw) (l₁ := (AlphY).rword U) (l₂ := (AlphY).rword (wireLetterWord Y b)))
        (List.map_append (f := cw) (l₁ := (AlphY).rword (wireLetterWord Y b)) (l₂ := (AlphY).rword U))
        (realNat Y N R' X E hK hO (cellPassMap Y Pp b) (cellPassMap_actual Y K Pp b)) := by
  have h1 := ocast_realNatAt Y N R' X E hK hO (cellPassMap Y Pp b) (cellPassMap_actual Y K Pp b)
    (List.map_append (f := cw) (l₁ := (AlphY).rword U) (l₂ := (AlphY).rword (wireLetterWord Y b)))
    (List.map_append (f := cw) (l₁ := (AlphY).rword (wireLetterWord Y b)) (l₂ := (AlphY).rword U))
    (cellWordEquiv Y N R' X E (U ⊗ wireLetterWord Y b)) (cellWordEquiv Y N R' X E (wireLetterWord Y b ⊗ U))
  unfold cellHostWirePass realNatAt at *
  unfold realNat realMat
  exact (RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (appendIdx_cellWordEquiv Y N R' X E U (wireLetterWord Y b))
    (appendIdx_cellWordEquiv Y N R' X E (wireLetterWord Y b) U) rfl _ _).trans h1.symm

/-- **The passage of the realized host is an opened bimodule map** when the realized transport of the cut passage is
natural for the passages through the words of the wire. -/
theorem obimod_cellHostWirePass (b : Bool) (hN : CellNatural Y N R' X E (cellPassMap Y Pp b)) :
    (Rn).OBimod (RLaws) (cellHostWirePass Y N R' X E hK hO K Pp b) :=
  (congrArg (fun f => (Rn).OBimod (RLaws) f) (cellHostWirePass_eq_ocast Y N R' X E hK hO K Pp b)).mpr
    (RecordDatum.obimod_ocast _ _ (obimod_realNat Y N R' X E hK hO (cellPassMap_actual Y K Pp b) hN))

include K in
/-- **The cut passage after the unit is the unit flip** (Lemma 15.17). -/
theorem cellPassMap_unit (b : Bool) :
    (λ_ (wireLetterWord Y b)).inv ≫ (u ⊗ₘ 𝟙 (wireLetterWord Y b)) ≫ cellPassMap Y Pp b =
      (ρ_ (wireLetterWord Y b)).inv ≫ (𝟙 (wireLetterWord Y b) ⊗ₘ u) :=
  InducedCategory.hom_ext (cutLetterPass_unit (Pp.pass b) (congrArg InducedCategory.Hom.hom (CellWordCode.unit_proj K))
    (Pp.natUnit b))

set_option maxHeartbeats 230000 in
/-- **The passage of the realized host after the realized unit is the realized unit beside the letter.** -/
theorem cellHostWirePass_unit (b : Bool) :
    RecordDatum.ocomp (RLaws) (cellHostWirePass Y N R' X E hK hO K Pp b)
        (RecordDatum.otensor (RLaws) (cellHostUnit Y N R' X E hK hO K) (RecordDatum.oid (RLaws) (cwW))) =
      RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cwW)) (cellHostUnit Y N R' X E hK hO K) := by
  have h1 : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have hL := actual_tensorHom_cell Y (CellWordCode.hu K) h1
  have hR := actual_tensorHom_cell Y h1 (CellWordCode.hu K)
  have hG := (EActY).comp_mem hL (cellPassMap_actual Y K Pp b)
  have hρ : InducedCategory.Hom.hom ((ρ_ (wireLetterWord Y b)).inv ≫ (𝟙 (wireLetterWord Y b) ⊗ₘ u)) ∈
      (EActY).actual := by
    have h0 : (ρ_ (Detectors.Alpha.aread (AlphY).obj (wireLetterWord Y b))).inv ∈ (EActY).actual := by
      rw [← (EDagY).adjoint_rightUnitor]
      exact (EActY).adjoint_mem ((EActY).rightUnitor_mem _)
    exact (EActY).comp_mem h0 hR
  have hlu : InducedCategory.Hom.hom ((λ_ (wireLetterWord Y b)).inv ≫ (u ⊗ₘ 𝟙 (wireLetterWord Y b)) ≫
      cellPassMap Y Pp b) ∈ (EActY).actual :=
    (congrArg (fun f => InducedCategory.Hom.hom f ∈ (EActY).actual) (cellPassMap_unit Y K Pp b)).mpr hρ
  have eL : RecordDatum.otensor (RLaws) (cellHostUnit Y N R' X E hK hO K) (RecordDatum.oid (RLaws) (cwW)) =
      X.ι K.b_field.choose • realNatAt Y N R' X E hK hO (u ⊗ₘ 𝟙 (wireLetterWord Y b)) hL
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (𝟙_ _)) (cellWordEquiv Y N R' X E (wireLetterWord Y b))).trans
          ((WAY) ((AlphY).rword (𝟙_ _)) ((AlphY).rword (wireLetterWord Y b))).symm) (srcI) :=
    (otensor_smul_left (laws := RLaws) _ _ _).trans (congrArg (X.ι K.b_field.choose • ·)
      ((congrArg (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO u (CellWordCode.hu K)))
        (realNat_id_wireLetter Y N R' X E hK hO b h1).symm).trans
        (otensor_realNat_eq_realNatAt Y N R' X E hK hO (CellWordCode.hu K) h1)))
  have eR : RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cwW)) (cellHostUnit Y N R' X E hK hO K) =
      X.ι K.b_field.choose • realNatAt Y N R' X E hK hO (𝟙 (wireLetterWord Y b) ⊗ₘ u) hR
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b)) (cellWordEquiv Y N R' X E (𝟙_ _))).trans
          ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (𝟙_ _))).symm) (tgtI) :=
    (otensor_smul_right (laws := RLaws) _ _ _).trans (congrArg (X.ι K.b_field.choose • ·)
      ((congrArg (fun A => RecordDatum.otensor (RLaws) A (realNat Y N R' X E hK hO u (CellWordCode.hu K)))
        (realNat_id_wireLetter Y N R' X E hK hO b h1).symm).trans
        (otensor_realNat_eq_realNatAt Y N R' X E hK hO h1 (CellWordCode.hu K))))
  have h2 := ocomp_realNatAt Y N R' X E hK hO hL (cellPassMap_actual Y K Pp b)
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (𝟙_ _)) (cellWordEquiv Y N R' X E (wireLetterWord Y b))).trans
      ((WAY) ((AlphY).rword (𝟙_ _)) ((AlphY).rword (wireLetterWord Y b))).symm) (srcI) (tgtI)
  have h3 := realNatAt_leftUnitor Y N R' X E hK hO hG hlu (tgtI)
  have h4 := realNatAt_congr Y N R' X E hK hO (cellPassMap_unit Y K Pp b) hlu hρ (cellWordEquiv Y N R' X E _) (tgtI)
  have h5 := realNatAt_rightUnitor_inv Y N R' X E hK hO hR hρ (tgtI)
  refine (congrArg (RecordDatum.ocomp (RLaws) (cellHostWirePass Y N R' X E hK hO K Pp b)) eL).trans ?_
  refine ((ocomp_smul_right (laws := RLaws) _ _ _).trans (congrArg (X.ι K.b_field.choose • ·)
    (h2.trans (h3.trans (h4.trans h5.symm))))).trans ?_
  exact eR.symm

end RNatCell


end SymPlGH.Evaluation.Odd.Record
