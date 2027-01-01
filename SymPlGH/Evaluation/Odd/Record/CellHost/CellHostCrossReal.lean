module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireSepReal
public import SymPlGH.Evaluation.Odd.Structure.RangePassageCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The crossing laws of a realized self-crossing of a host (Lemmas 15.16 and 15.17)

Lemmas 15.17 and 15.16.

For a code on a word over the alphabet of the cell, a self-crossing of the realized host that is the realization of
an actual self-map `T` of the tensor square of the word satisfies, as opened maps, the crossing laws of a vacuum cut
by the realized projection (supported, unitary, an involution, natural for the product and the unit, braided) when
`T` satisfies them over the alphabet (`cellHostCross_supp`, …, `cellHostCross_braid`); the associators are realized
as the identifications of the juxtaposed record words followed by the realized projections. Read in the category of
opened words they are the crossing laws written with whiskers (`cellHostCross_wordRd_*`).
-/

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
open SymPlGH.Evaluation.Symmetric (sepMorW)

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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.Rb_3
  Notation.lawsb_3

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

open scoped Notation.hW_2 Notation.Aq Notation.AA Notation.AWd Notation.Z1


set_option hygiene false in
local notation "AAl" => (RecordDatum.appendIdx ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
    (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm)
  (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U ++ (AlphY).rword U) ((AlphY).rword U)).symm

set_option hygiene false in
local notation "AAr" => (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) ((RecordDatum.appendIdx
    (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword U)
    ((AlphY).rword U)).symm)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword U ++ (AlphY).rword U)).symm

set_option hygiene false in
local notation "eR" => cellHostE Y N R' X E hK hO K

set_option hygiene false in
local notation "mR" => realNatAt Y N R' X E hK hO mu (CellWordCode.hmu K) (AA) (Aq)

set_option hygiene false in
local notation "uR" => realNat Y N R' X E hK hO u (CellWordCode.hu K)

set_option hygiene false in
local notation "AH" => RecordDatum.ocast (Rn) (List.append_assoc (hW) (hW) (hW)).symm rfl
  (RecordDatum.otensor (RLaws) (eR) (RecordDatum.otensor (RLaws) (eR) (eR)))

set_option hygiene false in
local notation "AI" => RecordDatum.ocast (Rn) (List.append_assoc (hW) (hW) (hW)) rfl
  (RecordDatum.otensor (RLaws) (RecordDatum.otensor (RLaws) (eR) (eR)) (eR))

/-! ### The realized blocks -/

/-- The realized projection beside itself. -/
theorem cellHostE_otensor_self :
    RecordDatum.otensor (RLaws) (eR) (eR) =
      realNatAt Y N R' X E hK hO (e ⊗ₘ e) (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K))
        (AA) (AA) :=
  otensor_realNat_eq_realNatAt Y N R' X E hK hO (CellWordCode.he K) (CellWordCode.he K)

/-- A realized self-map of the tensor square beside the realized projection. -/
theorem otensor_selfMap_cellHostE {T : U ⊗ U ⟶ U ⊗ U} (hTa : T.hom ∈ (EActY).actual) :
    RecordDatum.otensor (RLaws) (realNatAt Y N R' X E hK hO T hTa (AA) (AA)) (eR) =
      realNatAt Y N R' X E hK hO (T ⊗ₘ e) (actual_tensorHom_cell Y hTa (CellWordCode.he K)) (AAl) (AAl) :=
  otensor_realNatAt_cast Y N R' X E hK hO hTa (CellWordCode.he K) List.map_append.symm List.map_append.symm rfl rfl
    (appendIdx_cellWordEquiv Y N R' X E U U) (appendIdx_cellWordEquiv Y N R' X E U U) (Equiv.ext fun _ => rfl)
    (Equiv.ext fun _ => rfl)

/-- The realized projection beside a realized self-map of the tensor square. -/
theorem cellHostE_otensor_selfMap {T : U ⊗ U ⟶ U ⊗ U} (hTa : T.hom ∈ (EActY).actual) :
    RecordDatum.otensor (RLaws) (eR) (realNatAt Y N R' X E hK hO T hTa (AA) (AA)) =
      realNatAt Y N R' X E hK hO (e ⊗ₘ T) (actual_tensorHom_cell Y (CellWordCode.he K) hTa) (AAr) (AAr) :=
  otensor_cellHostE_realNatAt Y N R' X E hK hO K hTa List.map_append.symm List.map_append.symm
    (appendIdx_cellWordEquiv Y N R' X E U U) (appendIdx_cellWordEquiv Y N R' X E U U)

/-- The unscaled realized product beside the realized projection. -/
theorem cellHostMul₀_otensor_E :
    RecordDatum.otensor (RLaws) (mR) (eR) =
      realNatAt Y N R' X E hK hO (mu ⊗ₘ e) (actual_tensorHom_cell Y (CellWordCode.hmu K) (CellWordCode.he K))
        (AAl) (AA) :=
  otensor_realNatAt_cast Y N R' X E hK hO (CellWordCode.hmu K) (CellWordCode.he K) List.map_append.symm rfl rfl rfl
    (appendIdx_cellWordEquiv Y N R' X E U U) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
    (Equiv.ext fun _ => rfl)

/-- The realized projection beside the unscaled realized product. -/
theorem cellHostE_otensor_mul₀ :
    RecordDatum.otensor (RLaws) (eR) (mR) =
      realNatAt Y N R' X E hK hO (e ⊗ₘ mu) (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.hmu K))
        (AAr) (AA) :=
  otensor_cellHostE_realNatAt Y N R' X E hK hO K (CellWordCode.hmu K) List.map_append.symm rfl
    (appendIdx_cellWordEquiv Y N R' X E U U) (Equiv.ext fun _ => rfl)

set_option hygiene false in
local notation "hαe" => (EActY).comp_mem ((EActY).associator_mem _ _ _) (actual_tensorHom_cell Y
  (CellWordCode.he K) (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K)))

set_option hygiene false in
local notation "hαie" => (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _)
  (actual_tensorHom_cell Y (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K)) (CellWordCode.he K))

/-- **The realized associator**: the identification of the juxtaposed words followed by the realized projections is
the realization of the associator followed by the projections. -/
theorem cellHost_assocHom_eq :
    AH = realNatAt Y N R' X E hK hO ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) hαe (AAl) (AAr) := by
  have h1 := congrArg (RecordDatum.otensor (RLaws) (eR)) (cellHostE_otensor_self Y N R' X E hK hO K)
  have h2 := otensor_cellHostE_realNatAt Y N R' X E hK hO K
    (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K)) List.map_append.symm List.map_append.symm
    (appendIdx_cellWordEquiv Y N R' X E U U) (appendIdx_cellWordEquiv Y N R' X E U U)
  have h3 := realNatAt_associator_hom Y N R' X E hK hO
    (actual_tensorHom_cell Y (CellWordCode.he K) (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K)))
    hαe (AAr)
  exact (congrArg (RecordDatum.ocast (Rn) (List.append_assoc _ _ _).symm rfl) (h1.trans h2)).trans h3.symm

/-- **The realized inverse associator**: the identification of the juxtaposed words followed by the realized
projections is the realization of the inverse associator followed by the projections. -/
theorem cellHost_assocInv_eq :
    AI = realNatAt Y N R' X E hK hO ((α_ U U U).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)) hαie (AAr) (AAl) := by
  have h1 := congrArg (fun t => RecordDatum.otensor (RLaws) t (eR)) (cellHostE_otensor_self Y N R' X E hK hO K)
  have h2 := otensor_realNatAt_cast Y N R' X E hK hO
    (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K)) (CellWordCode.he K) List.map_append.symm
    List.map_append.symm rfl rfl (appendIdx_cellWordEquiv Y N R' X E U U) (appendIdx_cellWordEquiv Y N R' X E U U)
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  have h3 := realNatAt_associator_inv Y N R' X E hK hO
    (actual_tensorHom_cell Y (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K)) (CellWordCode.he K))
    hαie (AAl)
  exact (congrArg (RecordDatum.ocast (Rn) (List.append_assoc _ _ _) rfl) (h1.trans h2)).trans h3.symm

set_option hygiene false in
local notation "αP" => (α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))

set_option hygiene false in
local notation "αQ" => (α_ U U U).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)

set_option maxHeartbeats 1520000 in
/-- **The composite of six realizations in matching coordinates is the realization of the composite.** -/
theorem ocomp_realNatAt_six {U₁ U₂ U₃ U₄ U₅ U₆ U₇ : Detectors.Alpha.AWords (LObjY)} {g₁ : U₁ ⟶ U₂} {g₂ : U₂ ⟶ U₃}
    {g₃ : U₃ ⟶ U₄} {g₄ : U₄ ⟶ U₅} {g₅ : U₅ ⟶ U₆} {g₆ : U₆ ⟶ U₇} (h₁ : g₁.hom ∈ (EActY).actual)
    (h₂ : g₂.hom ∈ (EActY).actual) (h₃ : g₃.hom ∈ (EActY).actual) (h₄ : g₄.hom ∈ (EActY).actual)
    (h₅ : g₅.hom ∈ (EActY).actual) (h₆ : g₆.hom ∈ (EActY).actual)
    {x₁ x₂ x₃ x₄ x₅ x₆ x₇ : List (Fin (Rn).letters)}
    (e₁ : WordIdx (Rn).letterDim x₁ ≃ Fine.wordTy (YB) ((CBaseY) U₁))
    (e₂ : WordIdx (Rn).letterDim x₂ ≃ Fine.wordTy (YB) ((CBaseY) U₂))
    (e₃ : WordIdx (Rn).letterDim x₃ ≃ Fine.wordTy (YB) ((CBaseY) U₃))
    (e₄ : WordIdx (Rn).letterDim x₄ ≃ Fine.wordTy (YB) ((CBaseY) U₄))
    (e₅ : WordIdx (Rn).letterDim x₅ ≃ Fine.wordTy (YB) ((CBaseY) U₅))
    (e₆ : WordIdx (Rn).letterDim x₆ ≃ Fine.wordTy (YB) ((CBaseY) U₆))
    (e₇ : WordIdx (Rn).letterDim x₇ ≃ Fine.wordTy (YB) ((CBaseY) U₇)) :
    RecordDatum.ocomp (RLaws) (realNatAt Y N R' X E hK hO g₆ h₆ e₆ e₇)
      (RecordDatum.ocomp (RLaws) (realNatAt Y N R' X E hK hO g₅ h₅ e₅ e₆)
        (RecordDatum.ocomp (RLaws) (realNatAt Y N R' X E hK hO g₄ h₄ e₄ e₅)
          (RecordDatum.ocomp (RLaws) (realNatAt Y N R' X E hK hO g₃ h₃ e₃ e₄)
            (RecordDatum.ocomp (RLaws) (realNatAt Y N R' X E hK hO g₂ h₂ e₂ e₃)
              (realNatAt Y N R' X E hK hO g₁ h₁ e₁ e₂))))) =
      realNatAt Y N R' X E hK hO (g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ g₅ ≫ g₆)
        ((EActY).comp_mem h₁ ((EActY).comp_mem h₂ ((EActY).comp_mem h₃ ((EActY).comp_mem h₄
          ((EActY).comp_mem h₅ h₆))))) e₁ e₇ := by
  rw [ocomp_realNatAt Y N R' X E hK hO h₁ h₂,
    ocomp_realNatAt Y N R' X E hK hO (g := g₁ ≫ g₂) ((EActY).comp_mem h₁ h₂) h₃,
    ocomp_realNatAt Y N R' X E hK hO (g := (g₁ ≫ g₂) ≫ g₃) ((EActY).comp_mem ((EActY).comp_mem h₁ h₂) h₃) h₄,
    ocomp_realNatAt Y N R' X E hK hO (g := ((g₁ ≫ g₂) ≫ g₃) ≫ g₄)
      ((EActY).comp_mem ((EActY).comp_mem ((EActY).comp_mem h₁ h₂) h₃) h₄) h₅,
    ocomp_realNatAt Y N R' X E hK hO (g := (((g₁ ≫ g₂) ≫ g₃) ≫ g₄) ≫ g₅)
      ((EActY).comp_mem ((EActY).comp_mem ((EActY).comp_mem ((EActY).comp_mem h₁ h₂) h₃) h₄) h₅) h₆]
  exact realNatAt_congr Y N R' X E hK hO (by simp only [Category.assoc]) _ _ e₁ e₇

/-- **Six opened maps realized in matching coordinates compose to the realization of the composite.** -/
theorem ocomp_six_eq_realNatAt {U₁ U₂ U₃ U₄ U₅ U₆ U₇ : Detectors.Alpha.AWords (LObjY)} {g₁ : U₁ ⟶ U₂}
    {g₂ : U₂ ⟶ U₃} {g₃ : U₃ ⟶ U₄} {g₄ : U₄ ⟶ U₅} {g₅ : U₅ ⟶ U₆} {g₆ : U₆ ⟶ U₇} (h₁ : g₁.hom ∈ (EActY).actual)
    (h₂ : g₂.hom ∈ (EActY).actual) (h₃ : g₃.hom ∈ (EActY).actual) (h₄ : g₄.hom ∈ (EActY).actual)
    (h₅ : g₅.hom ∈ (EActY).actual) (h₆ : g₆.hom ∈ (EActY).actual)
    {x₁ x₂ x₃ x₄ x₅ x₆ x₇ : List (Fin (Rn).letters)}
    (e₁ : WordIdx (Rn).letterDim x₁ ≃ Fine.wordTy (YB) ((CBaseY) U₁))
    (e₂ : WordIdx (Rn).letterDim x₂ ≃ Fine.wordTy (YB) ((CBaseY) U₂))
    (e₃ : WordIdx (Rn).letterDim x₃ ≃ Fine.wordTy (YB) ((CBaseY) U₃))
    (e₄ : WordIdx (Rn).letterDim x₄ ≃ Fine.wordTy (YB) ((CBaseY) U₄))
    (e₅ : WordIdx (Rn).letterDim x₅ ≃ Fine.wordTy (YB) ((CBaseY) U₅))
    (e₆ : WordIdx (Rn).letterDim x₆ ≃ Fine.wordTy (YB) ((CBaseY) U₆))
    (e₇ : WordIdx (Rn).letterDim x₇ ≃ Fine.wordTy (YB) ((CBaseY) U₇))
    {A₁ : (Rn).OMap x₁ x₂} {A₂ : (Rn).OMap x₂ x₃} {A₃ : (Rn).OMap x₃ x₄} {A₄ : (Rn).OMap x₄ x₅}
    {A₅ : (Rn).OMap x₅ x₆} {A₆ : (Rn).OMap x₆ x₇}
    (k₁ : A₁ = realNatAt Y N R' X E hK hO g₁ h₁ e₁ e₂) (k₂ : A₂ = realNatAt Y N R' X E hK hO g₂ h₂ e₂ e₃)
    (k₃ : A₃ = realNatAt Y N R' X E hK hO g₃ h₃ e₃ e₄) (k₄ : A₄ = realNatAt Y N R' X E hK hO g₄ h₄ e₄ e₅)
    (k₅ : A₅ = realNatAt Y N R' X E hK hO g₅ h₅ e₅ e₆) (k₆ : A₆ = realNatAt Y N R' X E hK hO g₆ h₆ e₆ e₇) :
    RecordDatum.ocomp (RLaws) A₆ (RecordDatum.ocomp (RLaws) A₅ (RecordDatum.ocomp (RLaws) A₄
      (RecordDatum.ocomp (RLaws) A₃ (RecordDatum.ocomp (RLaws) A₂ A₁)))) =
      realNatAt Y N R' X E hK hO (g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ g₅ ≫ g₆)
        ((EActY).comp_mem h₁ ((EActY).comp_mem h₂ ((EActY).comp_mem h₃ ((EActY).comp_mem h₄
          ((EActY).comp_mem h₅ h₆))))) e₁ e₇ := by
  subst k₁ k₂ k₃ k₄ k₅ k₆
  exact ocomp_realNatAt_six Y N R' X E hK hO h₁ h₂ h₃ h₄ h₅ h₆ e₁ e₂ e₃ e₄ e₅ e₆ e₇

/-- **Two opened maps realized in matching coordinates compose to the realization of the composite.** -/
theorem ocomp_two_eq_realNatAt {U₁ U₂ U₃ : Detectors.Alpha.AWords (LObjY)} {g₁ : U₁ ⟶ U₂} {g₂ : U₂ ⟶ U₃}
    (h₁ : g₁.hom ∈ (EActY).actual) (h₂ : g₂.hom ∈ (EActY).actual) {x₁ x₂ x₃ : List (Fin (Rn).letters)}
    (e₁ : WordIdx (Rn).letterDim x₁ ≃ Fine.wordTy (YB) ((CBaseY) U₁))
    (e₂ : WordIdx (Rn).letterDim x₂ ≃ Fine.wordTy (YB) ((CBaseY) U₂))
    (e₃ : WordIdx (Rn).letterDim x₃ ≃ Fine.wordTy (YB) ((CBaseY) U₃))
    {A₁ : (Rn).OMap x₁ x₂} {A₂ : (Rn).OMap x₂ x₃}
    (k₁ : A₁ = realNatAt Y N R' X E hK hO g₁ h₁ e₁ e₂) (k₂ : A₂ = realNatAt Y N R' X E hK hO g₂ h₂ e₂ e₃) :
    RecordDatum.ocomp (RLaws) A₂ A₁ = realNatAt Y N R' X E hK hO (g₁ ≫ g₂) ((EActY).comp_mem h₁ h₂) e₁ e₃ := by
  subst k₁ k₂
  exact ocomp_realNatAt Y N R' X E hK hO h₁ h₂ e₁ e₂ e₃

/-! ### The crossing laws of a realized self-crossing, as opened maps -/

set_option maxHeartbeats 610000 in
/-- **A realized self-crossing is supported on the realized projections** when the map is supported on `e ⊗ e`. -/
theorem cellHostCross_supp {T : U ⊗ U ⟶ U ⊗ U} (hTa : T.hom ∈ (EActY).actual)
    {X₀ : (Rn).OMap (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)
      (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)}
    (hX0 : X₀ = realNatAt Y N R' X E hK hO T hTa (AA) (AA)) (hT : (e ⊗ₘ e) ≫ T ≫ (e ⊗ₘ e) = T) :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (eR) (eR))
      (RecordDatum.ocomp (RLaws) X₀ (RecordDatum.otensor (RLaws) (eR) (eR))) = X₀ := by
  subst hX0
  have hee := actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K)
  have h1 := cellHostE_otensor_self Y N R' X E hK hO K
  have h2 := ocomp_realNatAt Y N R' X E hK hO hee hTa (AA) (AA) (AA)
  have h3 := ocomp_realNatAt Y N R' X E hK hO ((EActY).comp_mem hee hTa) hee (AA) (AA) (AA)
  have h4 := realNatAt_congr Y N R' X E hK hO ((Category.assoc _ _ _).trans hT)
    ((EActY).comp_mem ((EActY).comp_mem hee hTa) hee) hTa (AA) (AA)
  have k := (congrArg (RecordDatum.ocomp (RLaws) (realNatAt Y N R' X E hK hO (e ⊗ₘ e) hee (AA) (AA))) h2).trans
    (h3.trans h4)
  rw [h1]
  exact k

set_option maxHeartbeats 1950000 in
/-- **A realized self-crossing is unitary on the realized projections** when the map is unitary on `e ⊗ e`. -/
theorem cellHostCross_unitary {T : U ⊗ U ⟶ U ⊗ U} (hTa : T.hom ∈ (EActY).actual)
    {X₀ : (Rn).OMap (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)
      (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)}
    (hX0 : X₀ = realNatAt Y N R' X E hK hO T hTa (AA) (AA)) (hT : T ≫ (AWd).adjoint T = e ⊗ₘ e) :
    RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) X₀) X₀ = RecordDatum.otensor (RLaws) (eR) (eR) := by
  subst hX0
  have hee := actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K)
  have hTa' : ((AWd).adjoint T).hom ∈ (EActY).actual := (EActY).adjoint_mem hTa
  have h1 := oadj_realNatAt Y N R' X E hK hO hTa hTa' (AA) (AA)
  have h2 := cellHostE_otensor_self Y N R' X E hK hO K
  have h3 := ocomp_realNatAt Y N R' X E hK hO hTa hTa' (AA) (AA) (AA)
  have h4 := realNatAt_congr Y N R' X E hK hO hT ((EActY).comp_mem hTa hTa') hee (AA) (AA)
  rw [h1, h2, h3]
  exact h4

set_option maxHeartbeats 860000 in
/-- **A realized self-crossing is an involution on the realized projections** when the map is one on `e ⊗ e`. -/
theorem cellHostCross_inv {T : U ⊗ U ⟶ U ⊗ U} (hTa : T.hom ∈ (EActY).actual)
    {X₀ : (Rn).OMap (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)
      (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)}
    (hX0 : X₀ = realNatAt Y N R' X E hK hO T hTa (AA) (AA)) (hT : T ≫ T = e ⊗ₘ e) :
    RecordDatum.ocomp (RLaws) X₀ X₀ = RecordDatum.otensor (RLaws) (eR) (eR) := by
  subst hX0
  have hee := actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K)
  have h2 := cellHostE_otensor_self Y N R' X E hK hO K
  have h3 := ocomp_realNatAt Y N R' X E hK hO hTa hTa (AA) (AA) (AA)
  have h4 := realNatAt_congr Y N R' X E hK hO hT ((EActY).comp_mem hTa hTa) hee (AA) (AA)
  rw [h2, h3]
  exact h4

set_option maxHeartbeats 490000 in
/-- **A realized self-crossing is natural for the unscaled realized unit**, cut by the realized projection, when the
map is: `λ⁻¹ (u ⊗ e) T = e ρ⁻¹ (e ⊗ u)`. -/
theorem cellHostCross_unit₀ {T : U ⊗ U ⟶ U ⊗ U} (hTa : T.hom ∈ (EActY).actual)
    {X₀ : (Rn).OMap (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)
      (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)}
    (hX0 : X₀ = realNatAt Y N R' X E hK hO T hTa (AA) (AA))
    (hT : (λ_ U).inv ≫ (u ⊗ₘ e) ≫ T = e ≫ (ρ_ U).inv ≫ (e ⊗ₘ u)) :
    RecordDatum.ocomp (RLaws) X₀ (RecordDatum.otensor (RLaws) (uR) (eR)) =
      RecordDatum.ocomp (RLaws) (RecordDatum.ocast (Rn) (List.append_nil _) rfl
        (RecordDatum.otensor (RLaws) (eR) (uR))) (eR) := by
  subst hX0
  have he := CellWordCode.he K
  have hu := CellWordCode.hu K
  have hue := actual_tensorHom_cell Y hu he
  have heu := actual_tensorHom_cell Y he hu
  have hgL : ((λ_ U).inv ≫ (u ⊗ₘ e) ≫ T).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _) ((EActY).comp_mem hue hTa)
  have hρ : ((ρ_ U).inv).hom ∈ (EActY).actual := by
    have h := (EActY).adjoint_mem ((EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) U))
    rw [Detectors.LiftDagger.adjoint_rightUnitor_hom] at h
    exact h
  have hgR : ((ρ_ U).inv ≫ (e ⊗ₘ u)).hom ∈ (EActY).actual := (EActY).comp_mem hρ heu
  have h1 : RecordDatum.otensor (RLaws) (uR) (eR) = realNatAt Y N R' X E hK hO (u ⊗ₘ e) hue
      ((RecordDatum.appendIdx (Z1) (Aq)).trans ((WAY) ((AlphY).rword (𝟙_ _)) ((AlphY).rword U)).symm) (AA) :=
    otensor_realNat_eq_realNatAt Y N R' X E hK hO hu he
  have h2 := ocomp_realNatAt Y N R' X E hK hO hue hTa
    ((RecordDatum.appendIdx (Z1) (Aq)).trans ((WAY) ((AlphY).rword (𝟙_ _)) ((AlphY).rword U)).symm) (AA) (AA)
  have h3 := realNatAt_leftUnitor Y N R' X E hK hO ((EActY).comp_mem hue hTa) hgL (AA)
  have h4 : RecordDatum.otensor (RLaws) (eR) (uR) = realNatAt Y N R' X E hK hO (e ⊗ₘ u) heu
      ((RecordDatum.appendIdx (Aq) (Z1)).trans ((WAY) ((AlphY).rword U) ((AlphY).rword (𝟙_ _))).symm) (AA) :=
    otensor_realNat_eq_realNatAt Y N R' X E hK hO he hu
  have h5 := realNatAt_rightUnitor_inv Y N R' X E hK hO heu hgR (AA)
  have h6 := ocomp_realNatAt Y N R' X E hK hO he hgR (Aq) (Aq) (AA)
  rw [h1]
  refine h2.trans (h3.trans ?_)
  refine Eq.trans ?_ ((congrArg (fun t => RecordDatum.ocomp (RLaws)
    (RecordDatum.ocast (Rn) (List.append_nil (cellHostWord Y N R' X E U)) rfl t) (eR)) h4).trans
    ((congrArg (fun t => RecordDatum.ocomp (RLaws) t (eR)) h5).trans h6)).symm
  exact realNatAt_congr Y N R' X E hK hO hT _ _ (Aq) (AA)

/-- **A realized self-crossing is natural for the unscaled realized product**, cut by the realized projection, when
the map is: `(μ ⊗ e) T = α (e ⊗ e ⊗ e) (e ⊗ T) α⁻¹ (e ⊗ e ⊗ e) (T ⊗ e) α (e ⊗ e ⊗ e) (e ⊗ μ)`. -/
theorem cellHostCross_mul₀ {T : U ⊗ U ⟶ U ⊗ U} (hTa : T.hom ∈ (EActY).actual)
    {X₀ : (Rn).OMap (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)
      (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)}
    (hX0 : X₀ = realNatAt Y N R' X E hK hO T hTa (AA) (AA))
    (hT : (mu ⊗ₘ e) ≫ T = ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ T) ≫
      ((α_ U U U).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)) ≫ (T ⊗ₘ e) ≫ ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ mu)) :
    RecordDatum.ocomp (RLaws) X₀ (RecordDatum.otensor (RLaws) (mR) (eR)) =
      RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (eR) (mR)) (RecordDatum.ocomp (RLaws) (AH)
        (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) X₀ (eR)) (RecordDatum.ocomp (RLaws) (AI)
          (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (eR) X₀) (AH))))) := by
  subst hX0
  have he := CellWordCode.he K
  have hmu := CellWordCode.hmu K
  have hαe' : ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))).hom ∈ (EActY).actual := hαe
  have hαie' : ((α_ U U U).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)).hom ∈ (EActY).actual := hαie
  have hET := actual_tensorHom_cell Y he hTa
  have hTE := actual_tensorHom_cell Y hTa he
  have hEM := actual_tensorHom_cell Y he hmu
  have hME := actual_tensorHom_cell Y hmu he
  have cL := ocomp_two_eq_realNatAt Y N R' X E hK hO hME hTa (AAl) (AA) (AA)
    (cellHostMul₀_otensor_E Y N R' X E hK hO K) rfl
  have k := ocomp_six_eq_realNatAt Y N R' X E hK hO hαe' hET hαie' hTE hαe' hEM (AAl) (AAr) (AAr) (AAl) (AAl) (AAr)
    (AA) (cellHost_assocHom_eq Y N R' X E hK hO K) (cellHostE_otensor_selfMap Y N R' X E hK hO K hTa)
    (cellHost_assocInv_eq Y N R' X E hK hO K) (otensor_selfMap_cellHostE Y N R' X E hK hO K hTa)
    (cellHost_assocHom_eq Y N R' X E hK hO K) (cellHostE_otensor_mul₀ Y N R' X E hK hO K)
  exact cL.trans ((realNatAt_congr Y N R' X E hK hO hT _ _ _ _).trans k.symm)

/-- **A realized self-crossing satisfies the braid relation**, cut by the realized projections, when the map does. -/
theorem cellHostCross_braid {T : U ⊗ U ⟶ U ⊗ U} (hTa : T.hom ∈ (EActY).actual)
    {X₀ : (Rn).OMap (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)
      (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)}
    (hX0 : X₀ = realNatAt Y N R' X E hK hO T hTa (AA) (AA))
    (hT : (T ⊗ₘ e) ≫ ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ T) ≫ ((α_ U U U).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)) ≫
        (T ⊗ₘ e) ≫ ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) =
      ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ T) ≫ ((α_ U U U).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)) ≫ (T ⊗ₘ e) ≫
        ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ T)) :
    RecordDatum.ocomp (RLaws) (AH) (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) X₀ (eR))
      (RecordDatum.ocomp (RLaws) (AI) (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (eR) X₀)
        (RecordDatum.ocomp (RLaws) (AH) (RecordDatum.otensor (RLaws) X₀ (eR)))))) =
      RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (eR) X₀) (RecordDatum.ocomp (RLaws) (AH)
        (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) X₀ (eR)) (RecordDatum.ocomp (RLaws) (AI)
          (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (eR) X₀) (AH))))) := by
  subst hX0
  have he := CellWordCode.he K
  have hmu := CellWordCode.hmu K
  have hαe' : ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))).hom ∈ (EActY).actual := hαe
  have hαie' : ((α_ U U U).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)).hom ∈ (EActY).actual := hαie
  have hET := actual_tensorHom_cell Y he hTa
  have hTE := actual_tensorHom_cell Y hTa he
  have kL := ocomp_six_eq_realNatAt Y N R' X E hK hO hTE hαe' hET hαie' hTE hαe' (AAl) (AAl) (AAr) (AAr) (AAl)
    (AAl) (AAr) (otensor_selfMap_cellHostE Y N R' X E hK hO K hTa) (cellHost_assocHom_eq Y N R' X E hK hO K)
    (cellHostE_otensor_selfMap Y N R' X E hK hO K hTa) (cellHost_assocInv_eq Y N R' X E hK hO K)
    (otensor_selfMap_cellHostE Y N R' X E hK hO K hTa) (cellHost_assocHom_eq Y N R' X E hK hO K)
  have kR := ocomp_six_eq_realNatAt Y N R' X E hK hO hαe' hET hαie' hTE hαe' hET (AAl) (AAr) (AAr) (AAl) (AAl)
    (AAr) (AAr) (cellHost_assocHom_eq Y N R' X E hK hO K) (cellHostE_otensor_selfMap Y N R' X E hK hO K hTa)
    (cellHost_assocInv_eq Y N R' X E hK hO K) (otensor_selfMap_cellHostE Y N R' X E hK hO K hTa)
    (cellHost_assocHom_eq Y N R' X E hK hO K) (cellHostE_otensor_selfMap Y N R' X E hK hO K hTa)
  exact kL.trans ((realNatAt_congr Y N R' X E hK hO hT _ _ _ _).trans kR.symm)


end RNatCell

end SymPlGH.Evaluation.Odd.Record
