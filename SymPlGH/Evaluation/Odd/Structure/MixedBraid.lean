module

public import SymPlGH.Problem.Masked.MaskedMixedPaidBraid
public import SymPlGH.Core.CyclicCarrierProbeCopy
public import SymPlGH.Problem.Masked.MaskedClassPaidBraid
public import SymPlGH.Problem.Masked.MaskedCommonCarrierPoint
public import SymPlGH.Problem.Placed.PlacedCyclicClassCarriers
public import SymPlGH.Problem.Placed.PlacedMixedClassExchange
public import SymPlGH.Problem.Placed.PlacedTagOneClassRefinement

/-!
# The mixed half-braid of the two outer codes from a source vector (Section 44)

Adapted from SymPlGH/Problem/Masked/MaskedMixedPaidBraid.lean of this repository (revision
dca4c3bd): the statement `paidMixed_cyclicBraids` there reads the source vector and the class
refinement from a placed tag-one support pair; here both are hypotheses, so the theorem applies
at every palette carrying the two placed masks, in particular at the raised two-mask palette of a
support pair (Section 44), where the support pair of Lemma 15.8 supplies them by Corollary 15.10.

Theorem 15.11: the mixed half-braids are those of the outer codes `O_L` and `O_R`, with `ξ := w` supported on `S`
and `U w` supported on `T`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical Matrix Kronecker

section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem literalExchange_copy :
    let C := coordinateCodeExchange (D := A) (X := B)
    MatrixPassNatural (successiveCablePassage C C) C (coordinateCopy (C := A))ᴴ := by
  intro C
  apply (matrixPassNatural_copyProduct_iff C).mpr
  intro a b c
  simp only [C, coordinateCodeExchange_block]
  by_cases same : b = c
  · subst c
    by_cases first : a = b <;> simp [first]
  · by_cases first : a = b
    · simp [first,same]
    · simp [first,same]

omit [Fintype A] [Fintype B] in
private theorem literalExchange_second :
    secondProbeExchange (coordinateCodeExchange (D := A) (X := B)) =
      coordinateCodeExchange (D := B) (X := A) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [secondProbeExchange, coordinateCodeExchange, Matrix.one_apply, and_comm]

private theorem literalExchange_units : ProbeExchangeUnits (coordinateCodeExchange (D := A) (X := B)) := by
  constructor
  · intro u v b
    by_cases same : u = b <;> simp [coordinateCodeExchange, Matrix.one_apply, same]
  · intro u v a
    by_cases same : v = a <;> simp [coordinateCodeExchange, Matrix.one_apply, same]

end

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S T : Finset (Fin q)}

local notation "read" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "RightCode" => Fin (Fintype.card (Fin q) / S.card)
local notation "LeftCode" => Fin (Fintype.card (Fin q) / T.card)
local notation "neutral" => (0 : Fin 1 → R.PortCurrent)
local notation "charged" => (fun _ : Fin 1 => ((0,-1) : R.PortCurrent))

private theorem swap_rightChart : swapPacketChart K = L := by
  let colour : Fin q ↪ Fin q ⊕ Fin q := ⟨Sum.inr, Sum.inr_injective⟩
  exact swapPacketChart_host colour

private theorem swap_leftChart : swapPacketChart L = K := by
  let colour : Fin q ↪ Fin q ⊕ Fin q := ⟨Sum.inl, Sum.inl_injective⟩
  exact swapPacketChart_host colour

private theorem swap_composedChart {n : ℕ} {D X : Type} [Fintype D]
    (J : Matrix (Fin n → Fin q ⊕ Fin q) D ℂ) (F : Matrix D X ℂ) :
    swapPacketChart (J * F) = swapPacketChart J * F := by
  unfold swapPacketChart
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id]

private theorem classChart_isometry {D : Type} [Fintype D] [DecidableEq D]
    (J : Matrix (Fin 1 → Fin q ⊕ Fin q) (Fin q) ℂ) (U : Matrix (Fin q) D ℂ)
    (jIso : Jᴴ * J = 1) (uIso : Uᴴ * U = 1) : (J * U)ᴴ * (J * U) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, jIso, Matrix.one_mul, uIso]

private theorem placeReverseCarrier
    (B : PlacedMaskedHadamardForm R.transpose P.transpose.field.complexEmbedding T)
    (common : R.rightOrder = R.leftOrder)
    (raw : PlacedCarrierRead (code := rightSite) (g := 0) (side := false)
      P.transpose.field.complexEmbedding (K * B.numbering.classInclusion) L
      (PlacedMaskedHadamardForm.leftCyclicCharge R.transpose (R.leftOrder-1))
      (carrierPowerPassage (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource Hᵀ)
        B.numbering.chargedPassage) (R.leftOrder-1))) :
    let J := L * B.numbering.classInclusion
    let V := carrierPowerPassage (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource Hᵀ)
      B.numbering.chargedPassage) (R.leftOrder-1)
    V ∈ R.currentCodeMapBank (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
      (Fin.append neutral charged) (Fin.append charged neutral) (orderedProductChart J K) (orderedProductChart K J) := by
  intro J V
  have grade := classCarrierWire_minusOneGrade (R := R) common
  have inputs : Bool.not ∘ Fin.append rightSite leftSite = Fin.append leftSite rightSite := by
    funext i
    fin_cases i <;> rfl
  have outputs : Bool.not ∘ Fin.append leftSite rightSite = Fin.append rightSite leftSite := by
    funext i
    fin_cases i <;> rfl
  let c := fun _ : Fin 1 => PlacedMaskedHadamardForm.leftCyclicCharge R.transpose (R.leftOrder-1)
  have entry : Prod.swap ∘ Fin.append (0 : Fin 1 → R.transpose.PortCurrent) c = Fin.append neutral charged := by
    funext i
    fin_cases i
    · rfl
    · exact congrArg (fun a : ZMod R.rightOrder => ((0,a) : R.PortCurrent)) grade
  have exit : Prod.swap ∘ Fin.append c (0 : Fin 1 → R.transpose.PortCurrent) = Fin.append charged neutral := by
    funext i
    fin_cases i
    · exact congrArg (fun a : ZMod R.rightOrder => ((0,a) : R.PortCurrent)) grade
    · rfl
  let G : MarkedRectangularOperator R (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
      (Fin.append neutral charged) (Fin.append charged neutral) :=
    raw.placed.swapShores.castWordsAndCurrents inputs outputs entry exit
  refine ⟨G,raw.scale,raw.live,?_⟩
  rw [show G.table = raw.placed.swapShores.table from table_castWordsAndCurrents _ _ _ _ _]
  have table := raw.placed.table_map_swapShores (embed := P.transpose.field.complexEmbedding)
  rw [raw.read, swapPacketChart_sandwich] at table
  simp only [swapPacketChart_product, swap_composedChart, swap_leftChart, swap_rightChart] at table
  exact table



namespace MixedBraid

local notation "S₀" => S
local notation "T₀" => T
local notation "N" => R.leftOrder
local notation "RR" => Fin (Fintype.card (Fin q) / (Finset.card S₀))
local notation "LL" => Fin (Fintype.card (Fin q) / (Finset.card T₀))
local notation "two" => Fin.append rightSite rightSite
local notation "three" => fiveRailWord rightSite leftSite rightSite

set_option maxHeartbeats 3200000 in
/-- **(Section 15)** (Section 15): the literal mixed exchange of the two outer codes satisfies the
half-braid at every common cyclic carrier grade on both shores, given a source vector `ξ`
supported on `S` with `H ξ` supported on `T` and the refinement of Corollary 15.10. -/
theorem mixed_cyclicBraids_of_source
    (A : PlacedMaskedHadamardForm R read S₀)
    (B : PlacedMaskedHadamardForm R.transpose P.transpose.field.complexEmbedding T₀)
    (Q : PlacedFineClassProjection R A.numbering)
    (common : R.rightOrder = N) (periodic : ∀ a b, P.block a b ^ N = 1)
    (hadamard : Matrix.IsHadamard H) (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, read (P.block a b ^ (M.period-1)) = star (read (P.block a b)))
    (left : ∀ m a, read (P.leftFields.get (M.leftLabel m) a) = star (read (P.leftFields.get m a)))
    (right : ∀ m b, read (P.rightFields.get (M.rightLabel m) b) = star (read (P.rightFields.get m b)))
    (finite : ∀ {n : ℕ} (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite)
    (ξ : Fin q → ℂ) (ξLive : ξ ≠ 0) (ξRight : ∀ a, ξ a ≠ 0 ↔ a ∈ S₀) (ξLeft : ∀ b, (H *ᵥ ξ) b ≠ 0 ↔ b ∈ T₀)
    (refineClass : ∀ a b, (A.numbering.row a).2 = (A.numbering.row b).2 →
      (B.numbering.column a).1 = (B.numbering.column b).1) :
    let C := coordinateCodeExchange (D := RR) (X := LL)
    let P_R := A.numbering.chargedPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H) P_R
    let Q_L := B.numbering.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource Hᵀ) Q_L
    (∀ n : ℕ, ProbeHalfBraid C (carrierPowerPassage P_R n) (carrierPowerPassage Q_R ((N-1)*n))) ∧
    (∀ n : ℕ, ProbeHalfBraid C (carrierPowerPassage P_L n) (carrierPowerPassage Q_L ((N-1)*n))) := by
  intro C P_R P_L Q_L Q_R
  let J := K * A.numbering.classInclusion
  let W := L * B.numbering.classInclusion
  let U := MaskedDoubleHadamardForm.normalizedSource H
  let V := MaskedDoubleHadamardForm.normalizedSource Hᵀ
  let N' := N-1
  let P₁ := carrierPowerPassage P_R 1
  let Q₁ := carrierPowerPassage Q_R N'
  let _ : Nonempty RR := ⟨A.numbering.referenceClass⟩
  let _ : Nonempty LL := ⟨B.numbering.referenceClass⟩
  let _ : Nonempty (Fin q) := ⟨A.numbering.anchor.val⟩
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have lIso := physicalPinChart_isometry (leftColourEmbedding q q)
  have jIso : Jᴴ * J = 1 := classChart_isometry K _ kIso A.numbering.classInclusion_isometry
  have wIso : Wᴴ * W = 1 := classChart_isometry L _ lIso B.numbering.classInclusion_isometry
  have uIso : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := normalizedHadamard_unitary H hadamard
  have vIso := normalizedHadamard_unitary Hᵀ hadamard.transpose
  have cIso : Cᴴ * C = 1 ∧ C * Cᴴ = 1 := reindexPassage_unitary
    (Equiv.prodComm LL RR) (Equiv.refl (RR × LL)) (1 : Matrix (RR × LL) (RR × LL) ℂ) (by simp) (by simp)
  have periodT (a b : Fin q) : P.transpose.block a b ^ R.transpose.leftOrder = 1 := by
    change P.block b a ^ R.rightOrder = 1
    rw [common]
    exact periodic b a
  have periodC (a b : Fin q) : H a b ^ N = 1 := by
    change read (P.block a b) ^ N = 1
    rw [← map_pow, periodic, map_one]
  have finiteR := finite (operatorContour two two)
  have finiteL : (ResidueBoundaryGadget.rays R.transpose (operatorContour two two)).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose R _ _ (fun _ => (Bool.not_not _).symm)
      (finite (fun i => !(operatorContour two two) i))
  let mirrorT := M.swapShores
  have edgeT (a b : Fin q) : P.transpose.field.complexEmbedding (P.transpose.block a b ^ (mirrorT.period-1)) =
      star (P.transpose.field.complexEmbedding (P.transpose.block a b)) := edge b a
  have aOwn := A.chargedCarrierSupport_of_finiteRays common periodic hadamard M edge left right finiteR
  have aAcross := A.form.chargedSourceTransport_support hadamard
  have aCycle := A.chargedCycle_source_and_period common periodic hadamard M edge left right finiteR
  have bOwn := B.chargedCarrierSupport_of_finiteRays common.symm periodT hadamard.transpose mirrorT edgeT right left finiteL
  have bAcross := B.form.chargedSourceTransport_support hadamard.transpose
  have bCycle := B.chargedCycle_source_and_period common.symm periodT hadamard.transpose mirrorT edgeT right left finiteL
  have bAcrossSeam : carrierPowerPassage Q_R N = carrierPowerPassage Q_R 0 := by
    rw [← common]
    exact bCycle.2.2
  have bOwnSeam : carrierPowerPassage Q_L N = carrierPowerPassage Q_L 0 := by
    rw [← common]
    exact bCycle.2.1
  have fixed := A.numbering.common_right_carrier_point B.numbering A.form B.form hadamard N R.leftPositive
    periodC ξ (fun a outside => not_not.mp (mt (ξRight a).mp outside))
    (fun b outside => not_not.mp (mt (ξLeft b).mp outside)) bCycle.1
  obtain ⟨⟨aPaid⟩,_⟩ := A.nonempty_cyclicClassCarriers common periodic hadamard M edge left right finiteR 1
  obtain ⟨_,⟨bPaid⟩⟩ := B.nonempty_cyclicClassCarriers common.symm periodT hadamard.transpose mirrorT edgeT
    right left finiteL N'
  have bNative := placeReverseCarrier B common bPaid
  obtain ⟨swap,k,kLive,swapRead⟩ := A.exists_placedMixedClassExchange B Q refineClass hadamard
    common periodic M edge left right
  obtain ⟨E,ext,keepQbar,⟨conj,conjRead⟩,roots⟩ := P.field.exists_conjugateExtension_sqrtThrough q
  let lift := ext.toRingHom
  have keep (z : P.field.K) : E.complexEmbedding (lift z) = read z :=
    congrArg SymPlGH.Bridge.qbarComplexEmbedding (keepQbar z)
  let R₁ := R.coefficientExtend lift
  let M₁ := M.coefficientExtend lift
  obtain ⟨edge₁,left₁,right₁⟩ := MarkedMirrorPlacement.coefficientExtend_complexRead lift keep M edge left right
  obtain ⟨u,uRead⟩ := roots (Finset.card S₀) (by simpa only [Fintype.card_fin] using (Finset.card_le_univ S₀))
  obtain ⟨v,vRead⟩ := roots (Finset.card T₀) (by simpa only [Fintype.card_fin] using (Finset.card_le_univ T₀))
  let ar := A.classMean.rectangular
  let bl := B.classMean.rectangular
  let aScale := A.classMean.scalar⁻¹
  let bScale : P.field.K := B.classMean.scalar⁻¹
  have liveA : aScale ≠ 0 := inv_ne_zero A.classMean.scalarLive
  have liveB : bScale ≠ 0 := inv_ne_zero B.classMean.scalarLive
  have mergeA := class_merge_in_extension lift keep S₀ (Finset.card_pos.mpr ⟨_,A.numbering.anchor.property⟩)
    u uRead aScale liveA (ar.decoderProduct ar) (A.classMean.table_map_classProduct A.numbering)
  let mergeB₀ := bl.decoderProduct bl
  have mergeWord : Bool.not ∘ Fin.append rightSite rightSite = Fin.append leftSite leftSite := by
    funext i
    fin_cases i <;> rfl
  have mergeCur : Prod.swap ∘ Fin.append (0 : Fin 1 → R.transpose.PortCurrent) 0 = Fin.append neutral neutral := by
    funext i
    fin_cases i <;> rfl
  let mergeB : MarkedRectangularOperator R (Fin.append leftSite leftSite) leftSite
      (Fin.append neutral neutral) neutral :=
    mergeB₀.swapShores.castWordsAndCurrents mergeWord rfl mergeCur rfl
  have mergeTable : mergeB.table.map read = (read bScale ^ 2 * hadamardClassScale T₀) •
      (W * (coordinateCopy (C := LL))ᴴ * (orderedProductChart W W)ᴴ) := by
    rw [show mergeB.table = mergeB₀.swapShores.table from table_castWordsAndCurrents _ _ _ _ _]
    have table := mergeB₀.table_map_swapShores (embed := P.transpose.field.complexEmbedding)
    rw [show mergeB₀.table.map P.transpose.field.complexEmbedding = _ from
      B.classMean.table_map_classProduct B.numbering, swapPacketChart_sandwich] at table
    simp only [swapPacketChart_product, swap_composedChart, swap_rightChart] at table
    exact table
  have mergeBpaid := class_merge_in_extension lift keep T₀ (Finset.card_pos.mpr ⟨_,B.numbering.anchor.property⟩)
    v vRead bScale liveB mergeB mergeTable
  have copyA := R₁.currentCodeMapBank_adjoint M₁ edge₁ left₁ right₁ conj conjRead mergeA
  have copyB := R₁.currentCodeMapBank_adjoint M₁ edge₁ left₁ right₁ conj conjRead mergeBpaid
  rw [Matrix.conjTranspose_conjTranspose] at copyA copyB
  have wireA : (1 : Matrix RR RR ℂ) ∈ R₁.currentCodeMapBank rightSite rightSite neutral neutral J J := by
    apply currentCodeMapBank_coefficientExtend_read lift keep ar (lift aScale) ((map_ne_zero lift).mpr liveA)
    rw [keep, Matrix.mul_one, A.classMean.rectangular_table A.numbering, show J = K * A.numbering.classInclusion from rfl,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have wireB : (1 : Matrix LL LL ℂ) ∈ R₁.currentCodeMapBank leftSite leftSite neutral neutral W W := by
    apply currentCodeMapBank_coefficientExtend_read lift keep B.classMean.leftRectangular (lift bScale)
      ((map_ne_zero lift).mpr liveB)
    rw [keep, Matrix.mul_one, B.classMean.leftRectangular_table B.numbering]
  obtain ⟨host,h,hLive,hostRead⟩ := PlacedMaskedHadamardForm.numbered_signed_wire common periodic hadamard
    (Fin.pos A.numbering.anchor.val)
  have wireHost : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R₁.currentCodeMapBank rightSite rightSite charged charged K K := by
    apply currentCodeMapBank_coefficientExtend_read lift keep host (lift h) ((map_ne_zero lift).mpr hLive)
    simpa only [keep] using hostRead
  have passA : P₁ ∈ R₁.currentCodeMapBank (Fin.append rightSite rightSite) (Fin.append rightSite rightSite)
      (Fin.append neutral charged) (Fin.append charged neutral) (orderedProductChart J K) (orderedProductChart K J) := by
    have grade : PlacedMaskedHadamardForm.rightCyclicCharge R 1 = (0,-1) := by
      simp [PlacedMaskedHadamardForm.rightCyclicCharge]
    let G := aPaid.placed.castWordsAndCurrents rfl rfl
      (by rw [grade]) (by rw [grade])
    apply currentCodeMapBank_coefficientExtend_read lift keep G (lift aPaid.scale) ((map_ne_zero lift).mpr aPaid.live)
    rw [show G.table = aPaid.placed.table from table_castWordsAndCurrents _ _ _ _ _, keep]
    exact aPaid.read
  obtain ⟨G,g,gLive,gRead⟩ := bNative
  have passB : Q₁ ∈ R₁.currentCodeMapBank (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
      (Fin.append neutral charged) (Fin.append charged neutral) (orderedProductChart W K) (orderedProductChart K W) := by
    apply currentCodeMapBank_coefficientExtend_read lift keep G (lift g) ((map_ne_zero lift).mpr gLive)
    exact (by simpa only [keep] using gRead)
  have exchange : C ∈ R₁.currentCodeMapBank (Fin.append rightSite leftSite) (Fin.append leftSite rightSite)
      (Fin.append neutral neutral) (Fin.append neutral neutral) (orderedProductChart J W) (orderedProductChart W J) := by
    apply currentCodeMapBank_coefficientExtend_read lift keep swap (lift k) ((map_ne_zero lift).mpr kLive)
    exact (by simpa only [keep] using swapRead)
  have probeA := carrierPowerPassage_probeCopy P_R aOwn.1 aOwn.2
    (A.numbering.chargedPassage_copyNatural A.form hadamard).1 N R.leftPositive aCycle.2.1 1
  have probeB := carrierPowerPassage_probeCopy Q_R bAcross.1 bAcross.2
    ((B.numbering.chargedPassage_copyNatural B.form hadamard.transpose).1.transport_probe_copy V vIso.1)
    N R.leftPositive bAcrossSeam N'
  have swappedCopy : MatrixPassNatural (successiveCablePassage (secondProbeExchange C) (secondProbeExchange C))
      (secondProbeExchange C) (coordinateCopy (C := LL))ᴴ := by
    rw [show C = coordinateCodeExchange from rfl, literalExchange_second]
    exact literalExchange_copy
  have braid : ProbeHalfBraid C P₁ Q₁ := R₁.probeHalfBraid_of_currentHost jIso wIso kIso C P₁ Q₁
    cIso.1 cIso.2 (carrierPowerPassage_unitary _ aOwn.1 aOwn.2 1).2
    (carrierPowerPassage_unitary _ bAcross.1 bAcross.2 N').2 literalExchange_copy swappedCopy probeA probeB
    literalExchange_units ξ ξLive fixed.1 fixed.2 exchange passA passB
    copyA copyB
    wireA wireB wireHost M₁ edge₁ left₁ right₁ conj conjRead
    (ResidueBoundaryGadget.finite_rays_coefficientExtend lift (finite (operatorContour three three)))
  have aSlide (j i : RR) : passageBlock P₁ j i * Uᴴ = Uᴴ * passageBlock (carrierPowerPassage P_L 1) j i := by
    have first := aCycle.1 1
    have source : Matrix.map H (· ^ (1 : ℕ)) = H := by ext x y; rw [Matrix.map_apply,pow_one]
    dsimp only at first
    rw [source] at first
    have compare := (matrixCarrierNaturality_iff_block _ _ H).mp first j i
    have forward : passageBlock (carrierPowerPassage P_L 1) j i * U = U * passageBlock P₁ j i := by
      rw [show U = hadamardClassScale (Fin q) • H from rfl, Matrix.mul_smul, Matrix.smul_mul, compare]
    calc
      _ = (Uᴴ * U) * passageBlock P₁ j i * Uᴴ := by rw [uIso.1, Matrix.one_mul]
      _ = Uᴴ * (U * passageBlock P₁ j i) * Uᴴ := by rw [Matrix.mul_assoc Uᴴ U]
      _ = _ := by
        rw [← forward]
        simp only [Matrix.mul_assoc,uIso.2,Matrix.mul_one]
  have bSlide (j i : LL) : passageBlock Q₁ j i * Uᴴ = Uᴴ * passageBlock (carrierPowerPassage Q_L N') j i := by
    have reverse := bCycle.1 N'
    dsimp only at reverse
    let source := Matrix.map Hᵀ (fun z => z ^ N')
    change carrierPowerPassage Q_R N' * ((1 : Matrix LL LL ℂ) ⊗ₖ source) =
      (source ⊗ₖ (1 : Matrix LL LL ℂ)) * carrierPowerPassage Q_L N' at reverse
    dsimp only [source] at reverse
    rw [MaskedHadamardClassNumbering.transposePower_atReverse N R.leftPositive periodC] at reverse
    have compare := (matrixCarrierNaturality_iff_block _ _ Hᴴ).mp reverse j i
    rw [show U = hadamardClassScale (Fin q) • H from rfl, Matrix.conjTranspose_smul, hadamardClassScale_adjoint,
      Matrix.mul_smul, Matrix.smul_mul, compare]
  have oppositeBraid := braid.restrict Uᴴ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using uIso.2) aSlide bSlide
  constructor
  · intro n
    simpa only [Nat.one_mul] using braid.cyclic_carrier_multiples 1 N' aOwn.1 bAcross.1 aOwn.2 bAcross.2
      N R.leftPositive (by simpa only [Nat.one_mul] using aCycle.2.1)
      (carrierPowerPassage_periodMultiple _ bAcross.1 bAcross.2 N bAcrossSeam N') n
  · intro n
    simpa only [Nat.one_mul] using oppositeBraid.cyclic_carrier_multiples 1 N' aAcross.1 bOwn.1 aAcross.2 bOwn.2
      N R.leftPositive (by simpa only [Nat.one_mul] using aCycle.2.2)
      (carrierPowerPassage_periodMultiple _ bOwn.1 bOwn.2 N bOwnSeam N') n

end MixedBraid

end SymPlGH.TwoSorted
