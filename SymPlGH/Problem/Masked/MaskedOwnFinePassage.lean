module

public import SymPlGH.Problem.Masked.MaskedNeutralSelfPassage
public import SymPlGH.Problem.Placed.PlacedFineProjectionTable
public import SymPlGH.Problem.Native.NativePaidCutColourExchange
public import SymPlGH.Core.Checkerboard.CheckerboardCoarseClassAction
public import SymPlGH.Problem.Placed.PlacedAnchorTransparency

/-!
# The original neutral passage through its own fine classes

The opposite mask supplies the actual fine projection on this
shore. The neutral passage fixes its range by the finite marginal
test. Sew the same projection at the input and output cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Matrix Classical Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S T : Finset (Fin q)}

local notation "read" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "Hᵀ" => (Matrix.of fun a b : Fin q => P.transpose.field.complexEmbedding (P.transpose.block a b))
local notation "site" => (fun _ : Fin 1 => true)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "Code" => Fin (Fintype.card (Fin q) / S.card)

private theorem swap_fine_chart (F : Matrix (Fin q) T ℂ) : swapPacketChart (L * F) = K * F := by
  let colour : Fin q ↪ Fin q ⊕ Fin q := ⟨Sum.inl,Sum.inl_injective⟩
  have swapped : swapPacketChart L = K := by
    calc
      _ = physicalPinChart (singleHostNumbering (oppositePacketColour colour)) := swapPacketChart_host colour
      _ = _ := rfl
  change (L * F).submatrix (swapPacketPins 1).symm id = K * F
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id]
  exact congrArg (· * F) swapped

/-- The fine projection of the transposed palette uses the
unchanged actual site of the original right shore. -/
theorem PlacedFineClassProjection.right_mem_currentBank
    {C : MaskedHadamardClassNumbering Hᵀ T} (Q : PlacedFineClassProjection R.transpose C) :
    C.fineInclusion * C.fineInclusionᴴ ∈ R.currentCodeMapBank site site 0 0 K K := by
  let F := C.fineInclusion
  let Q₀ : MarkedRectangularOperator R site site 0 0 := Q.rectangular.swapShores
  let s : P.field.K := Q.scalar⁻¹
  let I := (1 : Matrix T T ℂ)
  have localTable : Q.rectangular.table.map P.transpose.field.complexEmbedding = read s • (L * F * I * (L * F)ᴴ) := by
    rw [Matrix.mul_one]
    exact Q.rectangular_table
  refine ⟨Q₀,s,inv_ne_zero Q.scalarLive,?_⟩
  have swapped := Q.rectangular.table_map_swapShores (embed := P.transpose.field.complexEmbedding)
  rw [localTable,swapPacketChart_sandwich,swap_fine_chart,Matrix.mul_one] at swapped
  have withId : Q₀.table.map read = read s • (K * F * (K * F)ᴴ) := by
    exact swapped
  rw [withId,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rfl

private theorem fineClassScale_live (C : MaskedHadamardClassNumbering Hᵀ T) :
    hadamardClassScale (Fin (Fintype.card (Fin q) / T.card)) ≠ 0 := by
  let E := Fin (Fintype.card (Fin q) / T.card)
  let _ : Nonempty E := ⟨C.referenceClass⟩
  intro zero
  have h := hadamardClassScale_mul_self (D := E)
  rw [zero,zero_mul] at h
  exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h.symm

private theorem fineProjection_fixes_uniform (C : MaskedHadamardClassNumbering Hᵀ T) :
    (C.fineInclusion * C.fineInclusionᴴ) *ᵥ (fun _ => 1) = fun _ => 1 := by
  let A := C.fineInclusion
  let α := hadamardClassScale (Fin (Fintype.card (Fin q) / T.card))
  have uniform : A *ᵥ (fun _ => 1) = α • (fun _ : Fin q => 1) := by
    funext a
    change (∑ j : T, A a j * (1 : ℂ)) = α * 1
    have atPin (j : T) : A a j = if (C.row a).2 = j then α else 0 := rfl
    simp only [atPin,mul_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have fixed : (A * Aᴴ) *ᵥ (A *ᵥ (fun _ => 1)) = A *ᵥ (fun _ => 1) := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,C.fineInclusion_isometry,Matrix.mul_one]
  rw [uniform,Matrix.mulVec_smul] at fixed
  exact (smul_right_injective (M := Fin q → ℂ) (fineClassScale_live C)) fixed

/-- The original class code passes its own shore's fine chart
by a unitary placed on the exact two neutral cuts. -/
theorem PlacedMaskedHadamardForm.paid_ownFinePassage
    (A : PlacedMaskedHadamardForm R read S)
    {C : MaskedHadamardClassNumbering Hᵀ T} (Q : PlacedFineClassProjection R.transpose C)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H) (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, read (P.block a b ^ (M.period-1)) = star (read (P.block a b)))
    (left : ∀ m a, read (P.leftFields.get (M.leftLabel m) a) = star (read (P.leftFields.get m a)))
    (right : ∀ m b, read (P.rightFields.get (M.rightLabel m) b) = star (read (P.rightFields.get m b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour site site)).Finite) :
    let F := C.fineInclusion
    let J := K * A.numbering.classInclusion
    let V := restrictProbePassage F A.numbering.neutralPassage
    let W := secondProbeExchange V
    Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
    MatrixPassNatural (successiveCablePassage V V) V (coordinateCopy (C := Code))ᴴ ∧
    MatrixPassNatural V (successiveCablePassage V V) (coordinateCopy (C := Code)) ∧
    MatrixPassNatural (successiveCablePassage W W) W (coordinateCopy (C := T))ᴴ ∧
    MatrixPassNatural W (successiveCablePassage W W) (coordinateCopy (C := T)) ∧
    V ∈ R.currentCodeMapBank (Fin.append site site) (Fin.append site site) (Fin.append 0 0) (Fin.append 0 0)
      (orderedProductChart J (K * F)) (orderedProductChart (K * F) J) := by
  intro F J V W
  let N := A.numbering
  let E := F * Fᴴ
  have fIso : Fᴴ * F = 1 := C.fineInclusion_isometry
  have hermitian : E.IsHermitian := by
    simp only [Matrix.IsHermitian,E,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have idem : IsIdempotentElem E := by
    change (F * Fᴴ) * (F * Fᴴ) = F * Fᴴ
    rw [Matrix.mul_assoc F,← Matrix.mul_assoc Fᴴ F,fIso,Matrix.one_mul]
  obtain ⟨raw⟩ := A.nonempty_placedNeutralClassRectangle common periodic hadamard
  have nativeQ := Q.right_mem_currentBank
  have commutes := raw.commutes_paidRange N A.classMean A.form hadamard A.classSupport E hermitian idem
    (fineProjection_fixes_uniform C) nativeQ M edge left right finite
  have unitary := restrictProbePassage_unitary_of_projection N.neutralPassage F fIso
    (N.neutralPassage_unitary A.form hadamard A.classSupport).1 commutes
  have kept (j i : Code) (v : T → ℂ) :
      ∃ w : T → ℂ, passageBlock N.neutralPassage j i *ᵥ (F *ᵥ v) = F *ᵥ w := by
    refine ⟨passageBlock V j i *ᵥ v,?_⟩
    rw [Matrix.mulVec_mulVec,restrictProbePassage_block_slide_of_projection N.neutralPassage F fIso commutes,
      ← Matrix.mulVec_mulVec]
  let label (a : Fin q) := (C.row a).2
  have onto : Function.Surjective label := by
    intro c
    exact ⟨C.row.symm (C.referenceClass,c),by simp [label]⟩
  let α := hadamardClassScale (Fin (Fintype.card (Fin q) / T.card))
  have coordinates (a : Fin q) (c : T) : F a c = if label a = c then α else 0 := rfl
  have codeCopy := (N.neutralPassage_codeCopyNatural A.form hadamard A.classSupport).1.restrict_probe_product F fIso kept
  have hostCopy := coarseClassPassage_copyRight label onto F α (fineClassScale_live C) coordinates N.neutralPassage
    fIso kept (N.neutralPassage_hostCopyNatural A.form hadamard A.classSupport).1
  have flipped := reindexPassage_unitary (Equiv.prodComm Code T) (Equiv.prodComm T Code) V unitary.1 unitary.2
  have codeCable := successiveCablePassage_unitary V V unitary.1 unitary.2 unitary.1 unitary.2
  have hostCable := successiveCablePassage_unitary W W flipped.1 flipped.2 flipped.1 flipped.2
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have jIso : Jᴴ * J = 1 := by
    rw [show J = K * N.classInclusion from rfl,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc Kᴴ,kIso,Matrix.one_mul,N.classInclusion_isometry]
  have placed := R.currentCodeMapBank_restrictCarrier jIso kIso F N.neutralPassage
    (A.classMean.identity_mem_currentBank N) nativeQ (raw.mem_currentBank N)
  have matrix : restrictBetweenCurrentCharts F F N.neutralPassage = V := by
    rw [restrictBetweenCurrentCharts,show V = restrictProbePassage F N.neutralPassage from rfl,
      restrictProbePassage_eq_compression,Matrix.mul_assoc]
  exact ⟨unitary.1,unitary.2,codeCopy,
    by simpa only [Matrix.conjTranspose_conjTranspose] using codeCopy.adjoint codeCable.2 unitary.1,
    hostCopy,by simpa only [Matrix.conjTranspose_conjTranspose] using hostCopy.adjoint hostCable.2 flipped.1,
    matrix ▸ placed⟩

/-- The actual copied mask point is transparent at the
own-shore fine passage in the original coordinate numbering. -/
theorem PlacedMaskedHadamardForm.ownFinePassage_copiedPoint
    (A : PlacedMaskedHadamardForm R read S) (C : MaskedHadamardClassNumbering Hᵀ T)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H)
    {f : Fin q → P.field.K} (mask : PlacedUnaryField R true 0 (f ∘ rightUnaryIndex))
    (maskRead : ∀ i, read (f i) = if i ∈ S then 1 else 0)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour site site)).Finite) (j : Code) :
    passageBlock (restrictProbePassage C.fineInclusion A.numbering.neutralPassage) j A.numbering.referenceClass =
      if j = A.numbering.referenceClass then 1 else 0 := by
  obtain ⟨G⟩ := A.nonempty_placedNeutralClassRectangle common periodic hadamard
  rw [restrictProbePassage_block,
    G.transparentAtMask_of_commonPeriod A.form hadamard A.classSupport mask maskRead common periodic finite j]
  by_cases same : j = A.numbering.referenceClass <;> simp [same,C.fineInclusion_isometry]

end SymPlGH.TwoSorted
