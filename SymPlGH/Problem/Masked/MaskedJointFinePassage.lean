module

public import SymPlGH.Problem.Marked.MarkedOrderedCable
public import SymPlGH.Problem.Masked.MaskedOwnFinePassage
public import SymPlGH.Problem.Placed.PlacedMixedClassExchange
public import SymPlGH.Core.JointFineCarrierPoint

/-!
# The two original mask codes at a fine cut

The opposite code exchanges literally with the fine carrier.
The own code uses its paid restriction to the same carrier.
The ordered cable retains both code sites and both copied points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Classical Matrix Kronecker

variable {k n : ℕ} {D X : Type} [Fintype D]

private theorem swap_composed_chart (J : Matrix (Fin n → Fin k ⊕ Fin k) D ℂ) (F : Matrix D X ℂ) :
    swapPacketChart (J * F) = swapPacketChart J * F := by
  unfold swapPacketChart
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id]

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S T : Finset (Fin q)}

local notation "read" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "RightCode" => Fin (Fintype.card (Fin q) / S.card)
local notation "LeftCode" => Fin (Fintype.card (Fin q) / T.card)
local notation "zero" => (0 : Fin 1 → R.PortCurrent)

private theorem swapped_right_chart : swapPacketChart K = L := by
  let colour : Fin q ↪ Fin q ⊕ Fin q := ⟨Sum.inr,Sum.inr_injective⟩
  exact swapPacketChart_host colour

private theorem swapped_left_chart : swapPacketChart L = K := by
  let colour : Fin q ↪ Fin q ⊕ Fin q := ⟨Sum.inl,Sum.inl_injective⟩
  exact swapPacketChart_host colour

/-- The opposite outer code exchanges literally with the fine
carrier on the original marked right cuts. -/
theorem PlacedMaskedHadamardForm.paid_oppositeFinePassage
    (B : PlacedMaskedHadamardForm R.transpose P.transpose.field.complexEmbedding T)
    (Q : PlacedFineClassProjection R.transpose B.numbering)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H) (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, read (P.block a b ^ (M.period-1)) = star (read (P.block a b)))
    (left : ∀ m a, read (P.leftFields.get (M.leftLabel m) a) = star (read (P.leftFields.get m a)))
    (right : ∀ m b, read (P.rightFields.get (M.rightLabel m) b) = star (read (P.rightFields.get m b))) :
    let J := L * B.numbering.classInclusion
    let F := K * B.numbering.fineInclusion
    coordinateCodeExchange (D := LeftCode) (X := T) ∈
      R.currentCodeMapBank (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
        (Fin.append zero zero) (Fin.append zero zero) (orderedProductChart J F) (orderedProductChart F J) := by
  intro J F
  have swappedPeriod (a b : Fin q) : P.transpose.block a b ^ R.transpose.leftOrder = 1 := by
    change P.block b a ^ R.rightOrder = 1
    rw [common]
    exact periodic b a
  obtain ⟨G,s,live,placed⟩ := B.charged.exists_placedFineCarrierExchange B.classMean B.numbering Q B.form
    hadamard.transpose common.symm swappedPeriod M.swapShores (fun a b => edge b a) right left
  have input : Bool.not ∘ (![true,false] : Fin 2 → Bool) = Fin.append leftSite rightSite := by
    funext i
    fin_cases i <;> rfl
  have output : Bool.not ∘ (![false,true] : Fin 2 → Bool) = Fin.append rightSite leftSite := by
    funext i
    fin_cases i <;> rfl
  have currents : Prod.swap ∘ (0 : Fin 2 → R.transpose.PortCurrent) = Fin.append zero zero := by
    funext i
    fin_cases i <;> rfl
  let E : MarkedRectangularOperator R (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
      (Fin.append zero zero) (Fin.append zero zero) :=
    G.swapShores.castWordsAndCurrents input output currents currents
  refine ⟨E,s,live,?_⟩
  have moved := G.table_map_swapShores (embed := P.transpose.field.complexEmbedding)
  rw [placed,swapPacketChart_sandwich] at moved
  simp only [swapPacketChart_product,swap_composed_chart,swapped_left_chart,swapped_right_chart] at moved
  rw [show E.table = G.swapShores.table from table_castWordsAndCurrents _ _ _ _ _]
  exact moved

/-- The two original code points pass the same fine carrier in
the paid ordered cable. Both original code sites stay on the cut. -/
theorem PlacedMaskedHadamardForm.paid_jointFinePassage
    (A : PlacedMaskedHadamardForm R read S)
    (B : PlacedMaskedHadamardForm R.transpose P.transpose.field.complexEmbedding T)
    (Q : PlacedFineClassProjection R.transpose B.numbering)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H) (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, read (P.block a b ^ (M.period-1)) = star (read (P.block a b)))
    (left : ∀ m a, read (P.leftFields.get (M.leftLabel m) a) = star (read (P.leftFields.get m a)))
    (right : ∀ m b, read (P.rightFields.get (M.rightLabel m) b) = star (read (P.rightFields.get m b)))
    {f : Fin q → P.field.K} (mask : PlacedUnaryField R true 0 (f ∘ rightUnaryIndex))
    (maskRead : ∀ i, read (f i) = if i ∈ S then 1 else 0)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour rightSite rightSite)).Finite) :
    let F := K * B.numbering.fineInclusion
    let J := L * B.numbering.classInclusion
    let E := K * A.numbering.classInclusion
    let U := restrictProbePassage B.numbering.fineInclusion A.numbering.neutralPassage
    let V := successiveCablePassage (coordinateCodeExchange (D := LeftCode) (X := T)) U
    let p := Matrix.of (fun (i : LeftCode) (_ : Unit) => if i = B.numbering.referenceClass then (1 : ℂ) else 0)
    let q := Matrix.of (fun (i : RightCode) (_ : Unit) => if i = A.numbering.referenceClass then (1 : ℂ) else 0)
    Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
    MatrixPassNatural unitCarrierPassage V (columnTensor p q) ∧
    V ∈ R.currentCodeMapBank (Fin.append (Fin.append leftSite rightSite) rightSite)
      (Fin.append rightSite (Fin.append leftSite rightSite))
      (Fin.append (Fin.append zero zero) zero) (Fin.append zero (Fin.append zero zero))
      (orderedProductChart (orderedProductChart J E) F) (orderedProductChart F (orderedProductChart J E)) := by
  intro F J E U V p qPoint
  let X : Matrix (T × LeftCode) (LeftCode × T) ℂ := coordinateCodeExchange
  have xUnit : Xᴴ * X = 1 ∧ X * Xᴴ = 1 := by
    exact reindexPassage_unitary (Equiv.prodComm T LeftCode) (Equiv.refl (LeftCode × T))
      (1 : Matrix (LeftCode × T) (LeftCode × T) ℂ) (by simp) (by simp)
  obtain ⟨uIso,uCoiso,_,_,_,_,uPaid⟩ := A.paid_ownFinePassage Q common periodic hadamard M edge left right finite
  have xPaid := B.paid_oppositeFinePassage Q common periodic hadamard M edge left right
  have uPoint : MatrixPassNatural unitCarrierPassage U qPoint := by
    apply (matrixPassNatural_unitPoint_iff U qPoint).mpr
    intro j
    rw [Finset.sum_eq_single A.numbering.referenceClass]
    · have opened := A.ownFinePassage_copiedPoint B.numbering common periodic hadamard mask maskRead finite j
      change passageBlock U j A.numbering.referenceClass = _ at opened
      rw [show qPoint A.numbering.referenceClass () = 1 by simp [qPoint],one_smul,opened]
      by_cases same : j = A.numbering.referenceClass <;> simp [qPoint,same]
    · intro c _ away
      simp [qPoint,away]
    · simp
  have xPoint := coordinateCodeExchange_pointNatural (Y := T) p
  have unitary := successiveCablePassage_unitary X U xUnit.1 xUnit.2 uIso uCoiso
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have lIso := physicalPinChart_isometry (leftColourEmbedding q q)
  have fIso : Fᴴ * F = 1 := by
    rw [show F = K*B.numbering.fineInclusion from rfl,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Kᴴ,kIso,Matrix.one_mul,B.numbering.fineInclusion_isometry]
  have jIso : Jᴴ * J = 1 := by
    rw [show J = L*B.numbering.classInclusion from rfl,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Lᴴ,lIso,Matrix.one_mul,B.numbering.classInclusion_isometry]
  have eIso : Eᴴ * E = 1 := by
    rw [show E = K*A.numbering.classInclusion from rfl,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Kᴴ,kIso,Matrix.one_mul,A.numbering.classInclusion_isometry]
  have wireL : (1 : Matrix LeftCode LeftCode ℂ) ∈ R.currentCodeMapBank leftSite leftSite zero zero J J :=
    ⟨B.classMean.leftRectangular,B.classMean.scalar⁻¹,inv_ne_zero B.classMean.scalarLive,
      by simpa only [Matrix.mul_one] using B.classMean.leftRectangular_table B.numbering⟩
  have cable := R.currentCodeMapBank_orderedCable jIso eIso fIso X U wireL
    (A.classMean.identity_mem_currentBank A.numbering) xPaid uPaid
  exact ⟨unitary.1,unitary.2,MatrixPassNatural.joint_transparent_point X U p qPoint xPoint uPoint,cable⟩

end SymPlGH.TwoSorted
