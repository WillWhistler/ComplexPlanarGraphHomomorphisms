module

public import SymPlGH.Problem.Masked.MaskedClassCyclicBraids
public import SymPlGH.Problem.Masked.MaskedClassPaidPoints
public import SymPlGH.Problem.Masked.MaskedMixedPaidBraid
public import SymPlGH.Problem.Native.NativePaidRegularSite

/-!
# The native regular code on the original class chart

The mask supplies the distinguished point. The charged class braid
and its neutral restriction give the self braid of the same paid
rectangle. All native generators use the chosen exact extension.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.PlacedMaskedHadamardForm

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding controlEmbedding_complete)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S : Finset (Fin q)} {E : ExactFieldPresentation}

local notation "emb₀" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => emb₀ (P.block a b))
local notation "site" => (fun _ : Fin 1 => true)
local notation "two" => (fun _ : Fin 2 => true)
local notation "pair" => Fin.append site site
local notation "three" => fiveRailWord site site site
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "Code" => Fin (Fintype.card (Fin q) / S.card)

/-- The chosen masked code has its native regular reference on the
original class range with the original paid neutral mask as point. -/
theorem nonempty_paidClassRegularSite
    (A : PlacedMaskedHadamardForm R emb₀ S) (B : PlacedClassSelfPassage R A.numbering)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H) (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, emb₀ (P.block a b ^ (M.period-1)) = star (emb₀ (P.block a b)))
    (left : ∀ m a, emb₀ (P.leftFields.get (M.leftLabel m) a) = star (emb₀ (P.leftFields.get m a)))
    (right : ∀ m b, emb₀ (P.rightFields.get (M.rightLabel m) b) = star (emb₀ (P.rightFields.get m b)))
    (finiteBraid : (ResidueBoundaryGadget.rays R (operatorContour three three)).Finite)
    (finitePair : (ResidueBoundaryGadget.rays R (operatorContour pair pair)).Finite)
    {f : Fin q → P.field.K} (mask : PlacedUnaryField R true 0 (f ∘ rightUnaryIndex))
    (maskRead : ∀ i, emb₀ (f i) = if i ∈ S then 1 else 0)
    (lift : P.field.K →+* E.K) (keep : ∀ z, E.complexEmbedding (lift z) = P.field.complexEmbedding z)
    (conj : E.K →+* E.K) (conjRead : ∀ z, E.complexEmbedding (conj z) = star (E.complexEmbedding z))
    (root : E.K) (rootRead : E.complexEmbedding root = balancedCopyScale S.card) :
    Nonempty (NativePaidRegularSite (R.coefficientExtend lift) true (K * A.numbering.classInclusion)
      A.numbering.referenceClass A.numbering.classSelfPassage) := by
  let C := A.numbering
  let J := K * C.classInclusion
  let V := C.classSelfPassage
  let R₁ := R.coefficientExtend lift
  let M₁ := M.coefficientExtend lift
  let _ : Nonempty Code := ⟨C.referenceClass⟩
  obtain ⟨edge₁,left₁,right₁⟩ := MarkedMirrorPlacement.coefficientExtend_complexRead lift keep M edge left right
  have classIso : Jᴴ * J = 1 := by
    rw [show J = K * C.classInclusion from rfl,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc Kᴴ,physicalPinChart_isometry,Matrix.one_mul,C.classInclusion_isometry]
  have real (a : Fin 1 → Fin q ⊕ Fin q) (b : Code) : star (J a b) = J a b := by
    change star (∑ i, K a i * C.classInclusion i b) = ∑ i, K a i * C.classInclusion i b
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases pin : a = controlEmbedding q q i <;> by_cases same : (C.column i).1 = b <;>
      simp [physicalPinChart,C.classInclusion_apply,pin,same,hadamardClassScale_adjoint]
  let mean := A.classMean.rectangular
  let s := A.classMean.scalar⁻¹
  have sLive : s ≠ 0 := inv_ne_zero A.classMean.scalarLive
  have wire : (1 : Matrix Code Code ℂ) ∈ R₁.currentCodeMapBank site site 0 0 J J := by
    apply currentCodeMapBank_coefficientExtend_read lift keep mean (lift s) ((map_ne_zero lift).mpr sLive)
    rw [keep,Matrix.mul_one,A.classMean.rectangular_table C,show J = K * C.classInclusion from rfl,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have neutral : Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) =
      (0 : Fin 2 → R.PortCurrent) := by funext i; fin_cases i <;> rfl
  have product : (coordinateCopy (C := Code))ᴴ ∈ R₁.currentCodeMapBank pair site 0 0 (orderedProductChart J J) J := by
    rw [← neutral]
    exact class_merge_in_extension lift keep S (Finset.card_pos.mpr ⟨C.anchor.val,C.anchor.property⟩) root rootRead
      s sLive (mean.decoderProduct mean) (A.classMean.table_map_classProduct C)
  have w : two = pair := by funext i; fin_cases i <;> rfl
  let G := B.operator.castWordsAndCurrents w w rfl rfl
  have paid : V ∈ R₁.currentCodeMapBank pair pair 0 0 (orderedProductChart J J) (orderedProductChart J J) := by
    apply currentCodeMapBank_coefficientExtend_read lift keep G (lift B.scalar) ((map_ne_zero lift).mpr B.scalarLive)
    rw [keep,show G.table = B.operator.table from table_castWordsAndCurrents _ _ _ _ _]
    exact B.readback
  obtain ⟨G₁,t,tLive,tRead⟩ := paid
  have laws := C.classSelfPassage_copyAndUnits A.form hadamard A.classSupport B.isometry B.coisometry
  let X : NativeProbeExchange R₁ E.complexEmbedding site site J J :=
    ⟨V,B.isometry,B.coisometry,laws.1,laws.2.2.1,laws.2.2.2.2,G₁,t,tLive,tRead⟩
  have columns := C.paid_class_states_in_extension lift keep (controlEmbedding q q) (fun _ => rfl)
    controlEmbedding_complete mask maskRead root rootRead
  have fixed := C.classSelfPassage_fixesDiagonal A.form hadamard
  have braid := (A.paidClass_cyclicBraids B common periodic hadamard M edge left right finiteBraid finitePair).1
  exact NativePaidRegularSite.nonempty_of_paid X classIso real C.referenceClass wire product columns.1 columns.2
    fixed braid M₁ conj conjRead edge₁ left₁ right₁ (ResidueBoundaryGadget.finite_rays_coefficientExtend lift
        finitePair)

end SymPlGH.TwoSorted.PlacedMaskedHadamardForm

namespace SymPlGH.TwoSorted.Spectator.PlacedTagOneSupportPair

open Matrix SymPlGH.TwoSorted.SelectedUnary SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (pair : PlacedTagOneSupportPair R)

local notation "emb₀" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => emb₀ (P.block a b))
local notation "rightMask" => pair.right.rightSupport
local notation "leftMask" => pair.left.swapShores.rightSupport
local notation "site" => (fun _ : Fin 1 => true)
local notation "rightChart" => physicalPinChart (controlEmbedding q q)
local notation "leftChart" => physicalPinChart (leftColourEmbedding q q)

end SymPlGH.TwoSorted.Spectator.PlacedTagOneSupportPair
