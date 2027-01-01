module

public import SymPlGH.Core.CyclicCarrierProbeCopy
public import SymPlGH.Problem.Masked.MaskedClassPaidBraid
public import SymPlGH.Problem.Masked.MaskedCommonCarrierPoint
public import SymPlGH.Problem.Placed.PlacedCyclicClassCarriers
public import SymPlGH.Problem.Placed.PlacedMixedClassExchange
public import SymPlGH.Problem.Placed.PlacedTagOneClassRefinement

/-!
# The mixed braid of the two original masked class codes

The original right charge-one and left reverse-grade passages use the
same charged right host. The supported source vector supplies one
transparent point for both probes. The five-rail return then gives the
half-braid with their actual literal exchange.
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
      (Fin.append neutral charged) (Fin.append charged neutral) (orderedProductChart J K)
          (orderedProductChart K J) := by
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

section ClassBank

variable {E : ExactFieldPresentation} (lift : P.field.K →+* E.K)
  (keep : ∀ z, E.complexEmbedding (lift z) = P.field.complexEmbedding z)
  {D : Type} [Fintype D] [DecidableEq D] {site : Fin 1 → Bool}
  {J : Matrix (Fin 1 → Fin q ⊕ Fin q) D ℂ}

include keep in
/-- The paid class merge reads coordinate COPY with the fixed class-length payment. -/
theorem class_merge_in_extension
    (S : Finset (Fin q)) (positive : 0 < S.card)
    (b : E.K) (root : E.complexEmbedding b = balancedCopyScale S.card)
    (s : P.field.K) (sLive : s ≠ 0)
    (G : MarkedRectangularOperator R (Fin.append site site) site (Fin.append neutral neutral) neutral)
    (table : G.table.map read = (read s ^ 2 * hadamardClassScale S) •
      (J * (coordinateCopy (C := D))ᴴ * (orderedProductChart J J)ᴴ)) :
    (coordinateCopy (C := D))ᴴ ∈ (R.coefficientExtend lift).currentCodeMapBank (Fin.append site site) site
      (Fin.append neutral neutral) neutral (orderedProductChart J J) J := by
  have bLive : b ≠ 0 := (map_ne_zero E.complexEmbedding).mp
    (root ▸ balancedCopyScale_ne_zero S.card positive)
  have invRead : E.complexEmbedding b⁻¹ = hadamardClassScale S := by
    rw [map_inv₀, root, hadamardClassScale, Fintype.card_coe, Complex.ofReal_inv]
  have live : lift s ^ 2 * b⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero lift).mpr sLive)) (inv_ne_zero bLive)
  refine currentCodeMapBank_coefficientExtend_read lift keep G (lift s ^ 2 * b⁻¹) live ?_
  rwa [map_mul, map_pow, keep, invRead]

end ClassBank

namespace Spectator.PlacedTagOneSupportPair

open SymPlGH.TwoSorted.SelectedUnary

variable (pair : PlacedTagOneSupportPair R)

local notation "S₀" => pair.right.rightSupport
local notation "T₀" => pair.left.swapShores.rightSupport
local notation "N" => R.leftOrder
local notation "RR" => Fin (Fintype.card (Fin q) / (Finset.card S₀))
local notation "LL" => Fin (Fintype.card (Fin q) / (Finset.card T₀))
local notation "two" => Fin.append rightSite rightSite
local notation "three" => fiveRailWord rightSite leftSite rightSite

end Spectator.PlacedTagOneSupportPair

end SymPlGH.TwoSorted
