module

public import SymPlGH.Evaluation.Odd.Structure.FineFamily
public import SymPlGH.Evaluation.Odd.Structure.MixedBraid

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages of the outer codes through the charge letters (Section 15)

Theorem 15.11 (the charged passage `P` of `O_R` through `V_(R,-1)`,
its powers through every charge object, the passages of `O_R` through the left carriers transported by
`U`, and the same for `O_L`), with the charge objects `V_(s,u)` and Lemma 13.19 (a
carrier passed by the codes).

At a fine palette of a support pair (`SupportFinePalette`) with the class charts `CR` of `H` on `S`
and `CL` of `Hᵀ` on `T`, every power of the four charged passages is a member of the code-map bank,
with the code line of `O_R` (resp. `O_L`) on a right (resp. left) strand of current zero read by its
class chart, and the charge letter on a strand read by its colours. The grades and the currents of
the letters are:

* `P_R^n`, the passage of `O_R` through the right letter of current `-n`;
* `P_L^n = (U P_R U^*)^n`, the passage of `O_R` through the left letter of current `n`;
* `Q_L^n`, the passage of `O_L` through the left letter of current `-n`;
* `Q_R^n = (Uᵀ Q_L Uᵀ^*)^n`, the passage of `O_L` through the right letter of current `n`.

So the right carrier at grade `n` of `OddSupportPair.outerCarriers_of_cyclic` (`P_R^n` and
`Q_R^((N-1) n)`) is read on the right letter of current `-n`, and the left carrier at grade `n`
(`P_L^n` and `Q_L^((N-1) n)`) on the left letter of current `n`.

* `SupportFinePalette.chargeCarrierPassages`: the four bank memberships at every grade.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "L" => physicalPinChart (leftColourEmbedding q q)

private theorem swapChart_right : swapPacketChart K = L :=
  swapPacketChart_host (⟨Sum.inr, Sum.inr_injective⟩ : Fin q ↪ Fin q ⊕ Fin q)

private theorem swapChart_left : swapPacketChart L = K :=
  swapPacketChart_host (⟨Sum.inl, Sum.inl_injective⟩ : Fin q ↪ Fin q ⊕ Fin q)

private theorem swapChart_mul {n : ℕ} {D X : Type} [Fintype D]
    (J : Matrix (Fin n → Fin q ⊕ Fin q) D ℂ) (F : Matrix D X ℂ) :
    swapPacketChart (J * F) = swapPacketChart J * F := by
  unfold swapPacketChart
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id]

/-- A carrier passage placed on the transposed palette is a bank member of the palette, with both
shores and both charts exchanged and the currents swapped. -/
theorem mem_currentCodeMapBank_of_transposeCarrierRead {D X : Type} [Fintype D] [Fintype X]
    {side : Bool} {Jt : Matrix (Fin 1 → Fin q ⊕ Fin q) D ℂ} {Kt : Matrix (Fin 1 → Fin q ⊕ Fin q) X ℂ}
    {c : R.transpose.PortCurrent} {T : Matrix (X × D) (D × X) ℂ}
    (raw : PlacedCarrierRead (R := R.transpose) (code := rightSite) (g := 0) (side := side)
      P.transpose.field.complexEmbedding Jt Kt c T) :
    T ∈ R.currentCodeMapBank (Fin.append leftSite (fun _ : Fin 1 => !side))
      (Fin.append (fun _ : Fin 1 => !side) leftSite)
      (Fin.append (0 : Fin 1 → R.PortCurrent) (fun _ : Fin 1 => (c.swap : R.PortCurrent)))
      (Fin.append (fun _ : Fin 1 => (c.swap : R.PortCurrent)) (0 : Fin 1 → R.PortCurrent))
      (orderedProductChart (swapPacketChart Jt) (swapPacketChart Kt))
      (orderedProductChart (swapPacketChart Kt) (swapPacketChart Jt)) := by
  have inputs : Bool.not ∘ Fin.append rightSite (fun _ : Fin 1 => side) =
      Fin.append leftSite (fun _ : Fin 1 => !side) := by
    funext i
    fin_cases i <;> rfl
  have outputs : Bool.not ∘ Fin.append (fun _ : Fin 1 => side) rightSite =
      Fin.append (fun _ : Fin 1 => !side) leftSite := by
    funext i
    fin_cases i <;> rfl
  have entry : Prod.swap ∘ Fin.append (0 : Fin 1 → R.transpose.PortCurrent) (fun _ : Fin 1 => c) =
      Fin.append (0 : Fin 1 → R.PortCurrent) (fun _ : Fin 1 => (c.swap : R.PortCurrent)) := by
    funext i
    fin_cases i <;> rfl
  have exit : Prod.swap ∘ Fin.append (fun _ : Fin 1 => c) (0 : Fin 1 → R.transpose.PortCurrent) =
      Fin.append (fun _ : Fin 1 => (c.swap : R.PortCurrent)) (0 : Fin 1 → R.PortCurrent) := by
    funext i
    fin_cases i <;> rfl
  let G := raw.placed.swapShores.castWordsAndCurrents inputs outputs entry exit
  refine ⟨G, raw.scale, raw.live, ?_⟩
  have key : G.table = raw.placed.swapShores.table := table_castWordsAndCurrents _ _ _ _ _
  have table := raw.placed.table_map_swapShores (embed := P.transpose.field.complexEmbedding)
  rw [raw.read, swapPacketChart_sandwich] at table
  simp only [swapPacketChart_product] at table
  exact (congrArg (fun t => Matrix.map t P.field.complexEmbedding) key).trans table

local notation "H₀" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))

set_option maxHeartbeats 3000000 in
/-- **(Section 15) at every grade, as bank members** (placements form). Given the two actual masks
and both class charts, the four charged passages at grade `n` are members of the code-map bank on the
code strand of current zero and the charge letter at the current of its grade. -/
theorem chargeCarrierPassages_of_placements
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H₀) (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, P.field.complexEmbedding (P.block a b ^ (M.period - 1)) =
      star (P.field.complexEmbedding (P.block a b)))
    (left : ∀ i a, P.field.complexEmbedding (P.leftFields.get (M.leftLabel i) a) =
      star (P.field.complexEmbedding (P.leftFields.get i a)))
    (right : ∀ i b, P.field.complexEmbedding (P.rightFields.get (M.rightLabel i) b) =
      star (P.field.complexEmbedding (P.rightFields.get i b)))
    (finite : ∀ {n : ℕ} (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite)
    {S T : Finset (Fin q)} (sLive : S.Nonempty) (tLive : T.Nonempty)
    {maskR maskL : Fin q → P.field.K}
    (placedMaskR : PlacedUnaryField R true 0 (maskR ∘ rightUnaryIndex))
    (readMaskR : ∀ a, P.field.complexEmbedding (maskR a) = if a ∈ S then 1 else 0)
    (placedMaskL : PlacedUnaryField R false 0 (maskL ∘ leftUnaryIndex))
    (readMaskL : ∀ a, P.field.complexEmbedding (maskL a) = if a ∈ T then 1 else 0)
    {H : Matrix (Fin q) (Fin q) ℂ} (core : H₀ = H)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) (n : ℕ) :
    let P_R := CR.chargedPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H) P_R
    let Q_L := CL.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource Hᵀ) Q_L
    let J := K * CR.classInclusion
    let W := L * CL.classInclusion
    let down : R.PortCurrent := PlacedMaskedHadamardForm.rightCyclicCharge R n
    let up : R.PortCurrent := PlacedMaskedHadamardForm.leftCyclicCharge R n
    let leftDown : R.PortCurrent := (PlacedMaskedHadamardForm.rightCyclicCharge R.transpose n).swap
    let rightUp : R.PortCurrent := (PlacedMaskedHadamardForm.leftCyclicCharge R.transpose n).swap
    carrierPowerPassage P_R n ∈ R.currentCodeMapBank (Fin.append rightSite rightSite)
      (Fin.append rightSite rightSite) (Fin.append 0 (fun _ : Fin 1 => down)) (Fin.append (fun _ : Fin 1 => down) 0)
      (orderedProductChart J K) (orderedProductChart K J) ∧
    carrierPowerPassage P_L n ∈ R.currentCodeMapBank (Fin.append rightSite leftSite)
      (Fin.append leftSite rightSite) (Fin.append 0 (fun _ : Fin 1 => up)) (Fin.append (fun _ : Fin 1 => up) 0)
      (orderedProductChart J L) (orderedProductChart L J) ∧
    carrierPowerPassage Q_L n ∈ R.currentCodeMapBank (Fin.append leftSite leftSite)
      (Fin.append leftSite leftSite) (Fin.append 0 (fun _ : Fin 1 => leftDown)) (Fin.append (fun _ : Fin 1 => leftDown) 0)
      (orderedProductChart W L) (orderedProductChart L W) ∧
    carrierPowerPassage Q_R n ∈ R.currentCodeMapBank (Fin.append leftSite rightSite)
      (Fin.append rightSite leftSite) (Fin.append 0 (fun _ : Fin 1 => rightUp)) (Fin.append (fun _ : Fin 1 => rightUp) 0)
      (orderedProductChart W K) (orderedProductChart K W) := by
  subst core
  intro P_R P_L Q_L Q_R J W down up leftDown rightUp
  have periodicT : ∀ a b, P.transpose.block a b ^ R.transpose.leftOrder = 1 := by
    intro a b
    change P.block b a ^ R.rightOrder = 1
    rw [common]
    exact periodic b a
  have embedTorsion (a b : Fin q) : P.field.complexEmbedding (P.block a b) ^ R.leftOrder = 1 := by
    rw [← map_pow, periodic, map_one]
  have finiteT {k : ℕ} (word : Fin k → Bool) : (ResidueBoundaryGadget.rays R.transpose word).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose R (fun i => !word i) word
      (fun i => (Bool.not_not (word i)).symm) (finite _)
  have commonT : R.transpose.rightOrder = R.transpose.leftOrder := common.symm
  have embedTorsionT (a b : Fin q) :
      P.transpose.field.complexEmbedding (P.transpose.block a b) ^ R.transpose.leftOrder = 1 := by
    rw [← map_pow, periodicT, map_one]
  let maskT := placedMaskL.swapShores
  obtain ⟨A₀⟩ := nonempty_placedMaskedHadamardForm (R := R) P.field.complexEmbedding embedTorsion hadamard
    common maskR placedMaskR S sLive readMaskR (finite _) (finite _)
  obtain ⟨B₀⟩ := nonempty_placedMaskedHadamardForm (R := R.transpose) P.transpose.field.complexEmbedding
    embedTorsionT hadamard.transpose commonT maskL maskT T tLive readMaskL (finiteT _) (finiteT _)
  let A : PlacedMaskedHadamardForm R P.field.complexEmbedding S :=
    ⟨CR, FR, A₀.classMean, A₀.classSupport, A₀.charged⟩
  let B : PlacedMaskedHadamardForm R.transpose P.transpose.field.complexEmbedding T :=
    ⟨CL, FL, B₀.classMean, B₀.classSupport, B₀.charged⟩
  have edgeT (a b : Fin q) : P.transpose.field.complexEmbedding
      (P.transpose.block a b ^ (M.swapShores.period - 1)) =
      star (P.transpose.field.complexEmbedding (P.transpose.block a b)) := edge b a
  obtain ⟨⟨aR⟩, ⟨aL⟩⟩ := A.nonempty_cyclicClassCarriers common periodic hadamard M edge left right
    (finite _) n
  obtain ⟨⟨bL⟩, ⟨bR⟩⟩ := B.nonempty_cyclicClassCarriers commonT periodicT hadamard.transpose M.swapShores
    edgeT right left (finiteT _) n
  refine ⟨⟨aR.placed, aR.scale, aR.live, aR.read⟩, ⟨aL.placed, aL.scale, aL.live, aL.read⟩, ?_, ?_⟩
  · have h := mem_currentCodeMapBank_of_transposeCarrierRead bL
    rwa [swapChart_mul, swapChart_right] at h
  · have h := mem_currentCodeMapBank_of_transposeCarrierRead bR
    rwa [swapChart_mul, swapChart_right, swapChart_left] at h

/-- **(Section 15) at every grade, as bank members**, at the fine palette of a support pair: the
four charged passages of its class charts at grade `n` (see `chargeCarrierPassages_of_placements`). -/
theorem SupportFinePalette.chargeCarrierPassages {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) (n : ℕ) :
    let P_R := CR.chargedPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H) P_R
    let Q_L := CL.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource Hᵀ) Q_L
    let J := physicalPinChart (controlEmbedding q q) * CR.classInclusion
    let W := physicalPinChart (leftColourEmbedding q q) * CL.classInclusion
    let down : X.palette.PortCurrent := PlacedMaskedHadamardForm.rightCyclicCharge X.palette n
    let up : X.palette.PortCurrent := PlacedMaskedHadamardForm.leftCyclicCharge X.palette n
    let leftDown : X.palette.PortCurrent :=
      (PlacedMaskedHadamardForm.rightCyclicCharge X.palette.transpose n).swap
    let rightUp : X.palette.PortCurrent :=
      (PlacedMaskedHadamardForm.leftCyclicCharge X.palette.transpose n).swap
    carrierPowerPassage P_R n ∈ X.palette.currentCodeMapBank (Fin.append rightSite rightSite)
      (Fin.append rightSite rightSite) (Fin.append 0 (fun _ : Fin 1 => down)) (Fin.append (fun _ : Fin 1 => down) 0)
      (orderedProductChart J K) (orderedProductChart K J) ∧
    carrierPowerPassage P_L n ∈ X.palette.currentCodeMapBank (Fin.append rightSite leftSite)
      (Fin.append leftSite rightSite) (Fin.append 0 (fun _ : Fin 1 => up)) (Fin.append (fun _ : Fin 1 => up) 0)
      (orderedProductChart J L) (orderedProductChart L J) ∧
    carrierPowerPassage Q_L n ∈ X.palette.currentCodeMapBank (Fin.append leftSite leftSite)
      (Fin.append leftSite leftSite) (Fin.append 0 (fun _ : Fin 1 => leftDown)) (Fin.append (fun _ : Fin 1 => leftDown) 0)
      (orderedProductChart W L) (orderedProductChart L W) ∧
    carrierPowerPassage Q_R n ∈ X.palette.currentCodeMapBank (Fin.append leftSite rightSite)
      (Fin.append rightSite leftSite) (Fin.append 0 (fun _ : Fin 1 => rightUp)) (Fin.append (fun _ : Fin 1 => rightUp) 0)
      (orderedProductChart W K) (orderedProductChart K W) :=
  chargeCarrierPassages_of_placements X.common X.periodic X.hadamard X.mirror X.edge X.left X.right
    X.finite X.sLive X.tLive X.placedMaskR X.readMaskR X.placedMaskL X.readMaskL X.core CR FR CL FL n

end SymPlGH.TwoSorted
