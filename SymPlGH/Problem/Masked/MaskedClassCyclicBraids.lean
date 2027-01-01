module

public import SymPlGH.Problem.Masked.MaskedClassPaidBraid

/-!
# The masked class braid at all carrier grades

Transport the charge-one half-braid through the normalized source.
The copied diagonal adds charges on either shore. Restricting the
neutral half-braid to the original class projection gives the self braid.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "read" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "site" => (fun _ : Fin 1 => true)
local notation "pair" => Fin.append site site
local notation "three" => fiveRailWord site site site

/-- The support coefficient of the powered passage at grade zero
is precisely the Gram coefficient of the original neutral passage. -/
theorem MaskedHadamardClassNumbering.carrierPowerPassage_zero_eq_neutral
    (C : MaskedHadamardClassNumbering H S) : carrierPowerPassage C.chargedPassage 0 = C.neutralPassage := by
  ext ⟨a,j⟩ ⟨i,b⟩
  let M := C.compressedBalancedMap a b
  change supportedCarrierPower Mᵀ 0 j i = (M * Mᴴ) i j
  rw [supportedCarrierPower_zero]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- The actual self-passage and the powered original rectangles
obey the braid through both shores at every cyclic grade. -/
theorem PlacedMaskedHadamardForm.paidClass_cyclicBraids (A : PlacedMaskedHadamardForm R read S)
    (B : PlacedClassSelfPassage R A.numbering)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H) (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, read (P.block a b ^ (M.period-1)) = star (read (P.block a b)))
    (left : ∀ m a, read (P.leftFields.get (M.leftLabel m) a) = star (read (P.leftFields.get m a)))
    (right : ∀ m b, read (P.rightFields.get (M.rightLabel m) b) = star (read (P.rightFields.get m b)))
    (finiteBraid : (ResidueBoundaryGadget.rays R (operatorContour three three)).Finite)
    (finiteSupport : (ResidueBoundaryGadget.rays R (operatorContour pair pair)).Finite) :
    let V := A.numbering.classSelfPassage
    let T := A.numbering.chargedPassage
    let L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H) T
    ProbeHalfBraid V V V ∧
    (∀ n : ℕ, ProbeHalfBraid V (carrierPowerPassage T n) (carrierPowerPassage T n)) ∧
    (∀ n : ℕ, ProbeHalfBraid V (carrierPowerPassage L n) (carrierPowerPassage L n)) := by
  intro V T L
  let C := A.numbering
  let J := C.classInclusion
  let U := MaskedDoubleHadamardForm.normalizedSource H
  let _ : Nonempty (Fin q) := ⟨C.anchor.val⟩
  have start := A.paidClass_chargedHalfBraid B common periodic hadamard M edge left right finiteBraid
  have source := normalizedHadamard_unitary H hadamard
  have other : ProbeHalfBraid V L L := start.transportCarrier U source.1 source.2
  have own := A.chargedCarrierSupport_of_finiteRays common periodic hadamard M edge left right finiteSupport
  have opposite := A.form.chargedSourceTransport_support hadamard
  have seam := A.chargedCycle_source_and_period common periodic hadamard M edge left right finiteSupport
  have cycles (n : ℕ) : ProbeHalfBraid V (carrierPowerPassage T n) (carrierPowerPassage T n) :=
    start.cyclic_carrier_powers own.1 own.1 own.2 own.2 R.leftOrder R.leftPositive seam.2.1 seam.2.1 n
  have otherCycles (n : ℕ) : ProbeHalfBraid V (carrierPowerPassage L n) (carrierPowerPassage L n) :=
    other.cyclic_carrier_powers opposite.1 opposite.1 opposite.2 opposite.2 R.leftOrder R.leftPositive seam.2.2 seam.2.2 n
  have neutral : ProbeHalfBraid V C.neutralPassage C.neutralPassage := by
    have atZero := cycles 0
    change ProbeHalfBraid V (carrierPowerPassage C.chargedPassage 0)
      (carrierPowerPassage C.chargedPassage 0) at atZero
    simpa only [C.carrierPowerPassage_zero_eq_neutral] using atZero
  have restricted : V = restrictProbePassage J C.neutralPassage := by
    change restrictBetweenCurrentCharts J J C.neutralPassage = _
    rw [restrictBetweenCurrentCharts,restrictProbePassage_eq_compression,Matrix.mul_assoc]
  have slide := restrictProbePassage_block_slide_of_isometry J C.classInclusion_isometry C.neutralPassage
    (C.neutralPassage_unitary A.form hadamard A.classSupport).1 (restricted ▸ B.isometry)
  have self := neutral.restrict J C.classInclusion_isometry slide slide
  rw [← restricted] at self
  exact ⟨self,cycles,otherCycles⟩

end SymPlGH.TwoSorted
