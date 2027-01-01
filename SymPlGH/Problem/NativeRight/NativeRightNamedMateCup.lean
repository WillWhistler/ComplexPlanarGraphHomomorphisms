module

public import SymPlGH.Problem.NativeRight.NativeRightEntranceClassCoupons
public import SymPlGH.Problem.NativeRight.NativeRightTailMateLabel
public import SymPlGH.Problem.NativeRight.NativeRightTailSplitRectangle

/-!
# The occupied cup at the original right carry and its named return

The return has the conjugate class phases of the original one-site
cut. Both named cuts have the carry gauge, so the genuine cup
has one additional inverse class width in its field payment.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.RightCarryLabel
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativePacketCut
open scoped Matrix Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {V : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.RightEntranceCarriers V period phasePeriod)

local notation "K" => D.presentation.field.K
local notation "read" => D.presentation.field.complexEmbedding
local notation "pal" => D.residuePalette
local notation "H" => physicalPinChart (singleHostNumbering (rightCarryColour q q))
local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) V.conjugate 2
local notation "Fine" => FieldReaderClass fineRows
local notation "phase" => fieldReaderPhase V.conjugate fineRows q

variable (a : RightCarryLabel period phasePeriod)

local notation "A" => C.cut a.power
local notation "B" => C.cut a.mate.power

include C in
private theorem mate_phase (x : Fin q) :
    (read (phase x)) ^ a.mate.power.val = star ((read (phase x)) ^ a.power.val) := by
  let z := read (phase x)
  let pair : Adjacent period phasePeriod := ⟨(a.mate,a),rfl⟩
  have zero : (joined pair).power.val = 0 := by
    change ((period-a.power.val)%period+a.power.val)%period = 0
    rw [Nat.mod_add_mod,Nat.sub_add_cancel a.power.isLt.le,Nat.mod_self]
  have inverse := (RightCarryLabel.joined_phase z (C.finePhase_pow_period x) pair).symm
  rw [zero,pow_zero] at inverse
  have unit : star z * z = 1 := by
    change star (read (phase x)) * read (phase x) = 1
    rw [← V.compatible,← map_mul,mul_comm,C.fine.unit,map_one]
  have live : z ≠ 0 := by
    intro absent
    rw [absent,mul_zero] at unit
    exact zero_ne_one unit
  have conjugateInverse : star (z^a.power.val) * z^a.power.val = 1 := by
    rw [star_pow,← mul_pow,unit,one_pow]
  exact mul_right_cancel₀ (pow_ne_zero _ live) (inverse.trans conjugateInverse.symm)

/-- The named return has the genuine dual's chart on the same
physical fine-colour inlet, with no coordinate permutation. -/
theorem cutAtMate_chart : (B).chart = (A).dual.chart := by
  let J (k : Fin period) := phasedClassChart (fieldReaderClass fineRows) C.fine.width
    (fun x => read (phase x) ^ k.val)
  have pinReal : (H).map (starRingEnd ℂ) = (H : Matrix (Fin 1 → Fin q ⊕ Fin q) (Fin q) ℂ) := by
    ext x j
    simp only [physicalPinChart,Matrix.map_apply,Matrix.of_apply,starRingEnd_apply]
    split <;> simp
  have named : J a.mate.power = (J a.power).map (starRingEnd ℂ) := by
    ext x f
    simp only [J, phasedClassChart,Matrix.map_apply,Matrix.of_apply,starRingEnd_apply]
    split
    · rw [mate_phase C a x,star_mul,star_inv₀,balancedCopyScale_star]
      exact mul_comm _ _
    · rw [star_zero]
  ext x f
  have rev : x ∘ Fin.rev = x := funext fun i => congrArg x (Subsingleton.elim _ _)
  change (B).chart x f = star ((A).chart (x ∘ Fin.rev) f)
  rw [rev,cut_chart,cut_chart]
  change (H * J a.mate.power) x f = ((H * J a.power).map (starRingEnd ℂ)) x f
  rw [Matrix.map_mul,pinReal,← named]

include C in
/-- The true signed dual and printed return use the same
current before the original field is attached. -/
theorem cutAtMate_current :
    (fun _ : Fin 1 => -((2 * a.mate.power.val : ℕ) : (pal).PortCurrent)) =
      (fun _ : Fin 1 => -(-((2 * a.power.val : ℕ) : (pal).PortCurrent))) :=
  funext fun _ => congrArg Neg.neg (mate_currents (R := pal) C.leftDivides C.rightDivides a)

def fineWidthUnit : Kˣ :=
  Units.mk0 (C.fine.width : K)
    ((map_ne_zero read).mp (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr C.fine.width_pos.ne'))

theorem same_cup_multiplier :
    (empty pal read).multiplier ((A).tensor B) ((A).projectorScale / fineWidthUnit C) =
      (empty pal read).multiplier ((A).tensor (A).dual) (A).projectorScale := by
  change (read ((↑((A).projectorScale / fineWidthUnit C)) : K)) *
    ((((A).gauge * (B).gauge) / 1 : ℂˣ) : ℂ) =
    read ((A).projectorScale : K) * ((((A).gauge * (A).gauge⁻¹) / 1 : ℂˣ) : ℂ)
  have scales : (((A).gauge * (B).gauge : ℂˣ) : ℂ) = (C.fine.width : ℂ) := by
    change balancedCopyScale C.fine.width * balancedCopyScale C.fine.width = (C.fine.width : ℂ)
    exact balancedCopyScale_sq _
  have width : read (fineWidthUnit C : K) = (C.fine.width : ℂ) := map_natCast read _
  rw [show (A).gauge * (A).gauge⁻¹ = 1 from mul_inv_cancel _,div_one,div_one,
    Units.val_div_eq_div_val,map_div₀,width,scales,Units.val_one,mul_one]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr C.fine.width_pos.ne')

/-- Place the genuine bend of the original projector on the
two named cuts, with its exact field payment in the carry gauges. -/
def paidNamedRightCup :
    (empty pal read).PaidMap ((A).tensor B)
      (Matrix.of fun (j,k) (_ : Unit) => (1 : Matrix Fine Fine ℂ) j k) := by
  let out := congrArg (Fin.append (fun _ : Fin 1 => -((2 * a.power.val : ℕ) : (pal).PortCurrent)))
    (C.cutAtMate_current a).symm
  refine ⟨(A).projectedCup.placed.castWordsAndCurrents rfl rfl rfl out,
    (A).projectorScale / fineWidthUnit C,?_⟩
  have same : ((A).projectedCup.placed.castWordsAndCurrents rfl rfl rfl out).table = (A).projectedCup.placed.table := by
    ext x y
    exact congrFun (congrFun (table_castWordsAndCurrents _ _ _ _ _) x) y
  rw [same,(A).projectedCup.read,same_cup_multiplier]
  change _ =
    (empty pal read).multiplier ((A).tensor (A).dual) (A).projectorScale •
      ((orderedProductChart (A).chart (B).chart * _) * (empty pal read).chartᴴ)
  rw [cutAtMate_chart,projectedCup_scale]
  rfl

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
