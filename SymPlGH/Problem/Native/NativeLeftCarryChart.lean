module

public import SymPlGH.Problem.Native.NativeLeftNeutralPowerGram
public import SymPlGH.Problem.Native.NativeGradedRightCarryFusion

/-!
# The original left carry chart

The charged coarse projector is the return of the literal
power bundle. The neutral fine projector comes from the squared
source return and its conjugate. A representative of each fine
class fixes its one transition phase in the same field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH SymPlGH.Envelope CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {conj : P.field.K →+* P.field.K}
  {half : ℕ}

local notation "fineRows" => leftPowerRows P 2
local notation "coarseRows" => leftPowerRows P (2*half)
local notation "Fine" => FieldReaderClass fineRows
local notation "Coarse" => FieldReaderClass coarseRows
local notation "fineOf" => fieldReaderClass fineRows
local notation "coarseOf" => fieldReaderClass coarseRows
local notation "β" => fieldReaderPhase conj fineRows r
local notation "γ" => fieldReaderPhase conj coarseRows r

/-- Retain exactly the original left colour on the one-site cut. -/
def leftCarryColour (l r : ℕ) : Fin l ↪ (Fin l ⊕ Fin r) :=
  ⟨Sum.inl, Sum.inl_injective⟩

/-- Every left-shore colour is in the range of the left carry colour map. -/
theorem leftCarryColour_complete (l r : ℕ) (x : Fin l ⊕ Fin r) (typed : shoreSide x = false) :
    x ∈ Set.range (leftCarryColour l r) := by
  rcases x with i | i
  · exact ⟨i, rfl⟩
  · cases typed

/-- Take the coarse label of the fixed original representative
of a fine class. -/
def leftCarryParent (P : Presentation l r) (half : ℕ) :
    FieldReaderClass (leftPowerRows P 2) → FieldReaderClass (leftPowerRows P (2*half)) :=
  fun j => fieldReaderClass (leftPowerRows P (2*half)) (fieldReaderRepresentative (leftPowerRows P 2) j)

private theorem leftPowerRow_fineRepresentative
    (fine : FieldReaderClassChart conj fineRows r) (x : Fin l) (y : Fin r) :
    coarseRows x y = β x ^ half * coarseRows (fieldReaderRepresentative fineRows (fineOf x)) y := by
  change P.block x y ^ (2 * half) = β x ^ half * P.block _ y ^ (2 * half)
  rw [pow_mul, pow_mul, ← mul_pow]
  exact congrArg (fun p : P.field.K => p ^ half) (fine.row x y)

/-- The carry parent of a fine colour is its coarse colour. -/
theorem leftCarryParent_fineOf (fine : FieldReaderClassChart conj fineRows r) (x : Fin l) :
    leftCarryParent P half (fineOf x) = coarseOf x := by
  have live : β x ^ half ≠ 0 := by
    apply pow_ne_zero
    intro zero
    have h := fine.unit x
    rw [zero, zero_mul] at h
    exact zero_ne_one h
  apply Subtype.ext
  exact (projectiveRay_eq_iff P.field.K (coarseRows _) (coarseRows x)).2
    ⟨Units.mk0 (β x ^ half) live, funext fun y => (leftPowerRow_fineRepresentative (half := half) fine x y).symm⟩

theorem left_carry_transition
    (fine : FieldReaderClassChart conj fineRows r) (coarse : FieldReaderClassChart conj coarseRows r)
    (anchor : Fin r) (live : ∀ x, P.block x anchor ≠ 0) (x : Fin l) :
    γ x = γ (fieldReaderRepresentative fineRows (fineOf x)) * β x ^ half := by
  let rep := fieldReaderRepresentative fineRows (fineOf x)
  have label : coarseOf rep = coarseOf x := leftCarryParent_fineOf (half := half) fine x
  let y := fieldReaderRepresentative coarseRows (coarseOf x)
  have livePower : coarseRows y anchor ≠ 0 := pow_ne_zero _ (live y)
  apply mul_right_cancel₀ livePower
  change γ x * coarseRows y anchor = (γ rep * β x ^ half) * coarseRows y anchor
  rw [← coarse.row x anchor]
  nth_rw 1 [leftPowerRow_fineRepresentative fine x anchor]
  change β x ^ half * coarseRows rep anchor = _
  rw [coarse.row rep anchor, label]
  ac_rfl

theorem NativeLeftCarryChart.fieldClassWidth {V : Fin l → Fin r → P.field.K}
    (chart : FieldReaderClassChart conj V r) (c : FieldReaderClass V) :
    (Finset.univ.filter fun x => fieldReaderClass V x = c).card = chart.width := by
  rw [← fieldReaderClass_representative V c]
  exact chart.size (fieldReaderRepresentative V c)
open NativeLeftCarryChart

theorem NativeLeftCarryChart.phaseUnit {V : Fin l → Fin r → P.field.K}
    (chart : FieldReaderClassChart conj V r)
    (compatible : ∀ z, embed (conj z) = star (embed z)) (x : Fin l) :
    star (embed (fieldReaderPhase conj V r x)) * embed (fieldReaderPhase conj V r x) = 1 := by
  rw [mul_comm, ← compatible, ← map_mul, chart.unit, map_one]

theorem NativeLeftCarryChart.fieldNatLive (embed : P.field.K →+* ℂ) {n : ℕ} (positive : 0 < n) :
    (n : P.field.K) ≠ 0 := by
  apply (map_ne_zero embed).mp
  rw [map_natCast]
  exact Nat.cast_ne_zero.mpr positive.ne'

variable (fine : FieldReaderClassChart conj (leftPowerRows P 2) r)
    (coarse : FieldReaderClassChart conj (leftPowerRows P (2*half)) r)
    [Fintype (FieldReaderClass (leftPowerRows P 2))] [Fintype (FieldReaderClass (leftPowerRows P (2*half)))]

/-- The actual left carry uses the original charged source return
and the neutral square-class projector. Every field phase is
obtained by reading an original source row. -/
def nativeLeftCarryChart
    (anchor : Fin r) (live : ∀ x, P.block x anchor ≠ 0)
    (compatible : ∀ z, embed (conj z) = star (embed z)) (mirror : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y)) :
    NativeCarryChart false R (leftCarryColour l r) embed ((2*half : ℕ) : R.PortCurrent) Fine Coarse where
  fine := fineOf
  parent := leftCarryParent P half
  fineWidth := fine.width
  coarseWidth := coarse.width
  finePositive := fine.width_pos
  coarsePositive := coarse.width_pos
  fineCount := fieldClassWidth fine
  coarseCount c := by
    simp only [leftCarryParent_fineOf fine]
    exact fieldClassWidth coarse c
  finePhase x := β x ^ half
  coarsePhase := γ
  transition j := γ (fieldReaderRepresentative fineRows j)
  phaseRead := left_carry_transition fine coarse anchor live
  fineUnit x := by rw [map_pow, star_pow, ← mul_pow, phaseUnit fine compatible, one_pow]
  coarseUnit := phaseUnit coarse compatible
  transitionUnit j := phaseUnit coarse compatible (fieldReaderRepresentative fineRows j)
  coarseProj := leftPowerGram R (2*half) mirror
  fineProj := neutralLeftPowerGram R 2 mirror
  coarseScale := (r : P.field.K) * (coarse.width : P.field.K)
  fineScale := (r : P.field.K)^2 * (fine.width : P.field.K)
  coarseLive := mul_ne_zero (fieldNatLive embed (Nat.zero_lt_of_lt anchor.isLt)) (fieldNatLive embed coarse.width_pos)
  fineLive := mul_ne_zero (pow_ne_zero _ (fieldNatLive embed (Nat.zero_lt_of_lt anchor.isLt)))
    (fieldNatLive embed fine.width_pos)
  coarseRead := by
    have labels : leftCarryParent P half ∘ fineOf = coarseOf :=
      funext (leftCarryParent_fineOf fine)
    rw [labels]
    exact leftPowerGram_fullTable embed conj compatible mirror edge left right (2*half) coarse
  fineRead := neutralLeftPowerGram_fullTable embed conj compatible mirror edge left right 2 fine

end SymPlGH.TwoSorted.FieldReaderCycle
