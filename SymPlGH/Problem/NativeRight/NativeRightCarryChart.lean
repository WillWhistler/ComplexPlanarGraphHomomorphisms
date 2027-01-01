module

public import SymPlGH.Problem.NativeRight.NativeRightNeutralPowerGram
public import SymPlGH.Problem.Native.NativeGradedRightCarryFusion

/-!
# The original right carry chart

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

local notation "fineRows" => rightPowerConjugateRows (P := P) conj 2
local notation "coarseRows" => rightPowerConjugateRows (P := P) conj (2*half)
local notation "Fine" => FieldReaderClass fineRows
local notation "Coarse" => FieldReaderClass coarseRows
local notation "fineOf" => fieldReaderClass fineRows
local notation "coarseOf" => fieldReaderClass coarseRows
local notation "β" => fieldReaderPhase conj fineRows l
local notation "γ" => fieldReaderPhase conj coarseRows l

/-- Retain exactly the original right colour on the one-site cut. -/
def rightCarryColour (l r : ℕ) : Fin r ↪ (Fin l ⊕ Fin r) :=
  ⟨Sum.inr, Sum.inr_injective⟩

/-- Every right colour is a right carry colour. -/
theorem rightCarryColour_complete (l r : ℕ) (x : Fin l ⊕ Fin r) (typed : shoreSide x = true) :
    x ∈ Set.range (rightCarryColour l r) := by
  rcases x with i | i
  · cases typed
  · exact ⟨i, rfl⟩

/-- Take the coarse label of the fixed original representative
of a fine class. -/
def rightCarryParent (P : Presentation l r) (conj : P.field.K →+* P.field.K) (half : ℕ) :
    FieldReaderClass (rightPowerConjugateRows (P := P) conj 2) → FieldReaderClass (rightPowerConjugateRows (P := P) conj (2*half)) :=
  fun j => fieldReaderClass (rightPowerConjugateRows (P := P) conj (2*half)) (fieldReaderRepresentative (rightPowerConjugateRows (P := P) conj 2) j)

private theorem rightPowerConjugateRow_fineRepresentative
    (fine : FieldReaderClassChart conj fineRows l) (x : Fin r) (y : Fin l) :
    coarseRows x y = β x ^ half * coarseRows (fieldReaderRepresentative fineRows (fineOf x)) y := by
  have power (i : Fin r) : coarseRows i y = (fineRows i y)^half := by
    unfold rightPowerConjugateRows
    rw [pow_mul, map_pow]
  rw [power x, power (fieldReaderRepresentative fineRows (fineOf x)), ← mul_pow]
  exact congrArg (fun p : P.field.K => p ^ half) (fine.row x y)

/-- The right carry parent of the fine colour of `x` is the coarse colour of `x`. -/
theorem rightCarryParent_fineOf (fine : FieldReaderClassChart conj fineRows l) (x : Fin r) :
    rightCarryParent P conj half (fineOf x) = coarseOf x := by
  have live : β x ^ half ≠ 0 := by
    apply pow_ne_zero
    intro zero
    have h := fine.unit x
    rw [zero, zero_mul] at h
    exact zero_ne_one h
  apply Subtype.ext
  exact (projectiveRay_eq_iff P.field.K (coarseRows _) (coarseRows x)).2
    ⟨Units.mk0 (β x ^ half) live, funext fun y => (rightPowerConjugateRow_fineRepresentative (half := half) fine x y).symm⟩

theorem right_carry_transition
    (fine : FieldReaderClassChart conj fineRows l) (coarse : FieldReaderClassChart conj coarseRows l)
    (anchor : Fin l) (live : ∀ x, P.block anchor x ≠ 0) (x : Fin r) :
    γ x = γ (fieldReaderRepresentative fineRows (fineOf x)) * β x ^ half := by
  let rep := fieldReaderRepresentative fineRows (fineOf x)
  have label : coarseOf rep = coarseOf x := rightCarryParent_fineOf (half := half) fine x
  let y := fieldReaderRepresentative coarseRows (coarseOf x)
  have livePower : coarseRows y anchor ≠ 0 :=
    (map_ne_zero conj).mpr (pow_ne_zero _ (live y))
  apply mul_right_cancel₀ livePower
  change γ x * coarseRows y anchor = (γ rep * β x ^ half) * coarseRows y anchor
  rw [← coarse.row x anchor]
  nth_rw 1 [rightPowerConjugateRow_fineRepresentative fine x anchor]
  change β x ^ half * coarseRows rep anchor = _
  rw [coarse.row rep anchor, label]
  ac_rfl

theorem NativeRightCarryChart.fieldClassWidth {V : Fin r → Fin l → P.field.K}
    (chart : FieldReaderClassChart conj V l) (c : FieldReaderClass V) :
    (Finset.univ.filter fun x => fieldReaderClass V x = c).card = chart.width := by
  rw [← fieldReaderClass_representative V c]
  exact chart.size (fieldReaderRepresentative V c)
open NativeRightCarryChart

theorem NativeRightCarryChart.phaseUnit {V : Fin r → Fin l → P.field.K}
    (chart : FieldReaderClassChart conj V l)
    (compatible : ∀ z, embed (conj z) = star (embed z)) (x : Fin r) :
    star (embed (fieldReaderPhase conj V l x)) * embed (fieldReaderPhase conj V l x) = 1 := by
  rw [mul_comm, ← compatible, ← map_mul, chart.unit, map_one]

theorem NativeRightCarryChart.fieldNatLive (embed : P.field.K →+* ℂ) {n : ℕ} (positive : 0 < n) :
    (n : P.field.K) ≠ 0 := by
  apply (map_ne_zero embed).mp
  rw [map_natCast]
  exact Nat.cast_ne_zero.mpr positive.ne'

variable (fine : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj 2) l)
    (coarse : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj (2*half)) l)
    [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj 2))] [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj (2*half)))]

/-- The actual right carry uses the original charged source return
and the neutral square-class projector. Every field phase is
obtained by reading an original source row. -/
def nativeRightCarryChart
    (anchor : Fin l) (live : ∀ x, P.block anchor x ≠ 0)
    (compatible : ∀ z, embed (conj z) = star (embed z)) (mirror : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y)) :
    NativeCarryChart true R (rightCarryColour l r) embed (-((2*half : ℕ) : R.PortCurrent)) Fine Coarse where
  fine := fineOf
  parent := rightCarryParent P conj half
  fineWidth := fine.width
  coarseWidth := coarse.width
  finePositive := fine.width_pos
  coarsePositive := coarse.width_pos
  fineCount := fieldClassWidth fine
  coarseCount c := by
    simp only [rightCarryParent_fineOf fine]
    exact fieldClassWidth coarse c
  finePhase x := β x ^ half
  coarsePhase := γ
  transition j := γ (fieldReaderRepresentative fineRows j)
  phaseRead := right_carry_transition fine coarse anchor live
  fineUnit x := by rw [map_pow, star_pow, ← mul_pow, phaseUnit fine compatible, one_pow]
  coarseUnit := phaseUnit coarse compatible
  transitionUnit j := phaseUnit coarse compatible (fieldReaderRepresentative fineRows j)
  coarseProj := rightPowerGram R (2*half) mirror
  fineProj := neutralRightPowerGram R 2 mirror
  coarseScale := (l : P.field.K) * (coarse.width : P.field.K)
  fineScale := (l : P.field.K)^2 * (fine.width : P.field.K)
  coarseLive := mul_ne_zero (fieldNatLive embed (Nat.zero_lt_of_lt anchor.isLt)) (fieldNatLive embed coarse.width_pos)
  fineLive := mul_ne_zero (pow_ne_zero _ (fieldNatLive embed (Nat.zero_lt_of_lt anchor.isLt)))
    (fieldNatLive embed fine.width_pos)
  coarseRead := by
    have labels : rightCarryParent P conj half ∘ fineOf = coarseOf :=
      funext (rightCarryParent_fineOf fine)
    rw [labels]
    exact rightPowerGram_fullTable embed conj compatible mirror edge left right (2*half) coarse
  fineRead := neutralRightPowerGram_fullTable embed conj compatible mirror edge left right 2 fine

/-- The coarse columns use exactly the right power's original
chosen class labels and phases. -/
theorem nativeRightCarryChart_coarseChart
    (anchor : Fin l) (live : ∀ x, P.block anchor x ≠ 0)
    (compatible : ∀ z, embed (conj z) = star (embed z)) (mirror : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y)) :
    (nativeRightCarryChart fine coarse anchor live compatible mirror edge left right).coarseChart =
      fieldClassInclusion coarse embed := by
  change phasedClassChart (rightCarryParent P conj half ∘ fineOf) coarse.width _ = _
  rw [show rightCarryParent P conj half ∘ fineOf = coarseOf from funext (rightCarryParent_fineOf fine)]
  rfl

end SymPlGH.TwoSorted.FieldReaderCycle
