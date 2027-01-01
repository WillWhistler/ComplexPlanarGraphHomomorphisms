module

public import SymPlGH.Problem.Native.NativeSquareClassGram
public import SymPlGH.Problem.Marked.MarkedRightSchurPower
public import SymPlGH.Problem.Field.FieldClassInclusion
public import Mathlib.Data.Nat.Cast.Prod

/-!
# The native negative square-current projector

Read the original square classes, retain their support, and take
positive literal Schur powers. The genuine conjugate changes the
charge and gives the inverse phase at the decoder input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {conj : P.field.K →+* P.field.K}

/-- Phase of the negative square-current line at the original
physical colour. Its class remains the original square class. -/
def inverseSquareClassPhase (conj : P.field.K →+* P.field.K) (halfCharge : ℕ) (y : Fin r) :
    P.field.K :=
  conj (fieldReaderPhase conj (rightSquareRows P) l y ^ halfCharge)

private theorem squareConjugate_involutive (embed : P.field.K →+* ℂ)
    (compatible : ∀ z, embed (conj z) = star (embed z)) (x : P.field.K) :
    conj (conj x) = x := by
  apply embed.injective
  rw [compatible,compatible,star_star]

/-- The embedded inverse-square class phase has modulus one: its product with its conjugate is 1. -/
theorem inverseSquareClassPhase_unit (chart : FieldReaderClassChart conj (rightSquareRows P) l)
    (embed : P.field.K →+* ℂ) (compatible : ∀ z, embed (conj z) = star (embed z))
    (halfCharge : ℕ) (y : Fin r) :
    embed (inverseSquareClassPhase conj halfCharge y) *
      star (embed (inverseSquareClassPhase conj halfCharge y)) = 1 := by
  rw [← compatible,← map_mul,← map_one embed]
  congr 1
  unfold inverseSquareClassPhase
  rw [squareConjugate_involutive embed compatible,map_pow,← mul_pow,mul_comm,
    chart.unit,one_pow]

/-- At charge zero use a positive period to retain the square support. -/
def squareProjectionCopies (period halfCharge : ℕ) : ℕ :=
  if halfCharge = 0 then period else halfCharge

private theorem squareProjectionCopies_pos (period halfCharge : ℕ) (positive : 0 < period) :
    0 < squareProjectionCopies period halfCharge := by
  by_cases zero : halfCharge = 0 <;> simp [squareProjectionCopies,zero,Nat.pos_of_ne_zero,positive]

private theorem squareProjectionCopies_rightCast (R : ResiduePalette P)
    (period halfCharge : ℕ) (rightDivides : R.rightOrder ∣ period) :
    (squareProjectionCopies period halfCharge : ZMod R.rightOrder) = (halfCharge : ZMod R.rightOrder) := by
  have periodZero : (period : ZMod R.rightOrder) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr rightDivides
  by_cases zero : halfCharge = 0 <;> simp [squareProjectionCopies,zero,periodZero]

private theorem squareProjectionCopies_phase (chart : FieldReaderClassChart conj (rightSquareRows P) l)
    (leftPositive : 0 < l) (period halfCharge : ℕ)
    (periodic : ∀ x y, P.block x y ^ period = 1) (y : Fin r) :
    fieldReaderPhase conj (rightSquareRows P) l y ^ squareProjectionCopies period halfCharge =
      fieldReaderPhase conj (rightSquareRows P) l y ^ halfCharge := by
  have squarePeriodic (x : Fin l) (y : Fin r) : (P.block x y ^ 2) ^ period = 1 := by
    rw [pow_right_comm,periodic,one_pow]
  by_cases zero : halfCharge = 0
  · simp only [squareProjectionCopies,zero,ite_true,pow_zero]
    exact squareClassPhase_periodic chart leftPositive period squarePeriodic y
  · simp only [squareProjectionCopies,ite_eq_right zero]

variable [Fintype (FieldReaderClass (rightSquareRows P))]

/-- The negative square projection is a literal marked operator in
the original palette, with a computed nonzero coefficient. The
charge-zero case uses a positive full-period power. -/
theorem exists_native_inverseSquareProjector
    (chart : FieldReaderClassChart conj (rightSquareRows P) l)
    (leftPositive : 0 < l) (period halfCharge : ℕ) (positive : 0 < period)
    (rightDivides : R.rightOrder ∣ period) (periodic : ∀ x y, P.block x y ^ period = 1)
    (embed : P.field.K →+* ℂ) (compatible : ∀ z, embed (conj z) = star (embed z))
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (p : Fin 1 → R.PortCurrent)
    (current : ∀ i, (p i).2 = -((2 * halfCharge : ℕ) : ZMod R.rightOrder)) :
    ∃ W : MarkedRectangularOperator R rightControl rightControl p p, ∃ scale : P.field.K,
      scale = (l : P.field.K) ^ squareProjectionCopies period halfCharge * (chart.width : P.field.K) ∧
      scale ≠ 0 ∧
      let B := classDecoder (fieldReaderClass (rightSquareRows P)) (fun y =>
        (Real.sqrt (chart.width : ℝ) : ℂ)⁻¹ * embed (inverseSquareClassPhase conj halfCharge y))
      Bᴴ * B = 1 ∧
      (W.table.submatrix (controlEmbedding l r) (controlEmbedding l r)).map embed =
        embed scale • (B * Bᴴ) := by
  let _ : CharZero P.field.K := Algebra.charZero_of_charZero ℚ P.field.K
  let copies := squareProjectionCopies period halfCharge
  have copiesPositive : 0 < copies := squareProjectionCopies_pos period halfCharge positive
  have copiesCount : copies - 1 + 1 = copies := Nat.sub_add_cancel copiesPositive
  let H := nativeSquareGram M
  let G := rightLineSchurPower H (copies-1)
  let T := G.conjugate M
  have same (i : Fin 1) : ((-((copies-1+1) • squareGramCurrent R)) i).2 = (p i).2 := by
    change -((copies-1+1) • (squareGramCurrent R i).2) = _
    have two : (squareGramCurrent R i).2 = (2 : ZMod R.rightOrder) := by
      change (-(-(2 : R.PortCurrent))).2 = _
      rw [neg_neg]
      exact Prod.snd_natCast 2
    rw [current i,two,copiesCount,nsmul_eq_mul,squareProjectionCopies_rightCast R period halfCharge rightDivides,
      Nat.cast_mul,mul_comm]
    norm_num
  let W := retagRightLine T same
  let scale := (l : P.field.K) ^ copies * (chart.width : P.field.K)
  have live : scale ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr leftPositive.ne'))
      (Nat.cast_ne_zero.mpr chart.width_pos.ne')
  let phase (y : Fin r) := embed (inverseSquareClassPhase conj halfCharge y)
  let B := classDecoder (fieldReaderClass (rightSquareRows P)) (fun y =>
    (Real.sqrt (chart.width : ℝ) : ℂ)⁻¹ * phase y)
  have unit := inverseSquareClassPhase_unit chart embed compatible halfCharge
  refine ⟨W,scale,rfl,live,fieldClassInclusion_weights_isometry chart phase unit,?_⟩
  have raw (y z : Fin r) :
      W.table (controlEmbedding l r y) (controlEmbedding l r z) =
        conj (fieldReaderGram conj (rightSquareRows P) y z ^ copies) := by
    change T.table (controlEmbedding l r y) (controlEmbedding l r z) = _
    rw [MarkedRectangularOperator.table_conjugate G M conj edge left right,
      Matrix.map_apply,rightLineSchurPower_table,copiesCount]
    have gram := congrArg (fun A : Matrix (Fin r) (Fin r) P.field.K => A y z)
      (nativeSquareGram_table M embed conj compatible edge left right)
    change H.table (controlEmbedding l r y) (controlEmbedding l r z) = _ at gram
    rw [gram]
    rfl
  change (W.table.submatrix (controlEmbedding l r) (controlEmbedding l r)).map embed =
    embed scale • (B * Bᴴ)
  have scalar : embed scale = (l : ℂ) ^ copies * (chart.width : ℂ) := by
    simp only [scale,map_mul,map_pow,map_natCast]
  rw [scalar,← smul_smul]
  ext y z
  rw [Matrix.map_apply, Matrix.submatrix_apply, raw, Matrix.smul_apply,smul_eq_mul,
    normalizedClassDecoder_width_smul_gram (fieldReaderClass (rightSquareRows P))
      phase chart.width chart.width_pos]
  have coefficients : conj (fieldReaderGram conj (rightSquareRows P) y z ^ copies) =
      (l : P.field.K) ^ copies *
        (if fieldReaderClass (rightSquareRows P) y = fieldReaderClass (rightSquareRows P) z then
          inverseSquareClassPhase conj halfCharge y * conj (inverseSquareClassPhase conj halfCharge z)
        else 0) := by
    rw [chart.gram y z]
    by_cases equal : fieldReaderClass (rightSquareRows P) y = fieldReaderClass (rightSquareRows P) z
    · rw [ite_eq_left equal,ite_eq_left equal]
      let beta := fieldReaderPhase conj (rightSquareRows P) l
      have power : conj (((l : P.field.K) * beta y * conj (beta z)) ^ copies) =
          (l : P.field.K) ^ copies * (conj (beta y ^ copies) * beta z ^ copies) := by
        simp only [mul_pow,map_mul,map_pow,map_natCast,squareConjugate_involutive embed compatible]
        ring
      rw [power]
      have readPowered (x : Fin r) : beta x ^ copies = beta x ^ halfCharge :=
        squareProjectionCopies_phase chart leftPositive period halfCharge periodic x
      rw [readPowered y,readPowered z]
      simp only [inverseSquareClassPhase,squareConjugate_involutive embed compatible]
      rfl
    · simp only [ite_eq_right equal,zero_pow copiesPositive.ne',map_zero,mul_zero]
  rw [coefficients,map_mul,map_pow,map_natCast]
  by_cases equal : fieldReaderClass (rightSquareRows P) y = fieldReaderClass (rightSquareRows P) z
  · simp only [ite_eq_left equal,map_mul,compatible,phase]
  · simp only [ite_eq_right equal,map_zero]

end SymPlGH.TwoSorted.FieldReaderCycle
