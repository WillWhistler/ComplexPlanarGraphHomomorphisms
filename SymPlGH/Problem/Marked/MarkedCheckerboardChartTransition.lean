module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCurrentConstruction
public import SymPlGH.Problem.Marked.MarkedNativeFactorGram

/-!
# Sew the two physical lifts at the original matrix cut

Both unnormalized lifts have an exact scalar in the source
field. The two analytic square-root factors in the normalized
transition multiply to the integer colour count.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Kronecker Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I M : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype M]
  {side : Bool} (colour : I ↪ (Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)

local notation "host" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "leftWord" => Fin.append site host
local notation "rightWord" => Fin.append host site
local notation "pins" => physicalChannelNumbering colour
local notation "Colour" => Fin l ⊕ Fin r
local notation "Id" => (1 : Matrix I I ℂ)

/-- An ordered lift followed by the genuine adjoint of the
other lift prints the chart transition on the original cuts. -/
theorem exists_nativeCheckerboardChartTransition
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (J : Matrix (I × I) M ℂ)
    (leftPins : I × (I × I) → Fin (1+2) → Colour)
    (rightPins : (I × I) × I → Fin (2+1) → Colour)
    (L : MarkedRectangularOperator R leftWord host 0 0)
    (B : MarkedRectangularOperator R rightWord host 0 0)
    (a b : P.field.K) (aLive : a ≠ 0) (bLive : b ≠ 0)
    (readL : (L.table.submatrix pins leftPins).map embed =
      embed a • (checkerboardCurrentLeftChart 1 J * (Id ⊗ₖ J)ᴴ))
    (readB : (B.table.submatrix pins rightPins).map embed =
      embed b • (checkerboardCurrentRightChart 1 J * (J ⊗ₖ Id)ᴴ))
    (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x))) :
    let scale : ℂ := Real.sqrt (Fintype.card I : ℝ)
    ∃ T : MarkedRectangularOperator R leftWord rightWord 0 0, ∃ s : P.field.K,
      s ≠ 0 ∧ (T.table.submatrix rightPins leftPins).map embed =
      embed s • ((J ⊗ₖ Id) * checkerboardCurrentOppositePassage scale J * (Id ⊗ₖ J)ᴴ) := by
  let scale : ℂ := Real.sqrt (Fintype.card I : ℝ)
  let s : P.field.K := conjugate b * a / (Fintype.card I : P.field.K)
  let _ : CharZero P.field.K := P.field.charZero
  have qLive : (Fintype.card I : P.field.K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨L.series (B.adjoint mirror),s,div_ne_zero (mul_ne_zero ((map_ne_zero conjugate).mpr bLive) aLive)
    qLive,?_⟩
  have back : ((B.adjoint mirror).table.submatrix rightPins pins).map embed =
      ((B.table.submatrix pins rightPins).map embed)ᴴ := by
    ext p q
    change (B.adjoint mirror).table.map embed (rightPins p) (pins q) = _
    rw [B.table_map_adjoint mirror embed edge left right]
    rfl
  have mass : star scale * scale = (Fintype.card I : ℂ) := by
    rw [show star scale = scale from Complex.conj_ofReal _,← pow_two]
    change (↑(Real.sqrt (Fintype.card I : ℝ)) : ℂ)^2 = _
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have qComplex : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have lScale : checkerboardCurrentLeftChart scale J = scale • checkerboardCurrentLeftChart 1 J := by
    simp only [checkerboardCurrentLeftChart,one_smul]
  have rScale : checkerboardCurrentRightChart scale J = scale • checkerboardCurrentRightChart 1 J := by
    simp only [checkerboardCurrentRightChart,one_smul]
  have normalized : checkerboardCurrentOppositePassage scale J = (Fintype.card I : ℂ) •
      ((checkerboardCurrentRightChart 1 J)ᴴ * checkerboardCurrentLeftChart 1 J) := by
    rw [checkerboardCurrentOppositePassage,lScale,rScale,Matrix.conjTranspose_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,mass]
  have exactScale : embed s * (Fintype.card I : ℂ) = star (embed b) * embed a := by
    rw [show embed s = embed (conjugate b * a / (Fintype.card I : P.field.K)) from rfl,
      map_div₀,map_mul,compatible,map_natCast,div_mul_cancel₀ _ qComplex]
  change _ = embed s • ((J ⊗ₖ Id) * checkerboardCurrentOppositePassage scale J * (Id ⊗ₖ J)ᴴ)
  rw [table_series_submatrix _ _ _ _ _ (physicalChannelNumbering_complete colour complete),
    Matrix.map_mul,back,readB,readL,normalized]
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,exactScale,Matrix.mul_assoc]
  rw [mul_comm (embed a) (star (embed b))]

end SymPlGH.TwoSorted.MarkedRectangularOperator
