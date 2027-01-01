module

public import SymPlGH.Problem.Placed.PlacedFieldDecoderGather
public import SymPlGH.Problem.Field.FieldClassInclusion

/-!
# Reading the placed decoder on its occupied ranges

Both native lines are scalar multiples of occupied projections.
Restrict to isometric class coordinates before reading the join.
The resulting coefficients have a single known prefactor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope
open scoped BigOperators Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent}
  (W : MarkedRectangularOperator R rightControl rightControl p p)
  (Y : MarkedRectangularOperator R rightControl rightControl (-p) (-p))
  (embed : P.field.K →+* ℂ)

variable {J A : Type*}

/-- The physical decoder read in the two chosen input carrier bases. -/
def occupiedFieldDecoder (B : Matrix (Fin r) J ℂ) (D : Matrix (Fin r) A ℂ) :
    Matrix (Fin r) (J × A) ℂ :=
  Matrix.of fun y a => ∑ x : Fin r, ∑ z : Fin r,
    embed ((placedFieldDecoder W Y).table (controlPins y) (Fin.append (controlPins x) (controlPins z))) *
      B x a.1 * D z a.2

variable [Fintype J] [Fintype A] [DecidableEq J]

private theorem projectionTable_apply_basis {B : Matrix (Fin r) J ℂ}
    (isometry : Bᴴ * B = 1) (T : Matrix (Fin r) (Fin r) P.field.K)
    (scalar : ℂ) (h : T.map embed = scalar • (B * Bᴴ)) (y : Fin r) (j : J) :
    (∑ x : Fin r, embed (T y x) * B x j) = scalar * B y j := by
  change (T.map embed * B) y j = _
  rw [h, Matrix.smul_mul, Matrix.mul_assoc, isometry, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]

variable [DecidableEq A] in
/-- The two actual occupied projections disappear on their own
class coordinates. The graph output keeps their pointwise product. -/
theorem occupiedFieldDecoder_apply (B : Matrix (Fin r) J ℂ) (D : Matrix (Fin r) A ℂ)
    (leftIso : Bᴴ * B = 1) (rightIso : Dᴴ * D = 1) (scaleW scaleY : ℂ)
    (leftRead : (W.table.submatrix (controlEmbedding l r) (controlEmbedding l r)).map embed =
      scaleW • (B * Bᴴ))
    (rightRead : (Y.table.submatrix (controlEmbedding l r) (controlEmbedding l r)).map embed =
      scaleY • (D * Dᴴ)) (y : Fin r) (j : J) (a : A) :
    occupiedFieldDecoder W Y embed B D y (j,a) = (scaleW * scaleY) * B y j * D y a := by
  have readW := projectionTable_apply_basis embed leftIso
    (W.table.submatrix (controlEmbedding l r) (controlEmbedding l r)) scaleW leftRead y j
  have readY := projectionTable_apply_basis embed rightIso
    (Y.table.submatrix (controlEmbedding l r) (controlEmbedding l r)) scaleY rightRead y a
  simp only [Matrix.submatrix_apply] at readW readY
  simp only [occupiedFieldDecoder, Matrix.of_apply, placedFieldDecoder_table, map_mul]
  calc
    _ = (∑ x, embed (W.table (controlPins y) (controlPins x)) * B x j) *
        ∑ z, embed (Y.table (controlPins y) (controlPins z)) * D z a := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by
      change (∑ x, embed (W.table (controlEmbedding l r y) (controlEmbedding l r x)) * B x j) *
          (∑ z, embed (Y.table (controlEmbedding l r y) (controlEmbedding l r z)) * D z a) = _
      rw [readW,readY]
      ring

variable {I : Type*} [Fintype I]
  {conj : P.field.K →+* P.field.K} {V : Fin r → I → P.field.K} {mass : ℕ}
  [Fintype (FieldReaderClass V)]

/-- With the literal square projector and the actual charged Gram
as inputs, the physical map restricted to those two ranges reads
the exact neutralized decoder times its normalizing constant. -/
theorem occupiedFieldDecoder_eq_neutralized
    (chart : FieldReaderClassChart conj V mass)
    (compatible : ∀ x, embed (conj x) = star (embed x))
    (squareClass : Fin r → J) (inverseSquarePhase : Fin r → P.field.K) (squareWidth : ℕ)
    (scaleW scaleY : ℂ)
    (squareIso :
      let B := classDecoder squareClass (fun y =>
        (Real.sqrt (squareWidth : ℝ) : ℂ)⁻¹ * embed (inverseSquarePhase y))
      Bᴴ * B = 1)
    (squareRead :
      let B := classDecoder squareClass (fun y =>
        (Real.sqrt (squareWidth : ℝ) : ℂ)⁻¹ * embed (inverseSquarePhase y))
      (W.table.submatrix (controlEmbedding l r) (controlEmbedding l r)).map embed =
        scaleW • (B * Bᴴ))
    (fieldRead :
      (Y.table.submatrix (controlEmbedding l r) (controlEmbedding l r)).map embed =
        scaleY • (fieldReaderGramMatrix conj V).map embed) :
    let B := classDecoder squareClass (fun y =>
      (Real.sqrt (squareWidth : ℝ) : ℂ)⁻¹ * embed (inverseSquarePhase y))
    occupiedFieldDecoder W Y embed B (fieldClassInclusion chart embed) =
      (scaleW * scaleY * ((mass : ℂ) * (chart.width : ℂ)) * (Real.sqrt (squareWidth : ℝ) : ℂ)⁻¹) •
        neutralizedFieldDecoder squareClass (fieldReaderClass V)
          (embed ∘ inverseSquarePhase) (embed ∘ fieldReaderPhase conj V mass)
          (Real.sqrt (chart.width : ℝ) : ℂ) := by
  let B := classDecoder squareClass (fun y =>
    (Real.sqrt (squareWidth : ℝ) : ℂ)⁻¹ * embed (inverseSquarePhase y))
  let N := fieldClassInclusion chart embed
  let scale := scaleY * ((mass : ℂ) * (chart.width : ℂ))
  have read : (Y.table.submatrix (controlEmbedding l r) (controlEmbedding l r)).map embed =
      scale • (N * Nᴴ) := by
    rw [fieldRead,fieldReaderGram_eq_classInclusion_projector chart embed compatible,smul_smul]
  change occupiedFieldDecoder W Y embed B N = _
  ext y p
  rcases p with ⟨j,a⟩
  rw [occupiedFieldDecoder_apply W Y embed B N squareIso (fieldClassInclusion_isometry chart embed compatible)
    scaleW scale squareRead read]
  by_cases hs : squareClass y = j <;> by_cases hf : fieldReaderClass V y = a
  all_goals simp only [B,N,fieldClassInclusion,neutralizedFieldDecoder, classDecoder,Prod.mk.injEq,
    Matrix.smul_apply,smul_eq_mul,hs,hf,false_and,and_false,ite_true,ite_false,
    zero_mul,mul_zero,Function.comp_apply,scale]
  ring

end SymPlGH.TwoSorted.FieldReaderCycle
