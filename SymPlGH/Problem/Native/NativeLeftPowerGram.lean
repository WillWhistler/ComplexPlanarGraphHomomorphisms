module

public import SymPlGH.Problem.Native.NativeLeftSquareChart
public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.Marked.MarkedTypedCutRead

/-!
# The actual left range of a power of the source

The return of the bundle of original edges has the positive
source current. Finite raw type calibrates the powered row
classes on the same site, and its projection reads their
normalized phase chart with an integer field multiplier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "leftSite" => one[false]
local notation "leftPins" => leftColourEmbedding l r
local notation "rightPins" => controlEmbedding l r

/-- Source rows with their literal original positive exponent. -/
def leftPowerRows (P : Presentation l r) (copies : ℕ) (x : Fin l) (y : Fin r) : P.field.K :=
  P.block x y ^ copies

private def rightPowerRows (P : Presentation l r) (copies : ℕ) (y : Fin r) (x : Fin l) : P.field.K :=
  P.block x y ^ copies

/-- The matrix of the actual ordered source bundle in the original
colour numbers. -/
def leftPowerSourceMatrix (embed : P.field.K →+* ℂ) (copies : ℕ) : Matrix (Fin l) (Fin r) ℂ :=
  Matrix.of fun x y => embed (leftPowerRows P copies x y)

/-- The embedded table of the turned source bundle is the left pin chart times the left power
    source matrix times the adjoint of the right pin chart. -/
theorem table_map_markedSourceTurnBundle (embed : P.field.K →+* ℂ) (copies : ℕ) :
    (markedSourceTurnBundle R copies).table.map embed =
      physicalPinChart leftPins * leftPowerSourceMatrix embed copies * (physicalPinChart rightPins)ᴴ := by
  have each : ((markedSourceTurnBundle R copies).table.submatrix leftPins rightPins).map embed =
      leftPowerSourceMatrix embed copies := by
    ext x y
    change embed ((markedSourceTurnBundle R copies).table one[.inl x] one[.inr y]) =
      embed (P.block x y ^ copies)
    rw [markedSourceTurnBundle_table]
  simpa only [one_smul, map_one, Matrix.one_mul, Matrix.mul_one] using
    (markedSourceTurnBundle R copies).table_map_numberedCode rightPins leftPins
      controlEmbedding_complete leftColourEmbedding_complete embed 1 1
      (leftPowerSourceMatrix embed copies) (1 : P.field.K)
      (by simpa only [one_smul, map_one, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one] using each)

/-- The genuine source return stays at the positive left cut. -/
def leftPowerGram (R : ResiduePalette P) (copies : ℕ) (mirror : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R leftSite leftSite one[(copies : R.PortCurrent)] one[(copies : R.PortCurrent)] :=
  ((markedSourceTurnBundle R copies).adjoint mirror).series (markedSourceTurnBundle R copies)

variable (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z)) (mirror : MarkedMirrorPlacement R)
  (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y))

include compatible edge left right in
/-- The left-pin block of the left power Gram operator embeds as the field reader Gram matrix of
    the left power rows. -/
theorem leftPowerGram_table (copies : ℕ) :
    ((leftPowerGram R copies mirror).table.submatrix leftPins leftPins).map embed =
      (fieldReaderGramMatrix conj (leftPowerRows P copies)).map embed := by
  let E := markedSourceTurnBundle R copies
  let B := leftPowerSourceMatrix embed copies
  have source : (E.table.submatrix leftPins rightPins).map embed = B := by
    ext x y
    change embed (E.table one[.inl x] one[.inr y]) = embed (P.block x y ^ copies)
    rw [markedSourceTurnBundle_table]
  have back : ((E.adjoint mirror).table.submatrix rightPins leftPins).map embed = Bᴴ := by
    rw [← Matrix.submatrix_map, E.table_map_adjoint mirror embed
      (fun x y => (congrArg embed (edge x y)).trans (compatible _))
      (fun m x => (congrArg embed (left m x)).trans (compatible _))
      (fun m y => (congrArg embed (right m y)).trans (compatible _)),
      ← Matrix.conjTranspose_submatrix, Matrix.submatrix_map, source]
  have serial := (E.adjoint mirror).table_series_submatrix E leftPins rightPins leftPins controlEmbedding_complete
  rw [leftPowerGram, serial, Matrix.map_mul, source, back]
  ext x z
  rw [Matrix.mul_apply]
  change (∑ y : Fin r, embed (leftPowerRows P copies x y) *
    star (embed (leftPowerRows P copies z y))) = embed (fieldReaderGram conj (leftPowerRows P copies) x z)
  rw [fieldReaderGram_embed embed conj compatible]

include compatible edge left right in
/-- The powered Gram supplies the actual left charged projection
up to the integer product of the opposite shore's size and the
width of the coarse class. -/
theorem leftPowerGram_fullTable (copies : ℕ)
    (chart : FieldReaderClassChart conj (leftPowerRows P copies) r)
    [Fintype (FieldReaderClass (leftPowerRows P copies))] :
    let U := physicalPinChart leftPins * fieldClassInclusion chart embed
    (leftPowerGram R copies mirror).table.map embed =
      embed ((r : P.field.K) * (chart.width : P.field.K)) • (U * Uᴴ) := by
  dsimp only
  have phaseRead := fieldReaderGram_eq_classInclusion_projector chart embed compatible
  have gramRead := leftPowerGram_table embed conj compatible mirror edge left right copies
  let J := fieldClassInclusion chart embed
  have numbered : ((leftPowerGram R copies mirror).table.submatrix leftPins leftPins).map embed =
      embed ((r : P.field.K) * (chart.width : P.field.K)) • (J * (1 : Matrix (FieldReaderClass (leftPowerRows P copies)) (FieldReaderClass (leftPowerRows P copies)) ℂ) * Jᴴ) := by
    rw [gramRead, phaseRead]
    simp only [map_mul, map_natCast, Matrix.mul_one, J]
  simpa only [Matrix.mul_one] using
    (leftPowerGram R copies mirror).table_map_numberedCode leftPins leftPins
      leftColourEmbedding_complete leftColourEmbedding_complete embed J J 1 _ numbered

include compatible edge left right in
/-- Finite type at the left source word supplies the powered class
chart. Its width and phases refer to the original left colours. -/
theorem nonempty_leftPowerClassChart_of_frt (copies : ℕ) (lPositive : 0 < l) (rPositive : 0 < r)
    (unit : ∀ x y, ‖embed (P.block x y)‖ = 1)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour leftSite leftSite)).Finite) :
    Nonempty (FieldReaderClassChart conj (leftPowerRows P copies) r) := by
  have finiteSwapped := ResidueBoundaryGadget.finite_rays_transpose R _ (operatorContour rightControl rightControl)
    (by intro i; fin_cases i <;> rfl) finite
  let adj : P.transpose.field.K →+* P.transpose.field.K := conj
  let readField : P.transpose.field.K →+* ℂ := embed
  let E := markedSourceTurnBundle R.transpose copies
  let A := placedRightLineGram E mirror.swapShores
  have read (y : Fin l) (x : Fin r) :
      E.table (leftColourEmbedding r l x) (controlEmbedding r l y) =
        1 * rightPowerRows P.transpose copies y x := by
    rw [one_mul]
    exact markedSourceTurnBundle_table R.transpose copies x y
  have gram : A.table.submatrix (controlEmbedding r l) (controlEmbedding r l) =
      (1 : P.transpose.field.K) • fieldReaderGramMatrix adj (rightPowerRows P.transpose copies) := by
    have raw := placedRightLineGram_table E mirror.swapShores readField adj compatible
      (fun x y => edge y x) right left (leftColourEmbedding r l) leftColourEmbedding_complete
      (rightPowerRows P.transpose copies) 1 read
    rwa [map_one adj, mul_one] at raw
  have norms (y : Fin l) :
      (∑ x : Fin r, ‖readField (rightPowerRows P.transpose copies y x)‖ ^ 2) = (r : ℝ) := by
    change (∑ x : Fin r, ‖embed (P.block y x ^ copies)‖ ^ 2) = (r : ℝ)
    simp only [map_pow, norm_pow, unit, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  exact nonempty_fieldReaderClassChart_of_rightGram A mirror.swapShores lPositive readField adj compatible
    (fun x y => edge y x) right left (rightPowerRows P.transpose copies) 1 one_ne_zero
    gram r rPositive norms finiteSwapped

end SymPlGH.TwoSorted.FieldReaderCycle
