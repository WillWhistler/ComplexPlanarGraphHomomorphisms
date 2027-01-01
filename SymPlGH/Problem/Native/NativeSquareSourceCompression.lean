module

public import SymPlGH.Core.CalibratedRectangularCompression
public import SymPlGH.Problem.NativeRight.NativeRightSquareEnvelope

/-!
# The square source on its occupied left and right charts

Two original parallel edges read the entrywise square. Its
Gram on the left uses the direct square phases. Its Gram on
the right uses the inverse phases of the incoming charge.
The two class widths agree, and the genuine adjoint gives
the inverse passage from the left fundamental carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Core SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)

/-- The row vectors of the entrywise square in the original
left-shore numbering. -/
def leftSquareRows (P : Presentation q q) (x y : Fin q) : P.field.K := P.block x y ^ 2

local notation "rowsL" => leftSquareRows P
local notation "rowsR" => rightSquareRows P

/-- The exact matrix read of the two-edge source. -/
def squareSourceMatrix : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun x y => embed (P.block x y ^ 2)

private theorem leftGram_squareSource
    (compatible : ∀ z, embed (conj z) = star (embed z)) :
    squareSourceMatrix embed * (squareSourceMatrix embed)ᴴ = (fieldReaderGramMatrix conj rowsL).map embed := by
  ext x z
  rw [Matrix.mul_apply]
  change (∑ y : Fin q, embed (rowsL x y) * star (embed (rowsL z y))) = embed (fieldReaderGram conj rowsL x z)
  rw [fieldReaderGram_embed embed conj compatible]

private theorem rightGram_squareSource
    (compatible : ∀ z, embed (conj z) = star (embed z)) :
    (squareSourceMatrix embed)ᴴ * squareSourceMatrix embed =
      ((fieldReaderGramMatrix conj rowsR).map embed).map (starRingEnd ℂ) := by
  ext y z
  rw [Matrix.mul_apply]
  change (∑ x : Fin q, star (embed (rowsR y x)) * embed (rowsR z x)) = star (embed (fieldReaderGram conj rowsR y z))
  rw [fieldReaderGram_embed embed conj compatible,star_sum]
  simp only [star_mul,star_star,mul_comm]

variable (leftChart : FieldReaderClassChart conj (leftSquareRows P) q)
  (rightChart : FieldReaderClassChart conj (rightSquareRows P) q)
  [Fintype (FieldReaderClass (leftSquareRows P))]
  [Fintype (FieldReaderClass (rightSquareRows P))]

omit [Fintype (FieldReaderClass (leftSquareRows P))]
  [Fintype (FieldReaderClass (rightSquareRows P))] in
private theorem star_fieldRightChart
    (compatible : ∀ z, embed (conj z) = star (embed z)) :
    (fieldClassInclusion rightChart embed).map (starRingEnd ℂ) = inverseSquareCarrierChart embed conj rightChart 1 := by
  have real : star (Real.sqrt (rightChart.width : ℝ) : ℂ) = (Real.sqrt (rightChart.width : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  ext x a
  by_cases same : fieldReaderClass rowsR x = a <;>
    simp only [fieldClassInclusion,inverseSquareCarrierChart,Matrix.map_apply,classDecoder,same,
      ite_true,ite_false,starRingEnd_apply,star_mul,star_inv₀,real,inverseSquareClassPhase,pow_one,compatible,
      mul_comm,star_zero]

/-- The source's exact compression and its adjoint between the
left fundamental and right inverse-fundamental square carriers. -/
theorem exists_nativeSquareSourceUnitary
    (order : 0 < q) (compatible : ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.field.complexEmbedding (P.block x y ^ (M.period-1)) =
      star (P.field.complexEmbedding (P.block x y)))
    (left : ∀ m x, P.field.complexEmbedding (P.leftFields.get (M.leftLabel m) x) =
      star (P.field.complexEmbedding (P.leftFields.get m x)))
    (right : ∀ m y, P.field.complexEmbedding (P.rightFields.get (M.rightLabel m) y) =
      star (P.field.complexEmbedding (P.rightFields.get m y))) :
    let read := P.field.complexEmbedding
    let J := fieldClassInclusion leftChart read
    let K := inverseSquareCarrierChart read conj rightChart 1
    let E := markedSourceTurnBundle R 2
    leftChart.width = rightChart.width ∧
    ∃ T : Matrix (FieldReaderClass rowsL) (FieldReaderClass rowsR) ℂ,
      Tᴴ*T=1 ∧ T*Tᴴ=1 ∧
      ∃ (F : ExactFieldPresentation) (e : P.field.K →ₐ[ℚ] F.K) (s : F.K),
        (∀ z, F.intoQbar (e z) = P.field.intoQbar z) ∧ s ≠ 0 ∧
        F.complexEmbedding s = (Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ) ∧
        (E.table.submatrix (leftColourEmbedding q q) (controlEmbedding q q)).map read =
          F.complexEmbedding s • (J*T*Kᴴ) ∧
        ((E.adjoint M).table.submatrix (controlEmbedding q q) (leftColourEmbedding q q)).map read =
          F.complexEmbedding s • (K*Tᴴ*Jᴴ) := by
  dsimp only
  let read := P.field.complexEmbedding
  let J := fieldClassInclusion leftChart read
  let K := inverseSquareCarrierChart read conj rightChart 1
  let Z := squareSourceMatrix read
  have jIso : Jᴴ*J=1 := fieldClassInclusion_isometry leftChart read compatible
  have kIso : Kᴴ*K=1 := fieldClassInclusion_weights_isometry rightChart _
    (inverseSquareClassPhase_unit rightChart read compatible 1)
  have row : Z*Zᴴ = ((q*leftChart.width : ℕ) : ℂ) • (J*Jᴴ) := by
    rw [leftGram_squareSource read conj compatible,fieldReaderGram_eq_classInclusion_projector leftChart read compatible,
      ← Nat.cast_mul]
  have col : Zᴴ*Z = ((q*rightChart.width : ℕ) : ℂ) • (K*Kᴴ) := by
    rw [rightGram_squareSource read conj compatible,fieldReaderGram_eq_classInclusion_projector rightChart read compatible,
      ← Nat.cast_mul,Matrix.map_smul' _ _ _ (map_mul _),starRingEnd_apply,star_natCast,Matrix.map_mul,
      Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),star_fieldRightChart read conj rightChart compatible]
  let _ : Nonempty (FieldReaderClass rowsR) := ⟨fieldReaderClass rowsR ⟨0,order⟩⟩
  obtain ⟨mass,ti,tc,factor⟩ := calibrated_rectangular_compression Z J K jIso kIso _ _
    (Nat.mul_pos order rightChart.width_pos) row col
  have width := Nat.eq_of_mul_eq_mul_left order mass
  let root : ℂ := (Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ)
  let T := root⁻¹ • (Jᴴ*Z*K)
  obtain ⟨F,e,s,preserve,sRead⟩ := P.field.exists_extension_positiveNatSqrt (q*rightChart.width)
  have live : s ≠ 0 := by
    apply (map_ne_zero F.complexEmbedding).mp
    rw [sRead]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast Nat.mul_pos order rightChart.width_pos)).ne'
  let E := markedSourceTurnBundle R 2
  have exactSource : (E.table.submatrix (leftColourEmbedding q q) (controlEmbedding q q)).map read = Z := by
    ext x y
    change read (E.table (fun _ => Sum.inl x) (fun _ => Sum.inr y)) = read (P.block x y ^ 2)
    rw [markedSourceTurnBundle_table]
  refine ⟨width,T,ti,tc,F,e,s,preserve,live,sRead,?_,?_⟩
  · rw [exactSource,sRead]
    exact factor
  · rw [← Matrix.submatrix_map,E.table_map_adjoint M read edge left right,← Matrix.conjTranspose_submatrix,
      Matrix.submatrix_map,exactSource]
    rw [show Z = root • (J*T*Kᴴ) from factor,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,show star root = root from Complex.conj_ofReal _,sRead]
    simp only [root,J,K,read,Matrix.mul_assoc]

end SymPlGH.TwoSorted.FieldReaderCycle
