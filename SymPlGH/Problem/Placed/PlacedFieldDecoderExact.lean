module

public import SymPlGH.Problem.Placed.PlacedFieldDecoderRead
public import SymPlGH.Problem.Field.FieldClassInclusion
/-!
# The neutral decoder and its scale in one exact field

The occupied read is an actual neutral output with its two charged
control inputs. Both root normalizations are fixed algebraic
coefficients, and the decoder Gram has exactly the two class tests.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent}
  (W : MarkedRectangularOperator R rightControl rightControl p p)
  (Y : MarkedRectangularOperator R rightControl rightControl (-p) (-p))
  {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
  {conj : P.field.K →+* P.field.K} {V : Fin r → I → P.field.K} {mass : ℕ}
  [Fintype (FieldReaderClass V)]

/-- With an actual square projector and the field-class Gram, the
neutral decoder is the occupied read of one marked gadget up to
one nonzero coefficient. The extension keeps the source field
and provides the two positive class-width roots. -/
theorem exists_exact_occupiedFieldDecoder
    (chart : FieldReaderClassChart conj V mass) (massPositive : 0 < mass)
    (compatible : ∀ x, P.field.complexEmbedding (conj x) = star (P.field.complexEmbedding x))
    (squareClass : Fin r → J) (inverseSquarePhase : Fin r → P.field.K) (squareWidth : ℕ)
    (squarePositive : 0 < squareWidth)
    (squareUnit : ∀ y, P.field.complexEmbedding (inverseSquarePhase y) *
      star (P.field.complexEmbedding (inverseSquarePhase y)) = 1)
    (scaleW scaleY : P.field.K) (liveW : scaleW ≠ 0) (liveY : scaleY ≠ 0)
    (squareIso :
      let B := classDecoder squareClass (fun y =>
        (Real.sqrt (squareWidth : ℝ) : ℂ)⁻¹ * P.field.complexEmbedding (inverseSquarePhase y))
      Bᴴ * B = 1)
    (squareRead :
      let B := classDecoder squareClass (fun y =>
        (Real.sqrt (squareWidth : ℝ) : ℂ)⁻¹ * P.field.complexEmbedding (inverseSquarePhase y))
      (W.table.submatrix (controlEmbedding l r) (controlEmbedding l r)).map P.field.complexEmbedding =
        P.field.complexEmbedding scaleW • (B * Bᴴ))
    (fieldRead :
      (Y.table.submatrix (controlEmbedding l r) (controlEmbedding l r)).map P.field.complexEmbedding =
        P.field.complexEmbedding scaleY • (fieldReaderGramMatrix conj V).map P.field.complexEmbedding) :
    ∃ (L : ExactFieldPresentation) (extend : P.field.K →ₐ[ℚ] L.K)
      (scalar : L.K) (decoder : Matrix (Fin r) (J × FieldReaderClass V) L.K),
      (∀ x, L.intoQbar (extend x) = P.field.intoQbar x) ∧ scalar ≠ 0 ∧
      L.complexEmbedding scalar =
        P.field.complexEmbedding scaleW * P.field.complexEmbedding scaleY *
          ((mass : ℂ) * (chart.width : ℂ)) * (Real.sqrt (squareWidth : ℝ) : ℂ)⁻¹ ∧
      let B := classDecoder squareClass (fun y =>
        (Real.sqrt (squareWidth : ℝ) : ℂ)⁻¹ * P.field.complexEmbedding (inverseSquarePhase y))
      let read := decoder.map L.complexEmbedding
      occupiedFieldDecoder W Y P.field.complexEmbedding B
        (fieldClassInclusion chart P.field.complexEmbedding) = L.complexEmbedding scalar • read ∧
      ∃ phase : Fin r → Fin r → ℂ,
        (∀ y z, ‖phase y z‖ = 1) ∧ (∀ y, phase y y = 1) ∧
        ∀ y z, (read * readᴴ) y z =
          if squareClass y = squareClass z ∧ fieldReaderClass V y = fieldReaderClass V z then
            (chart.width : ℂ)⁻¹ * phase y z else 0 := by
  obtain ⟨L₁, e₁, rootT, preserve₁, readT⟩ := P.field.exists_extension_positiveNatSqrt squareWidth
  obtain ⟨L, e₂, rootM, preserve₂, readM⟩ := L₁.exists_extension_positiveNatSqrt chart.width
  let extend := e₂.comp e₁
  have preserve (x : P.field.K) : L.intoQbar (extend x) = P.field.intoQbar x :=
    (preserve₂ (e₁ x)).trans (preserve₁ x)
  have reads (x : P.field.K) : L.complexEmbedding (extend x) = P.field.complexEmbedding x :=
    congrArg qbarComplexEmbedding (preserve x)
  have readSquareRoot : L.complexEmbedding (e₂ rootT) = (Real.sqrt (squareWidth : ℝ) : ℂ) :=
    (congrArg qbarComplexEmbedding (preserve₂ rootT)).trans readT
  let scalar : L.K := extend scaleW * extend scaleY * ((mass : L.K) * (chart.width : L.K)) * (e₂ rootT)⁻¹
  let decoder := neutralizedFieldDecoder squareClass (fieldReaderClass V)
    (extend ∘ inverseSquarePhase) (extend ∘ fieldReaderPhase conj V mass) rootM
  have scalarRead : L.complexEmbedding scalar =
      P.field.complexEmbedding scaleW * P.field.complexEmbedding scaleY *
        ((mass : ℂ) * (chart.width : ℂ)) * (Real.sqrt (squareWidth : ℝ) : ℂ)⁻¹ := by
    simp only [scalar,map_mul,map_natCast,map_inv₀,reads,readSquareRoot]
  have scalarLive : scalar ≠ 0 := by
    apply (map_ne_zero L.complexEmbedding).mp
    rw [scalarRead]
    have rootLive : (Real.sqrt (squareWidth : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.mpr squarePositive)).ne'
    exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero ((map_ne_zero _).mpr liveW) ((map_ne_zero _).mpr liveY))
      (mul_ne_zero (Nat.cast_ne_zero.mpr massPositive.ne') (Nat.cast_ne_zero.mpr chart.width_pos.ne')))
      (inv_ne_zero rootLive)
  have fieldUnit (y : Fin r) : P.field.complexEmbedding (fieldReaderPhase conj V mass y) *
      star (P.field.complexEmbedding (fieldReaderPhase conj V mass y)) = 1 := by
    simpa only [map_mul,compatible,map_one] using congrArg P.field.complexEmbedding (chart.unit y)
  have compose (f : Fin r → P.field.K) :
      L.complexEmbedding ∘ (extend ∘ f) = P.field.complexEmbedding ∘ f :=
    funext fun y => reads (f y)
  refine ⟨L,extend,scalar,decoder,preserve,scalarLive,scalarRead,?_,?_⟩
  · dsimp only [decoder]
    rw [scalarRead,neutralizedFieldDecoder_embed,compose,compose,readM]
    exact occupiedFieldDecoder_eq_neutralized W Y P.field.complexEmbedding chart compatible squareClass
      inverseSquarePhase squareWidth _ _ squareIso squareRead fieldRead
  · exact neutralizedFieldDecoder_gram L.complexEmbedding squareClass (fieldReaderClass V)
      (extend ∘ inverseSquarePhase) (extend ∘ fieldReaderPhase conj V mass) rootM chart.width
      chart.width_pos readM (fun y => by simpa only [Function.comp_apply,reads] using squareUnit y)
      (fun y => by simpa only [Function.comp_apply,reads] using fieldUnit y)

end SymPlGH.TwoSorted.FieldReaderCycle
