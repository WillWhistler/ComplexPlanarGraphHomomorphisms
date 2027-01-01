module

public import SymPlGH.Problem.Native.NativeSquareWordTransport

/-!
# A common right word for each positive left square carrier

The left class reader is transposed to its actual positive
word. The original square source adjoint is placed at every
port. Its fixed scalar is retained in the same exact field
as the left word's class normalization.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (conj : P.field.K →+* P.field.K)
  (leftChart : FieldReaderClassChart conj (leftSquareRows P) q)
  (rightChart : FieldReaderClassChart conj (rightSquareRows P) q)
  [Fintype (FieldReaderClass (leftSquareRows P))] [Fintype (FieldReaderClass (rightSquareRows P))]

local notation "embed" => P.field.complexEmbedding
local notation "h" => leftSquareFundamentalCurrent R
local notation "g" => inverseSquareFundamentalCurrent R
local notation "chartL" => leftSquareCarrierChart embed conj leftChart
local notation "chartR" => inverseSquareCarrierChart embed conj rightChart 1
local notation "invRoot" => (Real.sqrt (leftChart.width : ℝ) : ℂ)⁻¹

/-- Every left square carrier is an actual envelope over a
positive word of the same fundamental right carrier. The source
unitary and its inverse retain the original class numbering;
the unitary is the class compression of the square source. -/
theorem exists_nativeLeftSquareToRightEnvelope
    (order : 0 < q) (N : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ 2*N) (periodic : ∀ x y, P.block x y ^ (2*N) = 1)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y)) :
    leftChart.width = rightChart.width ∧
    ∃ T : Matrix (FieldReaderClass (leftSquareRows P)) (FieldReaderClass (rightSquareRows P)) ℂ,
      Tᴴ*T=1 ∧ T*Tᴴ=1 ∧
      squareSourceMatrix embed = (Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ) •
        (fieldClassInclusion leftChart embed * T * (chartR)ᴴ) ∧
      ∀ k : ℕ, ∃ n : ℕ, n+1 ≤ N ∧ (n+1) % N = k % N ∧ (k % N = 0 → n+1 = N) ∧
        ∃ G : MarkedRectangularOperator R (fun _ : Fin 1 => false) (fun _ : Fin (n+1) => true)
            (fun _ => k • h) (fun _ => g),
          ∃ (L : ExactFieldPresentation) (e : P.field.K →ₐ[ℚ] L.K) (s : L.K),
            (∀ z, L.intoQbar (e z) = P.field.intoQbar z) ∧ s ≠ 0 ∧
            L.complexEmbedding s = (Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ)^(n+1) *
              (((q : ℂ)^(n+1) * (leftChart.width : ℂ)) * ((q : ℂ) * (leftChart.width : ℂ))^(n+1) * invRoot^n) ∧
            let K := chartL k
            let U := repeatedClassInclusion (chartR*Tᴴ) (n+1)
            Kᴴ*K=1 ∧ Uᴴ*U=1 ∧
            (G.table.submatrix (fun out : Fin (n+1) → Fin q => Sum.inr ∘ out) (leftColourEmbedding q q)).map embed =
              L.complexEmbedding s • (U*Kᴴ) := by
  have eRead (x y) := (congrArg embed (edge x y)).trans (compatible (P.block x y))
  have lRead (m x) := (congrArg embed (left m x)).trans (compatible (P.leftFields.get m x))
  have rRead (m y) := (congrArg embed (right m y)).trans (compatible (P.rightFields.get m y))
  obtain ⟨width,T,ti,tc,F,e₀,s₀,_,s₀Live,s₀Read,direct,inv⟩ :=
    exists_nativeSquareSourceUnitary conj leftChart rightChart order compatible M eRead lRead rRead
  have factor : squareSourceMatrix embed = (Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ) •
      (fieldClassInclusion leftChart embed * T * (chartR)ᴴ) := by
    have read : ((markedSourceTurnBundle R 2).table.submatrix (leftColourEmbedding q q)
        (controlEmbedding q q)).map embed =
          F.complexEmbedding s₀ • (fieldClassInclusion leftChart embed * T * (chartR)ᴴ) := direct
    rw [← s₀Read, ← read]
    ext x y
    change embed (P.block x y ^ 2) =
      embed ((markedSourceTurnBundle R 2).table (fun _ => Sum.inl x) (fun _ => Sum.inr y))
    rw [markedSourceTurnBundle_table]
  refine ⟨width,T,ti,tc,factor,?_⟩
  intro k
  obtain ⟨n,nLe,nResidue,nZero,A,L₀,e₁,s₁,p₁,s₁Live,s₁Read,inIso,_,leftRead⟩ :=
    exists_nativeLeftSquareEnvelope_at_residue conj leftChart order N positive leftDivides periodic
      compatible M edge left right k
  have jIso := leftSquareCarrierChart_isometry embed conj leftChart compatible 1
  have kIso : (chartR)ᴴ * chartR = 1 := fieldClassInclusion_weights_isometry rightChart _
    (inverseSquareClassPhase_unit rightChart embed compatible 1)
  have inverseRead : (((markedSourceTurnBundle R 2).adjoint M).table.submatrix (controlEmbedding q q)
      (leftColourEmbedding q q)).map embed = F.complexEmbedding s₀ • (chartR*Tᴴ*(chartL 1)ᴴ) := by
    rw [leftSquareCarrierChart_one]
    exact inv
  have transport := table_nativeSquareWordTransport embed M k A (chartL 1) (chartL k) chartR T jIso kIso tc
    (L₀.complexEmbedding s₁) (F.complexEmbedding s₀) leftRead inverseRead
  obtain ⟨L,e₂,root,p₂,r₂⟩ := L₀.exists_extension_positiveNatSqrt (q*rightChart.width)
  let s := root^(n+1) * e₂ s₁
  have rLive : root ≠ 0 := by
    apply (map_ne_zero L.complexEmbedding).mp
    rw [r₂,← s₀Read]
    exact (map_ne_zero F.complexEmbedding).mpr s₀Live
  have live : s ≠ 0 := mul_ne_zero (pow_ne_zero _ rLive) ((map_ne_zero e₂).mpr s₁Live)
  have scalar : L.complexEmbedding s = (F.complexEmbedding s₀)^(n+1) * L₀.complexEmbedding s₁ := by
    change L.complexEmbedding (root^(n+1) * e₂ s₁) = _
    rw [map_mul,map_pow,r₂,← s₀Read]
    exact congrArg ((F.complexEmbedding s₀)^(n+1) * ·) (congrArg qbarComplexEmbedding (p₂ s₁))
  refine ⟨n,nLe,nResidue,nZero,A.series (chargedRectangularLineBundle (inverseSquareSourcePlacement M) n),
    L,e₂.comp e₁,s,fun x => (p₂ (e₁ x)).trans (p₁ x),live,
    ?_,inIso,transport.1,?_⟩
  · rw [scalar,s₀Read,s₁Read]
  · rw [scalar]
    exact transport.2

end SymPlGH.TwoSorted.FieldReaderCycle
