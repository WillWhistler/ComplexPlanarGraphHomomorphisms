module

public import SymPlGH.Problem.Native.NativeSquareEnvelopeRead

/-!
# A native envelope of the charged right square carrier

The original inverse square projectors supply all arms of the
charged fan. One fixed positive square root normalizes the
word inclusion and its exact field scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r}

/-- The right fundamental square current has physical charge `-2`. -/
def inverseSquareFundamentalCurrent (R : ResiduePalette P) : R.PortCurrent :=
  (0,-(2 : ZMod R.rightOrder))

/-- The right component of `n` copies of the inverse square fundamental current is `-2n`. -/
theorem inverseSquareFundamentalCurrent_nsmul_right (R : ResiduePalette P) (n : ℕ) :
    (n • inverseSquareFundamentalCurrent R).2 = -((2*n : ℕ) : ZMod R.rightOrder) := by
  change n • (-(2 : ZMod R.rightOrder)) = _
  rw [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

variable (R : ResiduePalette P) (conj : P.field.K →+* P.field.K)
  (chart : FieldReaderClassChart conj (rightSquareRows P) l)
  [Fintype (FieldReaderClass (rightSquareRows P))]

local notation "embed" => P.field.complexEmbedding
local notation "g" => inverseSquareFundamentalCurrent R
local notation "chartAt" => inverseSquareCarrierChart embed conj chart
local notation "invRoot" => (Real.sqrt (chart.width : ℝ) : ℂ)⁻¹

/-- At the displayed total current, the same physical class
has an actual isometric inclusion into a word of fundamental
right square carriers. Its coefficient extension embeds the
original palette field with the same algebraic values. -/
theorem exists_nativeRightSquareEnvelope
    (leftPositive : 0 < l) (period : ℕ) (positive : 0 < period)
    (rightDivides : R.rightOrder ∣ period) (periodic : ∀ x y, P.block x y ^ period = 1)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (n : ℕ) :
    let J := chartAt 1
    let K := chartAt (n+1)
    let W := repeatedClassInclusion J (n+1)
    ∃ G : MarkedRectangularOperator R rightControl (fun _ : Fin (n+1) => true)
          (fun _ => (n+1) • g) (fun _ => g),
      ∃ (L : ExactFieldPresentation) (e : P.field.K →ₐ[ℚ] L.K) (s : L.K),
        (∀ z, L.intoQbar (e z) = P.field.intoQbar z) ∧ s ≠ 0 ∧
        L.complexEmbedding s = ((l : ℂ)^(n+1) * (chart.width : ℂ)) *
          ((l : ℂ) * (chart.width : ℂ))^(n+1) * invRoot^n ∧
        Kᴴ*K=1 ∧ Wᴴ*W=1 ∧
        (G.table.submatrix (fun out : Fin (n+1) → Fin r => Sum.inr ∘ out) (controlEmbedding l r)).map embed =
          L.complexEmbedding s • (W*Kᴴ) := by
  dsimp only
  let J := chartAt 1
  let K := chartAt (n+1)
  have oneTag (i : Fin 1) : ((fun _ : Fin 1 => g) i).2 = -((2*1 : ℕ) : ZMod R.rightOrder) := by rfl
  have totalTag (i : Fin 1) : ((fun _ : Fin 1 => (n+1) • g) i).2 = -((2*(n+1) : ℕ) : ZMod R.rightOrder) :=
    inverseSquareFundamentalCurrent_nsmul_right R (n+1)
  obtain ⟨A,s,scaleA,sLive,ai,aRead⟩ := exists_native_inverseSquareProjector chart leftPositive period 1 positive
    rightDivides periodic embed compatible M edge left right (fun _ => g) oneTag
  obtain ⟨B,t,scaleB,tLive,bi,bRead⟩ := exists_native_inverseSquareProjector chart leftPositive period (n+1) positive
    rightDivides periodic embed compatible M edge left right (fun _ => (n+1) • g) totalTag
  let G := chargedLineFan (B.conjugate M) A
  have graphRead := table_inverseSquareCarrierFan embed conj chart compatible n g A B s t aRead bRead M edge left right
  obtain ⟨L,e,root,preserve,rootRead⟩ := P.field.exists_extension_positiveNatSqrt chart.width
  let scalar := e (conj t * s^(n+1)) * (root⁻¹)^n
  have rLive : root ≠ 0 := by
    apply (map_ne_zero L.complexEmbedding).mp
    rw [rootRead]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast chart.width_pos)).ne'
  have live : scalar ≠ 0 := mul_ne_zero ((map_ne_zero e).mpr
    (mul_ne_zero ((map_ne_zero conj).mpr tLive) (pow_ne_zero _ sLive))) (pow_ne_zero _ (inv_ne_zero rLive))
  have reflected (z : P.field.K) : L.complexEmbedding (e z) = embed z :=
    congrArg qbarComplexEmbedding (preserve z)
  have readScalar : L.complexEmbedding scalar = star (embed t) * (embed s)^(n+1) * invRoot^n := by
    change L.complexEmbedding (e (conj t*s^(n+1)) * (root⁻¹)^n) = _
    rw [map_mul,reflected,map_mul,map_pow,compatible,map_pow,map_inv₀,rootRead]
  have readA : embed s = (l : ℂ) * (chart.width : ℂ) := by
    rw [scaleA]
    simp [squareProjectionCopies]
  have readB : star (embed t) = (l : ℂ)^(n+1) * (chart.width : ℂ) := by
    simp [scaleB,squareProjectionCopies,star_mul,star_pow,mul_comm]
  have normalized : (repeatedClassInclusion J (n+1))ᴴ * repeatedClassInclusion J (n+1) = 1 :=
    repeatedClassInclusion_isometry J ai n
  refine ⟨G,L,e,scalar,preserve,live,?_,bi,normalized,?_⟩
  · rw [readScalar,readA,readB]
  · rw [readScalar]
    exact graphRead

end SymPlGH.TwoSorted.FieldReaderCycle
