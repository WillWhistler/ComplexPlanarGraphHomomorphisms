module

public import SymPlGH.Problem.Native.NativeLeftSquareChart
public import SymPlGH.Problem.NativeRight.NativeRightSquareEnvelopeResidue

/-!
# A native positive word of left square carriers

Reflect the right envelope of the exchanged palette and
conjugate its coefficients. The original positive left
currents and square phases return on every ordered port.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The positive left fundamental square current. -/
def leftSquareFundamentalCurrent (R : ResiduePalette P) : R.PortCurrent :=
  ((2 : ZMod R.leftOrder),0)

private theorem swapNeg_inverseFundamental (R : ResiduePalette P) (k : ℕ) :
    (-(k • inverseSquareFundamentalCurrent R.transpose)).swap = k • leftSquareFundamentalCurrent R := by
  apply Prod.ext
  · change -(k • (-(2 : ZMod R.leftOrder))) = k • (2 : ZMod R.leftOrder)
    simp [nsmul_eq_mul]
  · change -(k • (0 : ZMod R.rightOrder)) = k • (0 : ZMod R.rightOrder)
    simp

private theorem mapStar_repeatedClassInclusion {C A : Type*} (J : Matrix C A ℂ) (m : ℕ) :
    (repeatedClassInclusion J m).map (starRingEnd ℂ) =
      repeatedClassInclusion (J.map (starRingEnd ℂ)) m := by
  ext out a
  simp only [Matrix.map_apply,repeatedClassInclusion,Matrix.of_apply,starRingEnd_apply,star_prod]

variable (conj : P.field.K →+* P.field.K)
  (chart : FieldReaderClassChart conj (leftSquareRows P) q) [Fintype (FieldReaderClass (leftSquareRows P))]

local notation "embed" => P.field.complexEmbedding
local notation "h" => leftSquareFundamentalCurrent R
local notation "chartAt" => leftSquareCarrierChart embed conj chart
local notation "invRoot" => (Real.sqrt (chart.width : ℝ) : ℂ)⁻¹
local notation "leftSite[" m "]" => (fun _ : Fin m => false)

/-- At any original left square residue there is an actual
isometric inclusion into a positive word of fundamental left
square carriers. The physical phase and input charge are retained. -/
theorem exists_nativeLeftSquareEnvelope_at_residue
    (order : 0 < q) (N : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ 2*N) (periodic : ∀ x y, P.block x y ^ (2*N) = 1)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (k : ℕ) :
    ∃ n : ℕ, n+1 ≤ N ∧ (n+1) % N = k % N ∧ (k % N = 0 → n+1 = N) ∧
      let K := chartAt k
      let W := repeatedClassInclusion (chartAt 1) (n+1)
      ∃ G : MarkedRectangularOperator R leftSite[1] leftSite[n+1] (fun _ => k • h) (fun _ => h),
        ∃ (L : ExactFieldPresentation) (e : P.field.K →ₐ[ℚ] L.K) (s : L.K),
          (∀ z, L.intoQbar (e z) = P.field.intoQbar z) ∧ s ≠ 0 ∧
          L.complexEmbedding s = ((q : ℂ)^(n+1) * (chart.width : ℂ)) *
            ((q : ℂ) * (chart.width : ℂ))^(n+1) * invRoot^n ∧
          Kᴴ*K=1 ∧ Wᴴ*W=1 ∧
          (G.table.submatrix (fun out : Fin (n+1) → Fin q => Sum.inl ∘ out) (leftColourEmbedding q q)).map embed =
            L.complexEmbedding s • (W*Kᴴ) := by
  let conjugate : P.transpose.field.K →+* P.transpose.field.K := conj
  let swappedChart : FieldReaderClassChart conjugate (rightSquareRows P.transpose) q := chart
  let swappedFintype : Fintype (FieldReaderClass (rightSquareRows P.transpose)) :=
    ‹Fintype (FieldReaderClass (leftSquareRows P))›
  obtain ⟨n,nLe,nResidue,nZero,A,L,e,s,preserve,live,scalar,_,_,read⟩ :=
    @exists_nativeRightSquareEnvelope_at_residue q q P.transpose R.transpose conjugate swappedChart swappedFintype
      order N positive leftDivides
      (fun y x => periodic x y) compatible M.swapShores (fun y x => edge x y) right left k
  let B := A.conjugate M.swapShores
  let G : MarkedRectangularOperator R leftSite[1] leftSite[n+1]
      (fun _ => (-(k • inverseSquareFundamentalCurrent R.transpose)).swap)
      (fun _ => (-inverseSquareFundamentalCurrent R.transpose).swap) := B.swapShores
  have input : (-(k • inverseSquareFundamentalCurrent R.transpose)).swap = k • h :=
    swapNeg_inverseFundamental R k
  have output : (-inverseSquareFundamentalCurrent R.transpose).swap = h := by
    simpa only [one_nsmul] using swapNeg_inverseFundamental R 1
  let T : MarkedRectangularOperator R leftSite[1] leftSite[n+1] (fun _ => k • h) (fun _ => h) := {
    gadget := G.gadget
    entry := by
      intro i
      change R.CurrentNeutral false (G.gadget.portCurrent (Fin.castAdd (n+1) i.rev) + k • h)
      rw [← input]
      exact G.entry i
    exit := by
      intro i
      change R.CurrentNeutral false (G.gadget.portCurrent (Fin.natAdd 1 i) - h)
      rw [← output]
      exact G.exit i }
  have physicalRead : (T.table.submatrix (fun out : Fin (n+1) → Fin q => Sum.inl ∘ out) (leftColourEmbedding q q)).map embed =
      ((A.table.submatrix (fun out : Fin (n+1) → Fin q => Sum.inr ∘ out) (controlEmbedding q q)).map
        P.transpose.field.complexEmbedding).map (starRingEnd ℂ) := by
    ext out y
    change embed (B.swapShores.table (Sum.swap ∘ Sum.inr ∘ out) (Sum.swap ∘ controlEmbedding q q y)) =
      star (P.transpose.field.complexEmbedding (A.table (Sum.inr ∘ out) (controlEmbedding q q y)))
    rw [B.table_swapShores,A.table_conjugate M.swapShores conjugate (fun y x => edge x y) right left]
    exact compatible _
  have isometry := leftSquareCarrierChart_isometry embed conj chart compatible
  refine ⟨n,nLe,nResidue,nZero,T,L,e,s,preserve,live,scalar,isometry k,
    repeatedClassInclusion_isometry (chartAt 1) (isometry 1) n,?_⟩
  have real : star (Real.sqrt (swappedChart.width : ℝ) : ℂ) = (Real.sqrt (swappedChart.width : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have realScale : star (L.complexEmbedding s) = L.complexEmbedding s := by
    rw [scalar]
    simp only [star_mul,star_pow,star_natCast,star_inv₀,real]
    ac_rfl
  have chartRead (m : ℕ) :
      (inverseSquareCarrierChart (P := P.transpose) P.transpose.field.complexEmbedding conjugate swappedChart m).map
        (starRingEnd ℂ) = chartAt m := mapStar_transpose_inverseSquareCarrierChart embed conj chart compatible m
  rw [physicalRead,read,Matrix.map_smulₛₗ (starRingEnd ℂ) (starRingEnd ℂ) _ (map_mul (starRingEnd ℂ) _),
    starRingEnd_apply,realScale,Matrix.map_mul,
    Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),mapStar_repeatedClassInclusion,chartRead,chartRead]
  rfl

end SymPlGH.TwoSorted.FieldReaderCycle
