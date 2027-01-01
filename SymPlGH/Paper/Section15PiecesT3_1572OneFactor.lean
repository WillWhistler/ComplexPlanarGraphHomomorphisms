module

public import SymPlGH.Paper.Section15PiecesT3_1572CellBridge
public import SymPlGH.Paper.Section15Lemma1575StringProductMap
public import SymPlGH.Paper.Section15PiecesT3_1572InsSlices
public import SymPlGH.Paper.Section15PiecesChartUnitCore
public import SymPlGH.Paper.Section15PiecesChartStringDomainMem
public import SymPlGH.Paper.Section15PiecesChartStringIdem

/-!
# Lemma 15.76 ((T3) insertion): the unit of the algebra of `T₁` beside a map from the unit

* `T3OneDisplay`: the chart of `T₁ T′` on `one₁ ⊗_𝒩 X` and `u₁ ⊗_𝒩 X`, at every cut.

Paper: Lemma 15.75 (T2e), *the rest of a string*; Lemma 15.76, the proof.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k) (hper : 2 < period)


set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "vc" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "MU" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

/-- **The unit of the algebra of `T₁` beside a map from the unit** (Lemma 15.75 (T2e), *the rest of a string*), for a
unit `u` of `𝖠₀`: at every cut `e`, for a reading of the algebra of `T₁` with unit `one₁` and a reading of `T₁ T′`
whose projection is `P₁ ⊗_𝒩 Q` with `Q` a map of the calculus, the chart of `T₁ T′` takes the same value on
`one₁ ⊗_𝒩 X` and on `u₁ ⊗_𝒩 X`, `u₁` the unit on the word of `T₁`. -/
def T3OneDisplay (O : OuterOpening (shoreFamily M)) (u : (Z₀).L → ℂ) : Prop :=
  ∀ {kk e : Fin k → ℂ},
    IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O kk e →
    ∀ (ω : CutSignedCoords (CL e)) (T₁ T' : List (Cs.X pieceSort))
      (pairs : Fin (T₁ ++ T').length → Cs.X centreSortJ × Cs.X centreSortJ)
      (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) (Sw : Matrix (WL (zw (T₁ ++ T').length)) (WL (zw (T₁ ++ T').length)) ℂ)
      (one : LL k (zw (T₁ ++ T').length) → ℂ)
      (m : Matrix (LL k (zw (T₁ ++ T').length)) (LL k (zw (T₁ ++ T').length ++ zw (T₁ ++ T').length)) ℂ)
      (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
      (Ξ : (ω.S (zw (T₁ ++ T').length) → ℂ) →ₗ[ℂ] Matrix S S ℂ)
      (pairs₁ : Fin T₁.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ₁ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
      (Sw₁ : Matrix (WL (zw T₁.length)) (WL (zw T₁.length)) ℂ)
      (one₁ : LL k (zw T₁.length) → ℂ) (m₁ : Matrix (LL k (zw T₁.length)) (LL k (zw T₁.length ++ zw T₁.length)) ℂ)
      (S₁ : Type) (_ : Fintype S₁) (_ : DecidableEq S₁) (par₁ : S₁ → ZMod 2)
      (Ξ₁ : (ω.S (zw T₁.length) → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ)
      (Q : Matrix (LL k (zw T'.length)) (LL k (zw T'.length)) ℂ),
      ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R e ω (T₁ ++ T') pairs μ Sw one m S par Ξ →
      ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R e ω T₁ pairs₁ μ₁ Sw₁ one₁ m₁ S₁ par₁ Ξ₁ →
      Q ∈ (CL e).maps (zw T'.length) (zw T'.length) →
      (DP e (T₁ ++ T').length pairs).submatrix
          (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc T₁ T'))).symm
          (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc T₁ T'))).symm =
        LWP (DP e T₁.length pairs₁) Q →
      ∀ X : Matrix (LL k (zw T'.length)) (LL k []) ℂ,
        Ch e (T₁ ++ T') (MU ((LWP (vc (zw T₁.length) one₁) X).submatrix
            (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc T₁ T'))) id)) =
          Ch e (T₁ ++ T') (MU ((LWP (vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length))) X).submatrix
            (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc T₁ T'))) id))

end SymPlGH.Paper.Section15Steps
