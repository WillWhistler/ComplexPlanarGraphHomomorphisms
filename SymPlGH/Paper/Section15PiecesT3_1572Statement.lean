module

public import SymPlGH.Paper.Section15PiecesT3_1572Targets

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the statement

* `Lemma1576Family`: the clauses (i) (15.arcpass), (ii) the insertion and (iii) the matrix, for a string `T₁ T_I T₂`
  and a system of labelled arcs on `T_I`.

Paper: Lemma 15.76.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SC" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PBw" => passBlockDW M xfer roots conj keep positive d hpc

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)

variable (hB : ∑ l, u l • B₀ l = 1)



/-- **Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a)**, for a string `T = T₁ T_I T₂`: let `a` be a
system of labelled arcs on `T_I`, cut by elements of `𝒞`, fixed by the pieces of `T_I`, with `a^* a = ϰ` times the
cut `ẽ` reached after `T₁` (`(L_e ⊗ 1) T₁ = T₁ (right action of ẽ)`), and `z` the vector at `ẽ` of
`E_arc = ϰ⁻¹ a a^*`. Then
* (i) **(15.arcpass)**: the lift of every object of grade zero passes `a` unchanged;
* (ii) **the insertion**: for every vector `x` of `T₁ T₂` at `e`, `ins(ch(x)) = ϰ ch(x′)`, `x′` the vector `x` with
  `x″` inserted in the gap, `x″` the vector of `T_I` at `e` carried along `T₁` to `z`;
* (iii) **the matrix**: in signed coordinates `K` at `e`, the column of `x′` is `1 ⊗ φ ⊗ 1` applied to the column of
  `x`, `φ` the column of `z` in the coordinates carried along `T₁`. -/
def Lemma1576Family (O : OuterOpening (shoreFamily M)) : Prop :=
  ∀ {Sc : (Fin k → ℂ) → Prop},
    (∀ w, Sc w → InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O w) →
    ∀ {TI : List (Cs.X pieceSort)} {a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ},
    ArcSystemM (cP) (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) TI a →
    pieceString M xfer roots conj keep positive d lxfer hpc R TI * a = a →
    ∀ {κ : ℂ}, κ ≠ 0 → ∀ {e et : Fin k → ℂ},
    IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
    leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R)
        (frobRefPass R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (Z₀))) e →
    IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R et →
    aᴴ * a = κ • (leftMulR (frobRegAlg R) et ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) →
    ∀ {z : LL k (zw TI.length) → ℂ},
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z = κ⁻¹ • (a * aᴴ) →
    ∀ (T₁ T₂ : List (Cs.X pieceSort)) (x' : LL k (zw TI.length) → ℂ),
    (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord T₁.length)) (strType q (doubledWord T₁.length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R T₁ =
      pieceString M xfer roots conj keep positive d lxfer hpc R T₁ *
        numRightString M xfer roots conj keep positive d lxfer hpc R T₁.length et →
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂
          (chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u (T₁ ++ T₂).length)) x') =
      (leftMulR (frobRegAlg R) e ⊗ₖ
          (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) *
        placeBetween (cP) T₁ TI TI T₂ (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z) →
    -- (i) (15.arcpass)
    ArcPassLift M xfer roots conj keep positive d lxfer hpc (partCFamily M xfer roots conj keep positive d hpc) R
        (A := TI) (B := []) a ∧
    -- (ii) the insertion
    (∀ x : LL k (zw (T₁ ++ T₂).length) → ℂ,
      insM (cP) T₁ TI T₂ a (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ T₂) x) =
        κ • pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
          (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x')) ∧
    -- (iii) the matrix
    (regAlgProd (frobRegAlg R) e e = e →
      (∀ U, wordRight M xfer roots conj keep positive d lxfer hpc R U e =
        wordLeft M xfer roots conj keep positive d lxfer hpc R U e) →
      ∀ (K : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)),
      (∀ {X X' Y Y' : List (LiftObj M xfer roots conj keep positive d hpc)}
        (f : Matrix (LL k X') (LL k X) ℂ) (g : Matrix (LL k Y') (LL k Y) ℂ),
        f ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps X X' →
        g ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps Y Y' →
        liftWordProd M xfer roots conj keep positive d lxfer hpc R f g ∈
          (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (X ++ Y) (X' ++ Y')) →
      ∀ (x : LL k (zw (T₁ ++ T₂).length) → ℂ) (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ),
      CarriedColumn M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI x' φ →
      vecCol M xfer roots conj keep positive d lxfer hpc R _ x ∈
        (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (T₁ ++ T₂).length) →
      IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (vecCol M xfer roots conj keep positive d lxfer hpc R _ x') →
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (wordLeft M xfer roots conj keep positive d lxfer hpc R (zw T₁.length) e)
          (vecCol M xfer roots conj keep positive d lxfer hpc R _ x') ∈
        (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw T₁.length ++ [])
          (zw T₁.length ++ zw TI.length) →
      K.ω [] (zw (T₁ ++ (TI ++ T₂)).length)
          (vecCol M xfer roots conj keep positive d lxfer hpc R _ (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x')) =
        midCol M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI T₂ φ *
          K.ω [] (zw (T₁ ++ T₂).length) (vecCol M xfer roots conj keep positive d lxfer hpc R _ x))

end SymPlGH.Paper.Section15Steps
