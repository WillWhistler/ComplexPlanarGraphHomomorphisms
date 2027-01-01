module

public import SymPlGH.Paper.Section15PiecesT3_1572GapBase
public import SymPlGH.Paper.Section15PiecesStringRight1572

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): two inputs stated by name

* `WordArcCoeff`, `WordArcCoeffTarget`: (15.arcpass) in the coordinates of the base of the exterior gap law;
* `InsertProductTarget`: the chart of `ι x` times the placed projection of the arcs.

Paper: Lemma 15.76, the proof.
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


/-! ### The coefficient form of the passage of the word of `T₂` through an arc -/

/-- **The word of `T₂` passes the arc `a` unchanged, in coordinates** (Lemma 15.76, (15.arcpass)): for the passage
`C` of `𝒩` through the string `T_I`, the coefficients `Fs y s = ∑_u 1_u (C a)((y,s),(u,∗))` of `C a`, the blocks
`PWs` of the passage of the word of `T₂` through `T_I` and the inverse passage `Q⁻¹` of `𝒩` through that word,
`∑_{h″,s} Q⁻¹_{(i,j),(h″,s)} ∑_{y′} PWs h h″ y y′ Fs y′ s = δ_{h j} Fs y i`. -/
def WordArcCoeff (TI T₂ : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × Unit) ℂ) : Prop :=
  ∀ (h j : WL (zw T₂.length)) (i : Fin k) (y : strType q (doubledWord TI.length)),
    ∑ h'', ∑ s, (wordNumPass M xfer roots conj keep positive d lxfer hpc R T₂.length).cinv (i, j) (h'', s) *
      ∑ y', PWs M xfer roots conj keep positive d hpc T₂ TI h h'' y y' *
        (∑ u, (frobRegAlg R).unit u * (numPassString (cP) TI * a) (y', s) (u, ())) =
    if h = j then ∑ u, (frobRegAlg R).unit u * (numPassString (cP) TI * a) (y, i) (u, ()) else 0

/-- **Target for (15.arcpass) in coordinates**: every system of labelled arcs on `T_I`, cut by elements of `𝒞`, is
passed in coordinates by the word of every `T₂`. -/
def WordArcCoeffTarget (O : OuterOpening (shoreFamily M)) : Prop :=
  ∀ {Sc : (Fin k → ℂ) → Prop},
    (∀ z, Sc z → InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z) →
    ∀ {TI : List (Cs.X pieceSort)} {a}, ArcSystemM (cP) (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc
      (frobRegAlg R) TI a → ∀ T₂ : List (Cs.X pieceSort), WordArcCoeff M xfer roots conj keep positive d lxfer hpc R TI T₂ a

/-! ### The product with the projection of the arcs placed in the gap -/

/-- **Target for (ii): the chart of `ι x` times the placed projection `E` is the chart of the inserted vector**
(Lemma 15.76): at the cut `e` reached as `ẽ` after `T₁` (`(L_e ⊗ 1) T₁ = T₁ (right action of ẽ)`), for a vector `x` of
`T₁ T₂` and a vector `z` of `T_I` at `ẽ`, with `u` the unit of `𝖠₀` (`∑ u_l B_l = 1`, passing `Vᵛ V`). -/
def InsertProductTarget : Prop :=
  (∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0) →
  (∑ l, u l • B₀ l = 1) →
  ∀ (e et : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
    leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R)
        (frobRefPass R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (Z₀))) e →
    IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R et →
    ∀ (T₁ TI T₂ : List (Cs.X pieceSort)),
    (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord T₁.length)) (strType q (doubledWord T₁.length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R T₁ =
      pieceString M xfer roots conj keep positive d lxfer hpc R T₁ *
        numRightString M xfer roots conj keep positive d lxfer hpc R T₁.length et →
    ∀ (x : LL k (zw (T₁ ++ T₂).length) → ℂ) (z x' : LL k (zw TI.length) → ℂ),
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂
          (chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u (T₁ ++ T₂).length)) x') =
      (leftMulR (frobRegAlg R) e ⊗ₖ
          (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) *
        placeBetween (cP) T₁ TI TI T₂ (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z) →
    LeftLinStr (frobRegAlg R) (A := TI) (B := TI) (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z) →
    (∀ h, afterWord (numPassString (cP) TI) (PWs M xfer roots conj keep positive d hpc T₂ TI) h
        (fun h'' => stringChartU M xfer roots conj keep positive d lxfer hpc R T₂.length
          (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h'')) *
        (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z ⊗ₖ
          (1 : Matrix (strType q (doubledWord T₂.length)) (strType q (doubledWord T₂.length)) ℂ)) =
      (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z ⊗ₖ
          (1 : Matrix (strType q (doubledWord T₂.length)) (strType q (doubledWord T₂.length)) ℂ)) *
        afterWord (numPassString (cP) TI) (PWs M xfer roots conj keep positive d hpc T₂ TI) h
          (fun h'' => stringChartU M xfer roots conj keep positive d lxfer hpc R T₂.length
            (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h''))) →
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (insUnit M xfer roots conj keep positive d hpc u T₁ TI T₂ x) *
      placeBetween (cP) T₁ TI TI T₂ (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z) =
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
      (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x')

end SymPlGH.Paper.Section15Steps
