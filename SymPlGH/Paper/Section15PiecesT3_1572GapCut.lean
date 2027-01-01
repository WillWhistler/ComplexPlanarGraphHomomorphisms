module

public import SymPlGH.Paper.Section15PiecesT3_1572GapBaseAssembly
public import SymPlGH.Paper.Section15PiecesT3_1572GapPieces

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the exterior gap law for the charts at a cut

* `gap_chart`: `J ch_e(v) = ch_e(ι v) J`.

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




include hu hB in
/-- **The exterior gap law for the charts of the strings at a cut** (Lemma 15.76): for a system of arcs `a` on
`T_I`, left- and right-linear, fixed by the pieces of `T_I` and passed in coordinates by the word of `T₂`,
`J ch_e(v) = ch_e(ι v) J` for every vector `v` of `T₁ T₂`. -/
theorem gap_chart (TI T₂ : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ)
    (hR : RightLinStr (cP) (frobRegAlg R) (A := TI) (B := ([] : List (Cs.X pieceSort))) a)
    (hLa : LeftLinStr (frobRegAlg R) (A := TI) (B := ([] : List (Cs.X pieceSort))) a)
    (hΘ : pieceString M xfer roots conj keep positive d lxfer hpc R TI * a = a)
    (harc : WordArcCoeff M xfer roots conj keep positive d lxfer hpc R TI T₂ a)
    (e : Fin k → ℂ) (T₁ : List (Cs.X pieceSort)) (v : LL k (zw (T₁ ++ T₂).length) → ℂ) :
    insJM (cP) T₁ TI T₂ a * pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ T₂) v =
      pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
          (insUnit M xfer roots conj keep positive d hpc u T₁ TI T₂ v) * insJM (cP) T₁ TI T₂ a := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hJ : LeftLinStr (frobRegAlg R) (A := T₁ ++ (TI ++ T₂)) (B := T₁ ++ ([] ++ T₂)) (insJM (cP) T₁ TI T₂ a) :=
    LeftLinStr.placeBetween hc (carrierPass_leftMul_conj_comm R _) T₁ T₂ hLa
  have hP := pieceString_insJM M xfer roots conj keep positive d lxfer hpc R TI T₂ a hR hLa hΘ T₁
  have hG := gap_uncut M xfer roots conj keep positive d lxfer hpc R hu hB TI T₂ a
    (by simpa using hR) (by simpa using hLa) harc T₁ v
  rw [chart_string_eq_uncut, chart_string_eq_uncut]
  calc insJM (cP) T₁ TI T₂ a * ((leftMulR (frobRegAlg R) e ⊗ₖ
          (1 : Matrix (strType q (doubledWord (T₁ ++ T₂).length)) (strType q (doubledWord (T₁ ++ T₂).length)) ℂ)) *
        (pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ T₂) *
          UC (T₁ ++ T₂).length v * pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ T₂)))
      = (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
          (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        (insJM (cP) T₁ TI T₂ a * pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ T₂) *
          UC (T₁ ++ T₂).length v * pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ T₂)) := by
        rw [← Matrix.mul_assoc, ← hJ e]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← hP, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (insJM (cP) T₁ TI T₂ a), hG,
          Matrix.mul_assoc, ← hP]
        simp only [Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
