module

public import SymPlGH.Paper.Section15PiecesT3_1572Statement
public import SymPlGH.Paper.Section15PiecesT3_1572GapCut
public import SymPlGH.Paper.Section15PiecesT3_1572GapHarc
public import SymPlGH.Paper.Section15PiecesT3_1572OmegaGap

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a)

* `ArcProjPass`: the words pass the projection `E_arc` of a system of arcs;
* `lemma_15_76_of_pieceInputs`: **Lemma 15.76 at the family** (`Lemma1576Family`), from `InsertProductTarget` and
  `ArcProjPass`.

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "PSc" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

/-- **The word of `T₂` passes the projection of the arcs** (Lemma 15.76, (15.arcpass) for `arc` and `arc^*`): for a
system of labelled arcs `a` on `T_I` and the vector `z` of `ϰ⁻¹ a a^*` at a cut `ẽ`, the operators of the coordinates
of `T₂` placed after `T_I` commute with `E_arc ⊗ 1`. -/
def ArcProjPass (O : OuterOpening (shoreFamily M)) : Prop :=
  ∀ {Sc : (Fin k → ℂ) → Prop},
    (∀ w, Sc w → InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O w) →
    ∀ {TI : List (Cs.X pieceSort)} {a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ},
    ArcSystemM (cP) (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) TI a →
    ∀ {κ : ℂ} {et : Fin k → ℂ} {z : LL k (zw TI.length) → ℂ}, PSc et TI z = κ⁻¹ • (a * aᴴ) →
    ∀ (T₂ : List (Cs.X pieceSort)) (h : WL (zw T₂.length)),
      afterWord (numPassString (cP) TI) (PWs M xfer roots conj keep positive d hpc T₂ TI) h
          (fun h'' => stringChartU M xfer roots conj keep positive d lxfer hpc R T₂.length
            (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h'')) *
          (PSc et TI z ⊗ₖ (1 : Matrix (strType q (doubledWord T₂.length)) (strType q (doubledWord T₂.length)) ℂ)) =
        (PSc et TI z ⊗ₖ (1 : Matrix (strType q (doubledWord T₂.length)) (strType q (doubledWord T₂.length)) ℂ)) *
          afterWord (numPassString (cP) TI) (PWs M xfer roots conj keep positive d hpc T₂ TI) h
            (fun h'' => stringChartU M xfer roots conj keep positive d lxfer hpc R T₂.length
              (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h''))

/-- The adjoint of a left-linear map from `𝒩` into a string is left-linear. -/
theorem leftLinStr_conjTranspose {TI : List (Cs.X pieceSort)}
    {a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ}
    (hLa : LeftLinStr (frobRegAlg R) (A := TI) (B := ([] : List (Cs.X pieceSort))) a) :
    LeftLinStr (frobRegAlg R) (A := ([] : List (Cs.X pieceSort))) (B := TI) aᴴ := by
  intro x
  have h := congrArg Matrix.conjTranspose (hLa (regAlgStar (frobRegAlg R) x))
  have hxx : leftMulR (frobRegAlg R) (regAlgStar (frobRegAlg R) (regAlgStar (frobRegAlg R) x)) =
      leftMulR (frobRegAlg R) x := by
    rw [← frobRegAlg_leftMulR_adj, ← frobRegAlg_leftMulR_adj, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    frobRegAlg_leftMulR_adj, hxx] at h
  exact h.symm

set_option maxHeartbeats 2000000 in
include hu hB in
/-- **Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a)**, from the product of the chart of `ι x` with
the placed projection of the arcs (`InsertProductTarget`) and the passage of that projection by the words
(`ArcProjPass`). -/
theorem lemma_15_76_of_pieceInputs (O : OuterOpening (shoreFamily M))
    (hP : InsertProductTarget M xfer roots conj keep positive d lxfer hpc R (u := u))
    (hEP : ArcProjPass M xfer roots conj keep positive d lxfer hpc R O) :
    Lemma1576Family M xfer roots conj keep positive d lxfer hpc hper R (u := u) O := by
  intro Sc hSc TI a ha hΘ κ hκ e et he hea het haa z hz T₁ T₂ x' hrun hT
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hbim := arcSystemM_printed_bimodule M xfer roots conj keep positive d lxfer hpc R (fun w hw => (hSc w hw).1) ha
  have hAP := arcSystemM_printed_liftPass M xfer roots conj keep positive d lxfer hpc R O hSc ha
  have harc := wordArcCoeff_holds M xfer roots conj keep positive d lxfer hpc R O hSc ha T₂
  refine ⟨hAP, fun x => ?_, ?_⟩
  · have hgap := gap_chart M xfer roots conj keep positive d lxfer hpc R hu hB TI T₂ a hbim.1 hbim.2 hΘ harc e T₁ x
    rw [insM_eq hc.2 T₁ TI T₂ a hκ hgap, ← hz]
    refine congrArg (fun Mt => κ • Mt) ?_
    have hEL : LeftLinStr (frobRegAlg R) (A := TI) (B := TI) (PSc et TI z) := by
      rw [hz]
      intro w
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hbim.2 w, Matrix.mul_assoc,
        leftLinStr_conjTranspose M xfer roots conj keep positive d lxfer hpc R hbim.2 w, Matrix.mul_assoc]
    exact hP hu hB e et he hea het T₁ TI T₂ hrun x z x' hT hEL (hEP hSc ha hz T₂)
  · intro hee hact K hprod x φ hφ hx hz' hF
    exact insVec_reading M xfer roots conj keep positive d lxfer hpc hper R hee hact K hprod x x' φ hφ hx hz' hF

end SymPlGH.Paper.Section15Steps
