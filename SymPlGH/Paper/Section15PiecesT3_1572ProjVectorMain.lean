module

public import SymPlGH.Paper.Section15PiecesChartArcPieces
public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Holds
public import SymPlGH.Paper.Section15PiecesT3_1572ProjVectorLift
public import SymPlGH.Paper.Section15PiecesLiftGenerators
public import SymPlGH.Paper.Section15StepsLiftsSandwichRealisable
public import SymPlGH.Paper.Section15PiecesChartArcBendPass
public import SymPlGH.Paper.Section15PiecesChartArcBendHom
public import SymPlGH.Paper.Section15PiecesChartArcBendWire

/-!
# Lemma 15.76 (T3): the half-closed chart Gram of a realisable operator on a string is a map of the lifts

For an operator `F` on the string `𝒩 ⊗ (Vᵛ V)^n` that is realisable, commutes with the left actions and is passed
by the lifts, and a cup `c` of `(Vᵛ V)^n` with a dual strand (`StringCupData`), the half-closed chart Gram
`ptr((1 ⊗ B)^* F)` is `(1 ⊗ D)^* (F ⊗ 1) (1 ⊗ c)` for `D = (B ⊗ 1)(1 ⊗ c)`, a composite of maps of the lifts:

* `StringCupData n`: a cup of the string, the indicator of a bijection with a dual strand;
* `stringHalfGram_eq_cup`: the half-closed Gram as the composite;
* `isWordLiftMap_stringHalfGram_of_cup`: **the half-closed Gram is a map of the lifts**.

Paper: Lemma 15.76 (T3); Lemma 15.75 (T2e), the proof, *two spaces*: the vector of an operator passed by the lifts
is a map of the lifts.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZA" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

local notation "DW" => strType q [false, true]

open SymPlGH.Paper.Section15Steps.StrandPass
open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

open SymPlGH.Paper.Section15Steps.StrandPass
open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

local notation "Yn" => fun n => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "JL" => jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "wc" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WW" => wordWC M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => stringActArray M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "σY" Z:max n:max => (bundlePassB M xfer roots conj keep positive d Z (doubledWord n))ᴴ

set_option quotPrecheck false in
set_option hygiene false in
local notation "σW" Z:max n:max => wordZCross M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n) Z

/-- **A cup of the string of `n` doubled wires** with a dual strand (Lemma 15.76, the proof; (15.cuppass), (L1)): a
strand `Y′` with a carrier, a wire and the passages of the bundles through it, and a vector `c` of
`(Vᵛ V)^n ⊗ Y′` that is a map of carriers from the empty string, realisable, passed by every bundle, the indicator of a bijection
of `Y′` with the string. -/
structure StringCupData (n : ℕ) where
  Y' : Type
  [fin : Fintype Y']
  [dec : DecidableEq Y']
  U' : (Fp).Carrier Y'
  W' : WordChart (FramedCyclicPresentation.localPalette D period) Y'
  wire : W'.Realisable W' 1
  τ : ∀ Z : LiftObj M xfer roots conj keep positive d hpc, Matrix (Z.L × Y') (Y' × Z.L) ℂ
  τ_unitary : ∀ Z, (τ Z)ᴴ * τ Z = 1 ∧ τ Z * (τ Z)ᴴ = 1
  c : Matrix (strType q (doubledWord n) × Y') Unit ℂ
  e : Y' ≃ strType q (doubledWord n)
  hc : ∀ y t, c (y, t) () = if y = e t then 1 else 0
  hom : FrobCodeFamily.Carrier.Hom (JL []) ((JL (doubledWord n)).tensor U') c
  real : (Ls []).Realisable ((Ls (doubledWord n)).tensor W') c
  passed : ∀ Z, Passed (wordZCross M xfer roots conj keep positive d hpc [] Z) (prodPass (σY Z n) (τ Z)) c

attribute [instance] StringCupData.fin StringCupData.dec

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) (hper : 2 < period)

include conj keep positive in
/-- **The half-closed chart Gram of an operator passed by the lifts is a map of the lifts** (Lemma 15.75 (T2e), *two
spaces*; Lemma 15.76): for an operator `F` on `𝒩 ⊗ (Vᵛ V)^n`, realisable, commuting with the left actions and passed by
every bundle, a cup `c` of the string, and the action `D = (B ⊗ 1)(1 ⊗ c)` of the word bent around the cup,
`ptr((1 ⊗ B)^* F) = (1 ⊗ D)^* (F ⊗ 1)(1 ⊗ c)` is a map of the lifts. -/
theorem isWordLiftMap_stringHalfGram_of_cup {n : ℕ} (Cd : StringCupData M xfer roots conj keep positive d lxfer hpc n)
    {F : Matrix (Fin k × (Yn) n) (Fin k × (Yn) n) ℂ}
    (hFR : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (JL (doubledWord n))
      (JL (doubledWord n)) (Ls (doubledWord n)) (Ls (doubledWord n)) F)
    (hFL : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((Yn) n) ((Yn) n) ℂ)) * F =
      F * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((Yn) n) ((Yn) n) ℂ)))
    (hFP : ∀ Z, LPassed M xfer roots conj keep positive d lxfer hpc R Z (σY Z n) (σY Z n) F) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (stringHalfGram M xfer roots conj keep positive d hpc n F) := by
  have hDhom := chart_arc_bend_hom (wc (zw n)) (JL (doubledWord n)) Cd.U' (JL [])
    (jointLeg_nil_block M xfer roots conj keep positive d lxfer hpc (partCFamily M xfer roots conj keep positive d hpc))
    (stringActArray_jointHom M xfer roots conj keep positive d lxfer hpc n) Cd.hom
  have hDreal := chart_arc_bend_wire_smul (wordWC_wire M xfer roots conj keep positive d hpc (zw n))
    (legString_wire (M := M) C positive (doubledWord n)) Cd.wire
    (stringActArray_realisable M xfer roots conj keep positive d lxfer hpc n) Cd.real
  have hDpass := fun Z : LiftObj M xfer roots conj keep positive d hpc => chart_arc_bend_passed
    (chart_arc_z_nil M xfer roots conj keep positive d hpc Z)
    (stringActArray_passed M xfer roots conj keep positive d lxfer hpc Z n) (Cd.passed Z)
  have hE := chart_arc_half_gram M xfer roots conj keep positive d hpc (n := n) F Cd.c Cd.e Cd.hc
  refine isWordLiftMap_of_lPassed M xfer roots conj keep positive d lxfer hpc R hper ?_ ?_ ?_
  · rw [hE]
    have hW := legString_wire (M := M) C positive (doubledWord n)
    have hc := liftNumberingRealisable_one_kron_hom M xfer roots conj keep positive d lxfer hpc hper R Cd.hom Cd.real
    have hF2 := liftNumberingRealisable_kron_one M xfer roots conj keep positive d lxfer hpc hper R Cd.U' hW hW Cd.wire hFR
    obtain ⟨c₁, hc₁, hD⟩ := hDreal
    have hD1 := liftNumberingRealisable_one_kron_hom M xfer roots conj keep positive d lxfer hpc hper R
      (carrierHom_smul M xfer roots conj keep positive d lxfer hpc hDhom c₁) hD
    have hD2 := liftNumberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R hD1 (inv_ne_zero hc₁)
    rw [Matrix.kronecker_smul, smul_smul, inv_mul_cancel₀ hc₁, one_smul] at hD2
    exact liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
      (liftNumberingRealisable_adjoint M xfer roots conj keep positive d lxfer hpc hper R hD2)
      (liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hF2 hc)
  · intro z
    rw [← stringHalfGram_mul_leftMul, ← hFL, stringHalfGram_leftMul]
  · intro Z
    rw [hE]
    have hu := bundlePassB_unitary M xfer roots conj keep positive d Z (doubledWord n)
    have hσ : (σY Z n)ᴴ * σY Z n = 1 ∧ σY Z n * (σY Z n)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]; exact ⟨hu.2, hu.1⟩
    have hp := prodPass_unitary hσ (Cd.τ_unitary Z)
    have hW := wordZCross_unitary M xfer roots conj keep positive d lxfer hpc (zw n) Z
    have h1 := LPassed.of_one_kron M xfer roots conj keep positive d lxfer hpc R (Cd.passed Z)
    have h2 := LPassed.kron_one M xfer roots conj keep positive d lxfer hpc R (Cd.τ Z) (hFP Z)
    have h3 := (LPassed.of_one_kron M xfer roots conj keep positive d lxfer hpc R (hDpass Z)).conjTranspose
      M xfer roots conj keep positive d lxfer hpc R hW hp
    exact (h1.mul M xfer roots conj keep positive d lxfer hpc R h2).mul M xfer roots conj keep positive d lxfer hpc R h3

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

/-- **The vector of a realisable projection on a string of pieces, cut by the piece string, is a map of the lifts**
(Lemma 15.76, the proof; Lemma 15.75 (T2e), *two spaces*): for a realisable projection `X` on `𝒩 ⊗ (Vᵛ V)^n` commuting
with the two actions and passed by the lifts, and a cup of the string, the half-closed chart Gram of `T X T` is a map of
the lifts, `T` the piece string, itself a realisable projection passed by the lifts (15.relrule). -/
theorem chart_arc_a2 (O : OuterOpening (shoreFamily M)) (xs : List (Cs.X pieceSort))
    (Cd : StringCupData M xfer roots conj keep positive d lxfer hpc xs.length)
    {X : Matrix (Fin k × (Yn) xs.length) (Fin k × (Yn) xs.length) ℂ}
    (hX : StringRealisableProj M xfer roots conj keep positive d lxfer hpc hper R xs.length X)
    (hpass : StringLiftPassed M xfer roots conj keep positive d lxfer hpc R xs.length X) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (stringHalfGram M xfer roots conj keep positive d hpc xs.length (Ps xs * X * Ps xs)) := by
  have hP := chart_arc_piece_proj M xfer roots conj keep positive d lxfer hpc hper R xs
  have hp := stringLiftPassed_holds M xfer roots conj keep positive d lxfer hpc hper R O
    ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ _ hP
  refine isWordLiftMap_stringHalfGram_of_cup M xfer roots conj keep positive d lxfer hpc R hper Cd ?_ ?_ ?_
  · exact liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
      (liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hP.1 hX.1) hP.1
  · intro z
    rw [← Matrix.mul_assoc _ _ (Ps xs), ← Matrix.mul_assoc _ _ X, hP.2.2.1 z,
      Matrix.mul_assoc (Ps xs) _ X, hX.2.2.1 z, ← Matrix.mul_assoc (Ps xs) X,
      Matrix.mul_assoc (Ps xs * X) _ (Ps xs), hP.2.2.1 z, ← Matrix.mul_assoc]
  · intro Z
    have p := lPassed_of_stringLiftPassed M xfer roots conj keep positive d lxfer hpc R hp Z
    have x := lPassed_of_stringLiftPassed M xfer roots conj keep positive d lxfer hpc R hpass Z
    exact p.mul M xfer roots conj keep positive d lxfer hpc R (x.mul M xfer roots conj keep positive d lxfer hpc R p)

end SymPlGH.Paper.Section15Steps
