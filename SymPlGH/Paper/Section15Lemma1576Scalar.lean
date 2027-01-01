module

public import SymPlGH.Paper.Section15PlaceBetweenRealisable
public import SymPlGH.Paper.Section15Lemma1570Printed
public import SymPlGH.Paper.Section15Lemma1572ClauseFourAtCells
public import SymPlGH.Paper.Section15PiecesT2_1572DualTransparent
public import SymPlGH.Paper.Section15PiecesT3_1572InsTailCut

/-!
# Lemma 15.76: the scalar of the arcs

* `arcSystemM_liftRealisable`: a system of labelled arcs cut by realisable central projections is a realisable map
  of lifts;
* `arcSystemM_scalar`: for such a system `arc`, not zero and cut by a minimal realisable central projection `k`,
  `arc^* arc = ϰ k` with `ϰ > 0` (the scalar law, Lemma 15.70).

Paper: Lemma 15.76; Lemma 15.70.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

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
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "JL" => jointLegCarrier lxfer Wc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LNR" => LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc



set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R

include positive in
/-- **The cut by a realisable map of `𝒩` on a string is realisable.** -/
theorem leftMulR_kron_liftRealisable {ι : Type} (Ms : List ι) {z : Fin k → ℂ}
    (hz : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (leftMulR (frobRegAlg R) z)) :
    LNR (JL (doubledWord Ms.length)) (JL (doubledWord Ms.length)) (Ls (doubledWord Ms.length)) (Ls (doubledWord Ms.length))
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord Ms.length)) (strType q (doubledWord Ms.length)) ℂ)) := by
  have h := placeBetween_realisable M xfer roots conj keep positive d lxfer hpc hper R [] [] [] Ms
    (liftNumberingRealisable_nil_of M xfer roots conj keep positive d lxfer hpc hper R hz)
  have e : placeBetween (cP) ([] : List ι) [] [] Ms
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)) =
      leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord Ms.length)) (strType q (doubledWord Ms.length)) ℂ) := by
    ext ⟨i, t⟩ ⟨j, t'⟩
    simp [placeBetween, numSplit, dwSplit, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rfl
  rw [e] at h
  exact h

include positive in
/-- **A system of labelled arcs cut by realisable central projections is a realisable map of lifts** (Lemma 15.76,
the scalar and the vector of the arcs): it is composed of cups of legs, of projections of pieces and of the
multiplications by realisable central projections, placed between strings. -/
theorem arcSystemM_liftRealisable {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ w, Sc w → NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (leftMulR (frobRegAlg R) w))
    {TI : List (Cs.X pieceSort)}
    {a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ}
    (ha : ArcSystemM (cP) (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) TI a) :
    LNR (JL (doubledWord 0)) (JL (doubledWord TI.length)) (Ls (doubledWord 0)) (Ls (doubledWord TI.length)) a :=
  arcSystemM_induction (Pa := fun {A B} f =>
      LNR (JL (doubledWord B.length)) (JL (doubledWord A.length)) (Ls (doubledWord B.length)) (Ls (doubledWord A.length)) f)
    (fun _ _ => chart_arc_real M xfer roots conj keep positive d lxfer hpc hper R)
    (fun _ _ hf hg => liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hf hg)
    (fun L A B Rw _ hf => placeBetween_realisable M xfer roots conj keep positive d lxfer hpc hper R L A B Rw hf)
    (fun x => pieceProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
    (fun Ms z hz => leftMulR_kron_liftRealisable M xfer roots conj keep positive d lxfer hpc hper R Ms (hSc z hz)) ha

/-- The adjoint on `𝒩` is an involution. -/
theorem frobRegAlg_star_star (x : Fin k → ℂ) :
    regAlgStar (frobRegAlg R) (regAlgStar (frobRegAlg R) x) = x := by
  have h : leftMulR (frobRegAlg R) (regAlgStar (frobRegAlg R) (regAlgStar (frobRegAlg R) x)) = leftMulR (frobRegAlg R) x := by
    rw [← frobRegAlg_leftMulR_adj, ← frobRegAlg_leftMulR_adj, Matrix.conjTranspose_conjTranspose]
  rw [← eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R) (regAlgStar (frobRegAlg R) (regAlgStar (frobRegAlg R) x)), h,
    eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R)]

/-- The adjoint of a right multiplication of `𝒩` is the right multiplication by `z^♯`. -/
theorem frobRegAlg_rightMulR_adj (z : Fin k → ℂ) :
    (rightMulR (frobRegAlg R) z)ᴴ = rightMulR (frobRegAlg R) (rightStar (frobRegAlg R) z) := by
  have h := numRightString_conjTranspose M xfer roots conj keep positive d lxfer hpc R 0 z
  simp only [numRightString] at h
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at h
  exact kron_one_unit_inj h

/-- `z ↦ z^♯` is an involution. -/
theorem frobRegAlg_rightStar_rightStar (z : Fin k → ℂ) :
    rightStar (frobRegAlg R) (rightStar (frobRegAlg R) z) = z := by
  change (rightMulR (frobRegAlg R) (rightStar (frobRegAlg R) z))ᴴ *ᵥ (frobRegAlg R).unit = z
  rw [← frobRegAlg_rightMulR_adj M xfer roots conj keep positive d lxfer hpc R, Matrix.conjTranspose_conjTranspose,
    rightMulR_mulVec_unit]

set_option maxHeartbeats 1000000 in
include positive in
/-- **The scalar of the arcs** (Lemma 15.76, with the scalar law Lemma 15.70): a nonzero system `arc` of labelled
arcs cut by realisable central projections, cut on the right by a minimal realisable central projection `k`, has
`arc^* arc = ϰ k` with `ϰ > 0`: `arc^* arc` is a positive semidefinite realisable map of `𝒩` commuting with the two
actions. -/
theorem arcSystemM_scalar {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ w, Sc w → RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R w)
    {TI : List (Cs.X pieceSort)}
    {a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ}
    (ha : ArcSystemM (cP) (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) TI a)
    {kk : Fin k → ℂ} (hk : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk)
    (hcut : a * (leftMulR (frobRegAlg R) kk ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) = a)
    (ha0 : a ≠ 0) :
    ∃ ϰ : ℝ, 0 < ϰ ∧ aᴴ * a = (ϰ : ℂ) • (leftMulR (frobRegAlg R) kk ⊗ₖ
      (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) := by
  have hreal := arcSystemM_liftRealisable M xfer roots conj keep positive d lxfer hpc hper R
    (fun w hw => (hSc w hw).2.2.2) ha
  have hT := liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
    (liftNumberingRealisable_adjoint M xfer roots conj keep positive d lxfer hpc hper R hreal) hreal
  set A : Matrix (Fin k) (Fin k) ℂ := (aᴴ * a).submatrix (fun i => (i, ())) (fun j => (j, ())) with hAdef
  have hTA : aᴴ * a = A ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ) := by
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    simp [hAdef, Matrix.kroneckerMap_apply]
  have hAr : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R A :=
    numberingRealisable_of_lift_nil M xfer roots conj keep positive d lxfer hpc hper R (by rw [← hTA]; exact hT)
  have hpsd : A.PosSemidef := (Matrix.posSemidef_conjTranspose_mul_self a).submatrix _
  obtain ⟨hRl, hLl⟩ := arcSystemM_printed_bimodule M xfer roots conj keep positive d lxfer hpc R
    (fun z hz => (hSc z hz).1) ha
  have hl : ∀ x, A * leftMulR (frobRegAlg R) x = leftMulR (frobRegAlg R) x * A := by
    intro x
    apply kron_one_unit_inj
    change (A * leftMulR (frobRegAlg R) x) ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ) =
      (leftMulR (frobRegAlg R) x * A) ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)
    rw [← Matrix.one_mul (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ),
      Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, ← hTA]
    set x' := regAlgStar (frobRegAlg R) x
    have hx' : (leftMulR (frobRegAlg R) x')ᴴ = leftMulR (frobRegAlg R) x := by
      rw [frobRegAlg_leftMulR_adj, frobRegAlg_star_star M xfer roots conj keep positive d lxfer hpc R]
    have e1 : aᴴ * a * (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) =
        aᴴ * ((leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord TI.length)) (strType q (doubledWord TI.length)) ℂ)) * a) := by
      rw [hLl x, Matrix.mul_assoc]
    have e2 : (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) * (aᴴ * a) =
        aᴴ * ((leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord TI.length)) (strType q (doubledWord TI.length)) ℂ)) * a) := by
      have h := hLl x'
      have h' := congrArg Matrix.conjTranspose h
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hx'] at h'
      rw [← Matrix.mul_assoc, ← h', Matrix.mul_assoc]
    rw [e1, e2]
  have hr : ∀ w, A * rightMulR (frobRegAlg R) w = rightMulR (frobRegAlg R) w * A := by
    intro w
    apply kron_one_unit_inj
    change (A * rightMulR (frobRegAlg R) w) ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ) =
      (rightMulR (frobRegAlg R) w * A) ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)
    rw [← Matrix.one_mul (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ),
      Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, ← hTA]
    have hRw : ∀ v, a * Nr 0 v = Nr TI.length v * a := fun v => by
      have h := hRl v
      rw [rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R v,
        rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R v] at h
      exact h
    set w' := rightStar (frobRegAlg R) w
    have e1 : aᴴ * a * Nr 0 w = aᴴ * (Nr TI.length w * a) := by rw [Matrix.mul_assoc, hRw w]
    have e2 : Nr 0 w * (aᴴ * a) = aᴴ * (Nr TI.length w * a) := by
      have h' := congrArg Matrix.conjTranspose (hRw w')
      simp only [Matrix.conjTranspose_mul, numRightString_conjTranspose] at h'
      rw [frobRegAlg_rightStar_rightStar M xfer roots conj keep positive d lxfer hpc R] at h'
      rw [← Matrix.mul_assoc, h', Matrix.mul_assoc]
    exact e1.trans e2.symm
  obtain ⟨x, hx, -, -, ω, hω, hxk, -⟩ := lemma_15_70_printed_core M xfer roots conj keep positive d hpc lxfer Cs R
    (printedFamily_realisableEndos M xfer roots conj keep positive d lxfer hpc hper R)
    (minimalRealisable_frob M xfer roots conj keep positive d lxfer hpc hper R hk) (Or.inr hAr) hpsd hl hr
  have hmain : aᴴ * a = (ω : ℂ) • (leftMulR (frobRegAlg R) kk ⊗ₖ
      (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) := by
    calc aᴴ * a = aᴴ * a * (leftMulR (frobRegAlg R) kk ⊗ₖ
          (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) := by rw [Matrix.mul_assoc, hcut]
      _ = (A * leftMulR (frobRegAlg R) kk) ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ) := by
          rw [hTA, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = _ := by
          rw [hx, ← leftMulR_regAlgProd (frobRegAlg R) (frobRegAlg_assoc R), hxk, leftMulR_smul',
            Matrix.smul_kronecker]
  refine ⟨ω, lt_of_le_of_ne hω ?_, hmain⟩
  intro h0
  apply ha0
  rw [← h0, Complex.ofReal_zero, zero_smul] at hmain
  exact Matrix.conjTranspose_mul_self_eq_zero.mp hmain

end SymPlGH.Paper.Section15Steps
