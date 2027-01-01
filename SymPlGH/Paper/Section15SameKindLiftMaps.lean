module

public import SymPlGH.Paper.Section15SameKindAlgebra
public import SymPlGH.Paper.Section15SameKindRightIndex
public import SymPlGH.Paper.Section15PlaceBetweenRealisable
public import SymPlGH.Paper.Section15Lemma1576Scalar
public import SymPlGH.Paper.Section15PiecesChartArcReal
public import SymPlGH.Paper.Section15PiecesChartArcProj

/-!
# Lemma 15.75 (T2e): maps of the lifts between strings

A **map of the lifts** from `𝒩 ⊗ (Vᵛ V)^m` to `𝒩 ⊗ (Vᵛ V)^n` (`StringLiftMap`): realisable, commuting with the left
actions and intertwining the right actions of `𝒩`, and passed by the lift of every object of grade zero. On one string
these are the maps `StringLiftOp`.

* `StringLiftMap.mul`, `StringLiftMap.adjoint`, `StringLiftMap.cast`: composites, adjoints and readings along equal
  lengths;
* `StringLiftMap.placeBetween`: **a map of the lifts placed between two strings is a map of the lifts**;
* `stringLiftMap_cup`: **the cup of a doubled wire is a map of the lifts**.

Paper: Lemma 15.75 (T2e), *closures in any order*: the lifts passing the cups and the caps of the pieces; Lemma 15.76.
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
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SLO" => StringLiftOp M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cZ" Z:max => R.carrierPass (bundleJointCarrier lxfer Wc Z)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρS" Z:max n:max => bundlePassB M xfer roots conj keep positive d Z (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "JL" => jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

/-- **A map of the lifts between strings**: a realisable map from `𝒩 ⊗ (Vᵛ V)^m` to `𝒩 ⊗ (Vᵛ V)^n` commuting with the
left actions and intertwining the right actions of `𝒩`, passed by the lift of every object of grade zero. -/
def StringLiftMap (n m : ℕ) (f : Matrix (Fin k × (DWn) n) (Fin k × (DWn) m) ℂ) : Prop :=
  LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (JL (doubledWord m)) (JL (doubledWord n)) (Ls (doubledWord m)) (Ls (doubledWord n)) f ∧
    (∀ x, (LA x ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ)) * f = f * (LA x ⊗ₖ (1 : Matrix ((DWn) m) ((DWn) m) ℂ))) ∧
    (∀ w, f * Nr m w = Nr n w * f) ∧
    ∀ Z : LiftObj M xfer roots conj keep positive d hpc, LiftPasses (cZ Z) (ρS Z n) (ρS Z m) f

/-- On one string, the maps of the lifts are the maps `StringLiftOp`. -/
theorem stringLiftMap_iff (n : ℕ) (X : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ) :
    StringLiftMap M xfer roots conj keep positive d lxfer hpc hper R n n X ↔ SLO n X :=
  Iff.rfl

/-- **Composites of maps of the lifts are maps of the lifts.** -/
theorem StringLiftMap.mul {n m p : ℕ} {f : Matrix (Fin k × (DWn) n) (Fin k × (DWn) m) ℂ}
    {g : Matrix (Fin k × (DWn) m) (Fin k × (DWn) p) ℂ}
    (hf : StringLiftMap M xfer roots conj keep positive d lxfer hpc hper R n m f)
    (hg : StringLiftMap M xfer roots conj keep positive d lxfer hpc hper R m p g) :
    StringLiftMap M xfer roots conj keep positive d lxfer hpc hper R n p (f * g) := by
  refine ⟨liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hf.1 hg.1, fun x => ?_,
    fun w => ?_, fun Z => (hf.2.2.2 Z).mul (R.carrierPass_unitary _).2 (hg.2.2.2 Z)⟩
  · rw [← Matrix.mul_assoc, hf.2.1 x, Matrix.mul_assoc, hg.2.1 x, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hg.2.2.1 w, ← Matrix.mul_assoc, hf.2.2.1 w, Matrix.mul_assoc]

/-- **Adjoints of maps of the lifts are maps of the lifts.** -/
theorem StringLiftMap.adjoint {n m : ℕ} {f : Matrix (Fin k × (DWn) n) (Fin k × (DWn) m) ℂ}
    (hf : StringLiftMap M xfer roots conj keep positive d lxfer hpc hper R n m f) :
    StringLiftMap M xfer roots conj keep positive d lxfer hpc hper R m n fᴴ := by
  refine ⟨liftNumberingRealisable_adjoint M xfer roots conj keep positive d lxfer hpc hper R hf.1, fun x => ?_,
    fun w => ?_, fun Z => (hf.2.2.2 Z).adjoint (bundlePassB_unitary M xfer roots conj keep positive d Z _)
      (bundlePassB_unitary M xfer roots conj keep positive d Z _)⟩
  · have hx : (LA (regAlgStar (frobRegAlg R) x))ᴴ = LA x := by
      rw [frobRegAlg_leftMulR_adj, frobRegAlg_star_star M xfer roots conj keep positive d lxfer hpc R]
    have h := congrArg Matrix.conjTranspose (hf.2.1 (regAlgStar (frobRegAlg R) x))
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hx] at h
    exact h.symm
  · have h := congrArg Matrix.conjTranspose (hf.2.2.1 (rightStar (frobRegAlg R) w))
    simp only [Matrix.conjTranspose_mul, numRightString_conjTranspose,
      frobRegAlg_rightStar_rightStar M xfer roots conj keep positive d lxfer hpc R] at h
    exact h.symm

/-- **A map of the lifts read along equal lengths is a map of the lifts.** -/
theorem StringLiftMap.cast {n n' m m' : ℕ} (hn : n = n') (hm : m = m')
    {f : Matrix (Fin k × (DWn) n) (Fin k × (DWn) m) ℂ}
    (hf : StringLiftMap M xfer roots conj keep positive d lxfer hpc hper R n m f) :
    StringLiftMap M xfer roots conj keep positive d lxfer hpc hper R n' m'
      (f.submatrix (Prod.map id (Equiv.cast (congrArg (DWn) hn.symm)))
        (Prod.map id (Equiv.cast (congrArg (DWn) hm.symm)))) := by
  subst hn
  subst hm
  have e : f.submatrix (Prod.map id (Equiv.cast (congrArg (DWn) (rfl : n = n).symm)))
      (Prod.map id (Equiv.cast (congrArg (DWn) (rfl : m = m).symm))) = f := by
    ext a b
    rfl
  rw [e]
  exact hf

/-- **A map of the lifts placed between two strings is a map of the lifts.** -/
theorem StringLiftMap.placeBetween {κ : Type} (L A B Rw : List κ)
    {f : Matrix (Fin k × (DWn) A.length) (Fin k × (DWn) B.length) ℂ}
    (hf : StringLiftMap M xfer roots conj keep positive d lxfer hpc hper R A.length B.length f) :
    StringLiftMap M xfer roots conj keep positive d lxfer hpc hper R (L ++ (A ++ Rw)).length (L ++ (B ++ Rw)).length
      (placeBetween (cP) L A B Rw f) := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hLR := leftMulR_rightMulR_comm (frobRegAlg R) (frobRegAlg_assoc R)
  have hcL : ∀ (y : κ) (x w : Fin k → ℂ), numPassString (cP) [y] *
        (LA x ⊗ₖ (1 : Matrix (strType q (doubledWord [y].length)) (strType q (doubledWord [y].length)) ℂ)) *
          (numPassString (cP) [y])ᴴ *
        ((1 : Matrix (strType q (doubledWord [y].length)) (strType q (doubledWord [y].length)) ℂ) ⊗ₖ
          rightMulR (frobRegAlg R) w) =
      ((1 : Matrix (strType q (doubledWord [y].length)) (strType q (doubledWord [y].length)) ℂ) ⊗ₖ
          rightMulR (frobRegAlg R) w) *
        (numPassString (cP) [y] *
        (LA x ⊗ₖ (1 : Matrix (strType q (doubledWord [y].length)) (strType q (doubledWord [y].length)) ℂ)) *
          (numPassString (cP) [y])ᴴ) := by
    intro y x w
    rw [← carrierPass_jointLeg_eq M xfer roots conj keep positive d lxfer hpc _ R [y]]
    exact carrierPass_leftMul_conj_comm R _ x w
  have hfR : RightLinStr (cP) (frobRegAlg R) (A := A) (B := B) f := by
    intro w
    rw [rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R w,
      rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R w]
    exact hf.2.2.1 w
  refine ⟨placeBetween_realisable M xfer roots conj keep positive d lxfer hpc hper R L A B Rw hf.1,
    LeftLinStr.placeBetween hc (fun x w => carrierPass_leftMul_conj_comm R _ x w) L Rw hf.2.1, fun w => ?_,
    ArcPassLift.placeBetween M xfer roots conj keep positive d lxfer hpc _ R L Rw (fun Z => hf.2.2.2 Z)⟩
  have h := hfR.placeBetween hc hLR hcL L Rw w
  rw [rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R w,
    rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R w] at h
  exact h

/-- **The cup of a doubled wire is a map of the lifts** (Lemma 15.76, the cups of the legs pass the lifts and `𝒩`). -/
theorem stringLiftMap_cup :
    StringLiftMap M xfer roots conj keep positive d lxfer hpc hper R 2 0
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q)) := by
  refine ⟨chart_arc_real M xfer roots conj keep positive d lxfer hpc hper R, fun x => ?_,
    chart_arc_cup_right M xfer roots conj keep positive d lxfer hpc R,
    fun Z => ArcPassLift.cup M xfer roots conj keep positive d lxfer hpc _ R () () Z⟩
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

end SymPlGH.Paper.Section15Steps
