module

public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Laws

/-!
# Lemma 15.76 (T3): the projection rule for a string of legs, with the numbering adjoined

The rule (L4) for the lifts of the objects of grade zero at the numbered bundles (Lemma 15.67, the projection rule
with the larger numbering): **the lift of every object of grade zero passes a realisable projection on
`𝒩 ⊗ (Vᵛ V)^n` that commutes with the two actions** (Lemma 15.76, the proof: a realisable projection on `T` that
commutes with the two actions is passed by the lifts, by the projection rule (15.relrule)).

* `stringLiftPassed_of_present`: from the presentation over the adjoined frame beside the string (the lift of a
  realisable map is realisable and commutes with the two actions, the restriction projection commutes with the two
  actions and its padding with the passages at the places, and the presentation carries the passages at the old places
  to the passage through `𝒩 ⊗ T`), at an adjoined frame of at least three numbers.

Paper: Lemma 15.76 (T3); Lemma 15.67 (the projection rule with the larger numbering); Lemmas 15.60, 15.72(iii);
Section 15.11, (L4).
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
open SymPlGH.Paper.Section15Steps.FrameChainRange (thetaPassOf adjoinedThetaPass)
open SymPlGH.Evaluation.Odd.Codes.FrameChain (newCellWord)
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
  {k : ℕ} {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "sA" => adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "TA" => adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs


set_option quotPrecheck false in
set_option hygiene false in
local notation "WI" => frameWordId (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs

set_option maxHeartbeats 1600000 in
/-- **The projection rule for a string of legs with the numbering adjoined** (Lemma 15.67, the projection rule with
the larger numbering; Lemma 15.76, the proof): at an adjoined frame of at least three numbers, given the presentation
over the adjoined frame beside the string `T = (Vᵛ V)^n` (`StringPresentRealisable`, `StringPresentActs`,
`StringRegProjRules`, `StringThetaCompress`), the lift of every bundle passes every realisable projection on
`𝒩 ⊗ T` that commutes with the two actions. -/
theorem stringLiftPassed_of_present {k' : ℕ} (h : O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) = k' + 1) (n : ℕ)
    (hG2 : StringPresentRealisable M xfer roots conj keep positive d lxfer hpc hper (Cs := Cs) O (doubledWord n))
    (hG3 : StringPresentActs M xfer roots conj keep positive d lxfer hpc R O (doubledWord n))
    (hG4 : StringRegProjRules M xfer roots conj keep positive d lxfer hpc R O (doubledWord n))
    (hG5 : StringThetaCompress M xfer roots conj keep positive d lxfer hpc R O (doubledWord n))
    {X : Matrix (Fin k × strType q (doubledWord n)) (Fin k × strType q (doubledWord n)) ℂ}
    (hX : StringRealisableProj M xfer roots conj keep positive d lxfer hpc hper R n X) :
    StringLiftPassed M xfer roots conj keep positive d lxfer hpc R n X := by
  intro B
  obtain ⟨⟨F, hFP, hPF, hFrr, hFl, hFr⟩, hXX, -, -⟩ := hX
  obtain ⟨c, hc, hR⟩ := hG2 F hFrr
  have hFlH : ∀ x, (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) * Fᴴ =
      Fᴴ * (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) := fun x => by
    have h' := congrArg Matrix.conjTranspose (hFl (frameStar Cs x))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← leftMulM_kronOne_conjTranspose,
      Matrix.conjTranspose_conjTranspose] at h'
    exact h'.symm
  have hFrH : ∀ z, listRightThrough M xfer roots conj keep positive d lxfer hpc (jointLegCarrier lxfer Wc (doubledWord n)) z * Fᴴ =
      Fᴴ * listRightThrough M xfer roots conj keep positive d lxfer hpc (jointLegCarrier lxfer Wc (doubledWord n)) z := fun z => by
    have h' := congrArg Matrix.conjTranspose (hFr (frameRightStar Cs z))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← listRightThrough_conjTranspose,
      Matrix.conjTranspose_conjTranspose] at h'
    exact h'.symm
  have hA := hG3 F hFl hFr hFP hFlH hFrH
  set J := stringPresentJ M xfer roots conj keep positive d lxfer hpc R O (doubledWord n) with hJdef
  set Q := stringRegProj M xfer roots conj keep positive d lxfer hpc R O (doubledWord n) with hQdef
  set F'' := stringPresentLift M xfer roots conj keep positive d lxfer hpc O (doubledWord n) F with hF''
  obtain ⟨hPW, hWP⟩ := regProj_wordProj (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs R
  have hPW' : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) * ((WI) ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) =
      (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, hPW, Matrix.one_mul]
  have hWP' : ((WI) ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) =
      (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, hWP, Matrix.one_mul]
  have hQF : Q * F'' = J * X * Jᴴ := by
    rw [hQdef, hF'', stringRegProj, stringPresentLift_mul, hPW', hPF, stringPresentLift_iota]
  have hFQ : F'' * Q = Q * F'' := by
    rw [hQdef, hF'', stringRegProj, stringPresentLift_mul, stringPresentLift_mul, hPW', Matrix.mul_assoc F, hWP', hFP]
  have hJi := stringPresentJ_iso M xfer roots conj keep positive d lxfer hpc R O (doubledWord n)
  have hEE : J * X * Jᴴ * (J * X * Jᴴ) = J * X * Jᴴ := by
    calc J * X * Jᴴ * (J * X * Jᴴ) = J * (X * ((Jᴴ * J) * (X * Jᴴ))) := by simp only [Matrix.mul_assoc]
      _ = J * X * Jᴴ := by rw [hJi, Matrix.one_mul, ← Matrix.mul_assoc X X, hXX, Matrix.mul_assoc]
  have hnat : (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
        oldPlaceThetaPassT M xfer roots conj keep positive d lxfer hpc O B (doubledWord n) l r) * ((1 : Matrix B.L B.L ℂ) ⊗ₖ (J * X * Jᴴ)) =
      ((J * X * Jᴴ) ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
          oldPlaceThetaPassT M xfer roots conj keep positive d lxfer hpc O B (doubledWord n) l r) := by
    refine (Matrix.sum_mul _ _ _).trans ((Finset.sum_congr rfl fun l _ => ?_).trans (Matrix.mul_sum _ _ _).symm)
    refine (Matrix.sum_mul _ _ _).trans ((Finset.sum_congr rfl fun r _ => ?_).trans (Matrix.mul_sum _ _ _).symm)
    unfold oldPlaceThetaPassT
    split_ifs with hc'
    · exact thetaPass_natural_place_restricted M xfer roots conj keep positive d B lxfer h _ _ _ _ _ _ Q hG4.1 (hG4.2 B)
        (J * X * Jᴴ) F'' c hc hR hA hFQ hQF hEE
    · rw [Matrix.zero_mul, Matrix.mul_zero]
  have key := stringCompress_natural J hJi _ X hnat
  rw [hG5 B] at key
  set N := numStringPass M xfer roots conj keep positive d lxfer hpc R B (doubledWord n) with hN
  set σ := (Equiv.prodAssoc B.L (Fin k) (strType q (doubledWord n))).symm with hσ
  have k2 : N * ((1 : Matrix B.L B.L ℂ) ⊗ₖ X).submatrix σ.symm σ.symm = (X ⊗ₖ (1 : Matrix B.L B.L ℂ)) * N := by
    calc N * ((1 : Matrix B.L B.L ℂ) ⊗ₖ X).submatrix σ.symm σ.symm
        = (N.submatrix id σ).submatrix id σ.symm * ((1 : Matrix B.L B.L ℂ) ⊗ₖ X).submatrix σ.symm σ.symm := by
          rw [Matrix.submatrix_submatrix]; simp
      _ = (N.submatrix id σ * ((1 : Matrix B.L B.L ℂ) ⊗ₖ X)).submatrix id σ.symm := Matrix.submatrix_mul_equiv _ _ _ _ _
      _ = ((X ⊗ₖ (1 : Matrix B.L B.L ℂ)) * N.submatrix id σ).submatrix id σ.symm := by rw [key]
      _ = (X ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix id (Equiv.refl _) * (N.submatrix id σ).submatrix (Equiv.refl _) σ.symm :=
          (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
      _ = (X ⊗ₖ (1 : Matrix B.L B.L ℂ)) * N := by rw [Matrix.submatrix_submatrix]; simp
  have hpu := (R.carrierPass_unitary (bundleJointCarrier lxfer Wc B)).1
  show liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d B (doubledWord n)) *
      afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B) X =
    (X ⊗ₖ (1 : Matrix B.L B.L ℂ)) * liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d B (doubledWord n))
  have hpp : ((bundleNumPass M xfer roots conj keep positive d lxfer hpc R B)ᴴ ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) *
      ((bundleNumPass M xfer roots conj keep positive d lxfer hpc R B) ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hpu, Matrix.one_mul, Matrix.one_kronecker_one]
  unfold afterCarrier
  calc liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d B (doubledWord n)) *
        (((bundleNumPass M xfer roots conj keep positive d lxfer hpc R B)ᴴ ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) *
          ((1 : Matrix B.L B.L ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          ((bundleNumPass M xfer roots conj keep positive d lxfer hpc R B) ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)))
        = N * ((1 : Matrix B.L B.L ℂ) ⊗ₖ X).submatrix σ.symm σ.symm *
          ((bundleNumPass M xfer roots conj keep positive d lxfer hpc R B) ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) := by
          rw [hN, numStringPass]; simp only [Matrix.mul_assoc]; rfl
    _ = (X ⊗ₖ (1 : Matrix B.L B.L ℂ)) * liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d B (doubledWord n)) := by
          rw [k2, hN, numStringPass, Matrix.mul_assoc, Matrix.mul_assoc, hpp, Matrix.mul_one]

end SymPlGH.Paper.Section15Steps
