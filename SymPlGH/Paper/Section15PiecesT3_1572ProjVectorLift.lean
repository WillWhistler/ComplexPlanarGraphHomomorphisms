module

public import SymPlGH.Paper.Section15PiecesT3_1572ProjVectorAct
public import SymPlGH.Paper.Section15PiecesT2_1572T2cPass
public import SymPlGH.Paper.Section15PiecesChartRightRestrict
public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsWord

/-!
# Lemma 15.76 (T3): maps of lifts between strands passed by the lift of a bundle

For passages `σ` of strands `T` through the bundle of `Z` (from `T ⊗ Z̲` to `Z̲ ⊗ T`) and a map `f` from `𝒩 ⊗ T` to
`𝒩 ⊗ T′`, **`f` is passed by the lift of `Z`** (`LPassed`) when `(1 ⊗ σ′)(f ⊗ 1_Z) = (1_Z ⊗_𝒩 f)(1 ⊗ σ)`, the
condition on the maps of the lifts of words (Lemma 15.75), read for arbitrary strands.

* `LPassed.mul`, `LPassed.of_one_kron`, `LPassed.conjTranspose`, `LPassed.kron_one`: composites, maps beside the
  identity of `𝒩` passed by the bundle, adjoints, maps beside an identity strand;
* `lPassed_of_stringLiftPassed`: the passage of an operator on a string by the lifts (15.relrule) in this form;
* `numberedRight_comm_of_liftNumberingRealisable`: a realisable map of lifts commutes with the right actions through
  the passages.

Paper: Lemma 15.76 (T3); Lemma 15.75 (T2e), the proof; Lemmas 15.57, 15.67.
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => carriedPast M xfer roots conj keep positive d lxfer hpc R

section Passed

variable (Z : LiftObj M xfer roots conj keep positive d hpc)
  {T T' T'' Bs : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype T''] [DecidableEq T'']
  [Fintype Bs] [DecidableEq Bs]

/-- **A map of lifts between strands passed by the lift of `Z`**: for passages `σ`, `σ′` of the strands through the
bundle of `Z`, `(1 ⊗ σ′)(f ⊗ 1_Z) = (1_Z ⊗_𝒩 f)(1 ⊗ σ)` (Lemma 15.75). -/
def LPassed (σ : Matrix (Z.L × T) (T × Z.L) ℂ) (σ' : Matrix (Z.L × T') (T' × Z.L) ℂ)
    (f : Matrix (Fin k × T') (Fin k × T) ℂ) : Prop :=
  liftStrandPass (k := k) σ' * (f ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) = CP (bc Z) f * liftStrandPass (k := k) σ

variable {Z}

/-- **Composites of passed maps are passed.** -/
theorem LPassed.mul {σ : Matrix (Z.L × T) (T × Z.L) ℂ} {σ' : Matrix (Z.L × T') (T' × Z.L) ℂ}
    {σ'' : Matrix (Z.L × T'') (T'' × Z.L) ℂ} {f : Matrix (Fin k × T') (Fin k × T) ℂ}
    {g : Matrix (Fin k × T'') (Fin k × T') ℂ} (hf : LPassed M xfer roots conj keep positive d lxfer hpc R Z σ σ' f)
    (hg : LPassed M xfer roots conj keep positive d lxfer hpc R Z σ' σ'' g) :
    LPassed M xfer roots conj keep positive d lxfer hpc R Z σ σ'' (g * f) := by
  unfold LPassed at *
  have e : (g * f) ⊗ₖ (1 : Matrix Z.L Z.L ℂ) = (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * (f ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [carriedPast_mul, e, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hf, Matrix.mul_assoc]

/-- **A map of strands beside the identity of `𝒩`, passed by the bundle, is passed by the lift.** -/
theorem LPassed.of_one_kron {σ : Matrix (Z.L × T) (T × Z.L) ℂ} {σ' : Matrix (Z.L × T') (T' × Z.L) ℂ}
    {h : Matrix T' T ℂ} (hh : Passed σ σ' h) :
    LPassed M xfer roots conj keep positive d lxfer hpc R Z σ σ' ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ h) := by
  unfold LPassed
  rw [carriedPast_one_kron]
  have e := (passed_iff σ σ' h).mp hh
  ext ⟨⟨i, z⟩, t'⟩ ⟨⟨j, t⟩, z'⟩
  have e1 := congrFun (congrFun e (z, t')) (t, z')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply] at e1
  simp only [liftStrandPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e1 ⊢
  rw [hh z t' t z']

/-- **Adjoints of passed maps are passed**, by the adjoint passages, for unitary passages. -/
theorem LPassed.conjTranspose {σ : Matrix (Z.L × T) (T × Z.L) ℂ} {σ' : Matrix (Z.L × T') (T' × Z.L) ℂ}
    {f : Matrix (Fin k × T') (Fin k × T) ℂ} (hσ : σᴴ * σ = 1 ∧ σ * σᴴ = 1) (hσ' : σ'ᴴ * σ' = 1 ∧ σ' * σ'ᴴ = 1)
    (hf : LPassed M xfer roots conj keep positive d lxfer hpc R Z σ σ' f) :
    LPassed M xfer roots conj keep positive d lxfer hpc R Z σ' σ fᴴ := by
  unfold LPassed at *
  have hL := liftStrandPass_unitary (k := k) σ hσ.1 hσ.2
  have hL' := liftStrandPass_unitary (k := k) σ' hσ'.1 hσ'.2
  have a := congrArg Matrix.conjTranspose hf
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    carriedPast_conjTranspose] at a
  calc liftStrandPass (k := k) σ * (fᴴ ⊗ₖ (1 : Matrix Z.L Z.L ℂ))
      = liftStrandPass (k := k) σ * ((fᴴ ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) *
          ((liftStrandPass (k := k) σ')ᴴ * liftStrandPass (k := k) σ')) := by rw [hL'.1, Matrix.mul_one]
    _ = liftStrandPass (k := k) σ * ((fᴴ ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * (liftStrandPass (k := k) σ')ᴴ) *
          liftStrandPass (k := k) σ' := by simp only [Matrix.mul_assoc]
    _ = liftStrandPass (k := k) σ * ((liftStrandPass (k := k) σ)ᴴ * CP (bc Z) fᴴ) * liftStrandPass (k := k) σ' := by
          rw [a]
    _ = CP (bc Z) fᴴ * liftStrandPass (k := k) σ' := by
          rw [← Matrix.mul_assoc (liftStrandPass (k := k) σ), hL.2, Matrix.one_mul]

/-- **A passed map beside an identity strand is passed** by the passages through the products. -/
theorem LPassed.kron_one {σ : Matrix (Z.L × T) (T × Z.L) ℂ} {σ' : Matrix (Z.L × T') (T' × Z.L) ℂ}
    {f : Matrix (Fin k × T') (Fin k × T) ℂ} (τ : Matrix (Z.L × Bs) (Bs × Z.L) ℂ)
    (hf : LPassed M xfer roots conj keep positive d lxfer hpc R Z σ σ' f) :
    LPassed M xfer roots conj keep positive d lxfer hpc R Z (prodPass σ τ) (prodPass σ' τ)
      ((f ⊗ₖ (1 : Matrix Bs Bs ℂ)).submatrix (Equiv.prodAssoc (Fin k) T' Bs).symm (Equiv.prodAssoc (Fin k) T Bs).symm) := by
  unfold LPassed at *
  rw [carriedPast_kron_assoc]
  ext ⟨⟨i, z⟩, ⟨t', b⟩⟩ ⟨⟨j, ⟨t, b₀⟩⟩, z₀⟩
  have hf' := fun z₂ => congrFun (congrFun hf ((i, z), t')) ((j, t), z₂)
  simp only [liftStrandPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, prodPass_apply] at hf' ⊢
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at hf' ⊢
  have e : ∀ (u : T' → Z.L → ℂ) (v : Z.L → ℂ) (w : T' → ℂ),
      ∑ x, (∑ z₁, u x z₁ * v z₁) * w x = ∑ z₁, (∑ x, u x z₁ * w x) * v z₁ := by
    intro u v w
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e (fun x z₁ => σ' (z, t') (x, z₁)) (fun z₁ => τ (z₁, b) (b₀, z₀)) (fun x => f (i, x) (j, t))]
  simp only [hf', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Passed

section Right

variable (hper : 2 < period) {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **A realisable map of lifts commutes with the right actions through the passages** (Lemma 13.28): its list
extension commutes with the right actions of the list algebra, which restrict to the numbered right actions. -/
theorem numberedRight_comm_of_liftNumberingRealisable {V : (Fp).Carrier Y} {V' : (Fp).Carrier Y'}
    {W : WordChart (FramedCyclicPresentation.localPalette D period) Y}
    {W' : WordChart (FramedCyclicPresentation.localPalette D period) Y'} {T : Matrix (Fin k × Y') (Fin k × Y) ℂ}
    (hT : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R V V' W W' T) (z : Fin k → ℂ) :
    T * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) z =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V') z * T := by
  obtain ⟨F, hFc, hF, -, -, hFrt⟩ := hT
  have hP : (R.ι * R.ιᴴ) * R.ι = R.ι := by rw [Matrix.mul_assoc, R.iso, Matrix.mul_one]
  have hi : (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * T = F * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    have e1 := congrArg (· * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ))) hF
    simp only at e1
    rw [Matrix.mul_assoc _ (R.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, R.iso, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one, ← hFc,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hP, Matrix.one_mul] at e1
    exact e1.symm
  have he : (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * (T * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) z) =
      (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * (SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V') z * T) := by
    rw [← Matrix.mul_assoc, hi, Matrix.mul_assoc, chart_list_pass_restrict R V z, ← Matrix.mul_assoc,
      show frameRight Cs V (R.ι *ᵥ z) = listRightThrough M xfer roots conj keep positive d lxfer hpc V (R.ι *ᵥ z) from rfl,
      ← hFrt, Matrix.mul_assoc, ← hi, ← Matrix.mul_assoc, ← Matrix.mul_assoc, chart_list_pass_restrict R V' z]
    rfl
  simpa only [iso_cancel (kronOne_iso R.iso Y')] using congrArg (fun X => (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ))ᴴ * X) he

end Right

section Words

variable (hper : 2 < period)

/-- **The passage of an operator on a string by the lifts** (15.relrule), in the form of passed maps: the passage of
`Z̲` through the string read backwards. -/
theorem lPassed_of_stringLiftPassed {n : ℕ} {X : Matrix (Fin k × strType q (doubledWord n)) (Fin k × strType q (doubledWord n)) ℂ}
    (hX : StringLiftPassed M xfer roots conj keep positive d lxfer hpc R n X) (Z : LiftObj M xfer roots conj keep positive d hpc) :
    LPassed M xfer roots conj keep positive d lxfer hpc R Z (bundlePassB M xfer roots conj keep positive d Z (doubledWord n))ᴴ
      (bundlePassB M xfer roots conj keep positive d Z (doubledWord n))ᴴ X := by
  have h := hX Z
  have hu := bundlePassB_unitary M xfer roots conj keep positive d Z (doubledWord n)
  have hS := liftStrandPass_unitary (k := k) _ hu.1 hu.2
  have ht : liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d Z (doubledWord n))ᴴ =
      (liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d Z (doubledWord n)))ᴴ := by
    unfold liftStrandPass
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  unfold LPassed
  rw [ht]
  set S := liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d Z (doubledWord n))
  change S * CP (bc Z) X = (X ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * S at h
  calc Sᴴ * (X ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) = Sᴴ * ((X ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * S) * Sᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hS.2, Matrix.mul_one]
    _ = CP (bc Z) X * Sᴴ := by rw [← h, ← Matrix.mul_assoc, hS.1, Matrix.one_mul]

/-- **A map of the lifts of words, from its parts**: realisable, commuting with the left actions and passed by the
lift of every object of grade zero in the form of passed maps. -/
theorem isWordLiftMap_of_lPassed {U U' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
    (hR : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U) (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U')
      (wordWC M xfer roots conj keep positive d hpc U) (wordWC M xfer roots conj keep positive d hpc U') g)
    (hL : ∀ z, g * wordLeft M xfer roots conj keep positive d lxfer hpc R U z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R U' z * g)
    (hP : ∀ Z : LiftObj M xfer roots conj keep positive d hpc, LPassed M xfer roots conj keep positive d lxfer hpc R Z
      (wordZCross M xfer roots conj keep positive d hpc U Z) (wordZCross M xfer roots conj keep positive d hpc U' Z) g) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g :=
  ⟨Or.inr hR, hL, fun z => numberedRight_comm_of_liftNumberingRealisable M xfer roots conj keep positive d lxfer hpc R hper hR z,
    fun Z => (wordPassed_iff_datumPassed M xfer roots conj keep positive d lxfer hpc R Z g).mpr (hP Z)⟩

end Words

end SymPlGH.Paper.Section15Steps
