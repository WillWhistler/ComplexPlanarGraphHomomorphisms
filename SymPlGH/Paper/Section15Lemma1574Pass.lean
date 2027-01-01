module

public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftPass

/-! Closing an operator passed by the lifts from the left, over the doubled wire. -/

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρD" Z:max => bundlePassB M xfer roots conj keep positive d Z [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "cZ" Z:max => R.carrierPass (bundleJointCarrier lxfer Wc Z)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => R.carrierPass V₀


def bareUnitPass (Z : Type) [DecidableEq Z] : Matrix (Unit × Z) (Z × Unit) ℂ :=
  Matrix.of fun p t => if p.2 = t.1 then 1 else 0

theorem bareUnitPass_unitary (Z : Type) [Fintype Z] [DecidableEq Z] :
    (bareUnitPass Z)ᴴ * bareUnitPass Z = 1 ∧ bareUnitPass Z * (bareUnitPass Z)ᴴ = 1 := by
  constructor
  · ext ⟨x, _⟩ ⟨y, _⟩
    by_cases h : x = y
    · subst y
      simp [Matrix.mul_apply, Fintype.sum_prod_type, bareUnitPass]
    · simp [Matrix.mul_apply, Fintype.sum_prod_type, bareUnitPass, h, Ne.symm h]
  · ext ⟨_, x⟩ ⟨_, y⟩
    by_cases h : x = y
    · subst y
      simp [Matrix.mul_apply, Fintype.sum_prod_type, bareUnitPass]
    · simp [Matrix.mul_apply, Fintype.sum_prod_type, bareUnitPass, h]

theorem matrixPassNatural_of_bareUnit {Z : Type} [Fintype Z] [DecidableEq Z]
    {P : Matrix (Z × Fin k) (Fin k × Z) ℂ} (hp : P * Pᴴ = 1)
    {T : Matrix (Fin k) (Fin k) ℂ}
    (h : LiftPasses P (bareUnitPass Z) (bareUnitPass Z) (T ⊗ₖ (1 : Matrix Unit Unit ℂ))) :
    MatrixPassNatural P P T := by
  have eq : Pᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ T) * P = T ⊗ₖ (1 : Matrix Z Z ℂ) := by
    ext ⟨i,z⟩ ⟨j,w⟩
    have g := congrFun (congrFun h ((i,()), z)) ((j,w), ())
    simp only [liftStrandPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
      Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, bareUnitPass, Matrix.of_apply,
      Fintype.sum_unique] at g
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at g
    rw [passOver_apply] at g
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Finset.sum_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at g ⊢
    exact (Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)).trans g
  unfold MatrixPassNatural
  rw [← eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.one_mul]

def bareDoubledCup : Matrix (DW × DW) Unit ℂ :=
  Matrix.of fun p _ => if p.1 = dwSwap p.2 then 1 else 0

include lxfer in
theorem bareDoubledCup_pass (Z : LiftObj M xfer roots conj keep positive d hpc) :
    successiveCarrierPassage (ρD Z) (ρD Z) * ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ bareDoubledCup (q := q)) =
      (bareDoubledCup (q := q) ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * bareUnitPass Z.L := by
  ext ⟨⟨s₁,s₂⟩, z⟩ ⟨z₀, _⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, successiveCarrierPassage_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, bareDoubledCup, bareUnitPass, Matrix.of_apply, Fintype.sum_unique]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single z₀ (fun x _ hx => by simp [hx]) (by simp)]
  simp only [ite_true, sum2_ite_comp, strand_cupId M xfer roots conj keep positive d lxfer hpc Z]
  by_cases h : z = z₀ <;> simp [h]

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ucp" => (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ bareDoubledCup (q := q)

theorem bareCup_close (X : Matrix (Fin k × DW) (Fin k × DW) ℂ) :
    (Ucp)ᴴ * ((passOver (CP) X).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) * (Ucp) =
      Codes.ptrL ((CP) * X * (CP)ᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  have hm := cupPass_conj_mate (CP) (R.carrierPass_unitary V₀).1 dwSwap dwSwap_involutive (doubledPass_cupPass M xfer roots conj keep positive d lxfer hpc R)
  ext ⟨n, ⟨⟩⟩ ⟨m, ⟨⟩⟩
  have h0 : ∀ (i : Fin k) (s t : DW) (j : Fin k),
      ((Ucp)ᴴ) (i,()) (j,s,t) = if i = j then if s = dwSwap t then 1 else 0 else 0 := by
    intros i s t j
    simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, bareDoubledCup, Matrix.one_apply, eq_comm (a := i)]
    split_ifs <;> rfl
  have h1 : ∀ (j : Fin k) (s t : DW) (i : Fin k),
      (Ucp) (j,s,t) (i,()) = if j = i then if s = dwSwap t then 1 else 0 else 0 := by
    intros j s t i
    simp [Matrix.kroneckerMap_apply, bareDoubledCup, Matrix.one_apply]
    split_ifs <;> rfl
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, h0, h1, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp only [sum2_ite_comp]
  rw [Finset.sum_comm]
  simp only [passOver_apply, hm, star_star, Codes.ptrL, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [tpSum5_reorder]
  refine (Equiv.sum_comp (Function.Involutive.toPerm dwSwap dwSwap_involutive)
    (fun y => ∑ b, ∑ s, ∑ b', ∑ t, (CP) (y, n) (b, s) * X (b,s) (b',t) * star ((CP) (y,m) (b',t)))).trans ?_
  exact Finset.sum_congr rfl fun y _ => actPass_sum4_swap _

/-- A lift which passes the operator passes its closure from the left. -/
theorem ptrL_carried_pass (X : Matrix (Fin k × DW) (Fin k × DW) ℂ) (Z : LiftObj M xfer roots conj keep positive d hpc)
    (hp : LiftPasses (cZ Z) (ρD Z) (ρD Z) X) :
    MatrixPassNatural (cZ Z) (cZ Z) (Codes.ptrL ((CP) * X * (CP)ᴴ)) := by
  have hc := R.carrierPass_unitary (bundleJointCarrier lxfer Wc Z)
  have hP := hp.cons (R.carrierPass_unitary V₀) hc (passComp_bundle_hom M xfer roots conj keep positive d lxfer hpc Wc R Z)
  have hcup := LiftPasses.oneKron hc.1 (bareDoubledCup_pass M xfer roots conj keep positive d lxfer hpc Z)
  have hu := bundlePassB_unitary M xfer roots conj keep positive d Z [false, true]
  have hcap := hcup.adjoint (succ_unitary hu hu) (bareUnitPass_unitary Z.L)
  apply matrixPassNatural_of_bareUnit hc.2
  rw [← bareCup_close M xfer roots conj keep positive d lxfer hpc R X]
  exact (hcap.mul hc.2 hP).mul hc.2 hcup


end SymPlGH.Paper.Section15Steps

