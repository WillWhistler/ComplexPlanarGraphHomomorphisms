module

public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15PrintedFamilyPositivity
public import SymPlGH.Paper.Section15PiecesClose
public import SymPlGH.Paper.Section15PrintedFamilyPartialTrace
public import SymPlGH.Paper.Section15NumberingPartialTrace
public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.Section15PiecesProjRealisable
public import SymPlGH.Paper.Section15PiecesActionNatural
public import SymPlGH.Paper.Section15PiecesPartialTraces1572
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSuppCentral
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreRangeComm
public import SymPlGH.Evaluation.Odd.Record.PartialTraceCentral

/-!
# Lemma 15.69 at the family of Lemma 15.67(a): the end projections of a piece are realisable

Paper: Lemma 15.69 (the partial traces of a piece are the residual dimension times realisable central projections,
its two end projections); Lemma 15.72; Lemma 15.67.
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
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The support of a central partial trace -/

section Core

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {A : RegAlgebra X ℂ}

/-- A map with zero open partial trace of `N Nᴴ` is zero. -/
theorem eq_zero_of_ptrOpen_mul_conjTranspose {Z : Type} [Fintype Z] (N : Matrix (X × Y) Z ℂ)
    (h : ptrOpen (N * Nᴴ) = 0) : N = 0 := by
  have ht : (N * Nᴴ).trace = 0 := by
    have e : (N * Nᴴ).trace = (ptrOpen (N * Nᴴ)).trace := by
      simp only [Matrix.trace, Matrix.diag, ptrOpen, Matrix.of_apply, Fintype.sum_prod_type]
    rw [e, h, Matrix.trace_zero]
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp ht

/-- A map with zero carried partial trace of `N Nᴴ` is zero. -/
theorem eq_zero_of_ptrCarried_mul_conjTranspose {Z : Type} [Fintype Z] (N : Matrix (Y × X) Z ℂ)
    (h : ptrCarried (N * Nᴴ) = 0) : N = 0 := by
  have ht : (N * Nᴴ).trace = 0 := by
    have e : (N * Nᴴ).trace = (ptrCarried (N * Nᴴ)).trace := by
      simp only [Matrix.trace, Matrix.diag, ptrCarried, Matrix.of_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [e, h, Matrix.trace_zero]
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp ht

theorem eq_of_mulVec_all {E F : Matrix X X ℂ} (h : ∀ u, E *ᵥ u = F *ᵥ u) : E = F := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

variable (hA : A.Assoc) (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
  (hadj : ∀ x, (leftMulR A x)ᴴ = leftMulR A (regAlgStar A x))

include hA hmu in
/-- **A map commuting with every left and every right multiplication is a central multiplication.** -/
theorem eq_leftMulR_of_comm {E : Matrix X X ℂ} (hl : ∀ v, E * leftMulR A v = leftMulR A v * E)
    (hr : ∀ v, E * rightMulR A v = rightMulR A v * E) :
    E = leftMulR A (E *ᵥ A.unit) ∧ E = rightMulR A (E *ᵥ A.unit) := by
  constructor
  · refine eq_of_mulVec_all fun u => ?_
    have hu : rightMulR A u *ᵥ A.unit = u := by
      rw [← regAlgProd_eq_rightMulR, regAlgProd_eq_leftMulR, leftMulR_unit', Matrix.one_mulVec]
    calc E *ᵥ u = E *ᵥ (rightMulR A u *ᵥ A.unit) := by rw [hu]
      _ = rightMulR A u *ᵥ (E *ᵥ A.unit) := by rw [Matrix.mulVec_mulVec, hr, ← Matrix.mulVec_mulVec]
      _ = leftMulR A (E *ᵥ A.unit) *ᵥ u := by rw [← regAlgProd_eq_rightMulR, regAlgProd_eq_leftMulR]
  · refine eq_of_mulVec_all fun u => ?_
    calc E *ᵥ u = E *ᵥ (leftMulR A u *ᵥ A.unit) := by rw [eq_leftMulR_mulVec_unit hmu]
      _ = leftMulR A u *ᵥ (E *ᵥ A.unit) := by rw [Matrix.mulVec_mulVec, hl, ← Matrix.mulVec_mulVec]
      _ = rightMulR A (E *ᵥ A.unit) *ᵥ u := by rw [← regAlgProd_eq_leftMulR, regAlgProd_eq_rightMulR]

include hA hmu hadj in
/-- **A self-adjoint idempotent commuting with both multiplications is the multiplication by a central
projection.** -/
theorem centralProj_of_comm {E : Matrix X X ℂ} (hE : E * E = E) (hEh : Eᴴ = E)
    (hl : ∀ v, E * leftMulR A v = leftMulR A v * E) (hr : ∀ v, E * rightMulR A v = rightMulR A v * E) :
    IsRegCentralProj A (E *ᵥ A.unit) ∧ leftMulR A (E *ᵥ A.unit) = E := by
  obtain ⟨h1, h2⟩ := eq_leftMulR_of_comm hA hmu hl hr
  have hinj : ∀ x y, leftMulR A x = leftMulR A y → x = y := fun x y h => by
    rw [← eq_leftMulR_mulVec_unit hmu x, ← eq_leftMulR_mulVec_unit hmu y, h]
  refine ⟨⟨?_, ?_, ?_⟩, h1.symm⟩
  · unfold RegAlgCentral; rw [← h1, ← h2]
  · apply hinj; rw [leftMulR_regAlgProd A hA, ← h1, hE]
  · apply hinj; rw [← hadj, ← h1, hEh]

theorem isRegCentralProj_zero : IsRegCentralProj A 0 := by
  refine ⟨?_, (by funext i; simp [regAlgProd]), ?_⟩
  · unfold RegAlgCentral; rw [leftMulR_zero', rightMulR_zero']
  · unfold regAlgStar; rw [leftMulR_zero', Matrix.conjTranspose_zero, Matrix.zero_mulVec]

include hA hmu hadj in
/-- **The support of the partial trace of a projection, on the left** (Lemma 15.69): for a self-adjoint idempotent
`Θ` on `𝒩 ⊗ Y` whose partial trace over `Y` commutes with the two multiplications and is a nonnegative multiple of a
projection, there is a central projection `w` with `(L_w ⊗ 1) Θ = Θ`, below which no nonzero central projection
annihilates `Θ` from the left, and the partial trace is a nonzero multiple of `L_w`. -/
theorem leftSupport_of_ptrOpen (Θ : Matrix (X × Y) (X × Y) ℂ) (hh : Θᴴ = Θ) (hi : Θ * Θ = Θ)
    (hl : ∀ v, ptrOpen Θ * leftMulR A v = leftMulR A v * ptrOpen Θ)
    (hr : ∀ v, ptrOpen Θ * rightMulR A v = rightMulR A v * ptrOpen Θ)
    (hpf : ∃ (l : ℝ) (E : Matrix X X ℂ), 0 ≤ l ∧ E * E = E ∧ Eᴴ = E ∧ ptrOpen Θ = (l : ℂ) • E) :
    ∃ w, IsRegCentralProj A w ∧ (leftMulR A w ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = Θ ∧
      (∀ y, IsRegCentralProj A y → regAlgProd A y w = y → (leftMulR A y ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = 0 → y = 0) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ptrOpen Θ = c • leftMulR A w := by
  obtain ⟨l, E, hl0, hE, hEh, hT⟩ := hpf
  have hΘ : Θ * Θᴴ = Θ := by rw [hh, hi]
  have hinj : ∀ x y, leftMulR A x = leftMulR A y → x = y := fun x y h => by
    rw [← eq_leftMulR_mulVec_unit hmu x, ← eq_leftMulR_mulVec_unit hmu y, h]
  by_cases hlz : (l : ℂ) = 0
  · have hT0 : ptrOpen Θ = 0 := by rw [hT, hlz, zero_smul]
    have hΘ0 : Θ = 0 := eq_zero_of_ptrOpen_mul_conjTranspose Θ (by rw [hΘ, hT0])
    refine ⟨0, isRegCentralProj_zero, by rw [hΘ0, Matrix.mul_zero], fun y _ hy _ => ?_, 1, one_ne_zero, ?_⟩
    · rw [← hy]; funext i; simp [regAlgProd]
    · rw [hT0, leftMulR_zero', smul_zero]
  · have hEeq : E = ((l : ℂ)⁻¹) • ptrOpen Θ := by rw [hT, smul_smul, inv_mul_cancel₀ hlz, one_smul]
    have hEl : ∀ v, E * leftMulR A v = leftMulR A v * E := fun v => by
      rw [hEeq, Matrix.smul_mul, Matrix.mul_smul, hl v]
    have hEr : ∀ v, E * rightMulR A v = rightMulR A v * E := fun v => by
      rw [hEeq, Matrix.smul_mul, Matrix.mul_smul, hr v]
    obtain ⟨hw, hLw⟩ := centralProj_of_comm hA hmu hadj hE hEh hEl hEr
    refine ⟨E *ᵥ A.unit, hw, ?_, fun y hy hyw h0 => ?_, (l : ℂ), hlz, by rw [hT, hLw]⟩
    · have hN : ((1 - E) ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = 0 := by
        refine eq_zero_of_ptrOpen_mul_conjTranspose _ ?_
        have e : ((1 - E) ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ * (((1 - E) ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ)ᴴ =
            ((1 - E) ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ * ((1 - E) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          rw [Matrix.conjTranspose_mul, hh, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub,
            Matrix.conjTranspose_one, Matrix.conjTranspose_one, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc Θ Θ, hi]
          simp only [Matrix.mul_assoc]
        rw [e, ptrOpen_mul_kron_one, ptrOpen_kron_one_mul, hT, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.sub_mul, Matrix.one_mul, hE, sub_self, Matrix.zero_mul, smul_zero]
      have e2 : (leftMulR A (E *ᵥ A.unit) ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ =
          Θ - ((1 - E) ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ := by
        have hk : (1 - E) ⊗ₖ (1 : Matrix Y Y ℂ) = 1 - E ⊗ₖ (1 : Matrix Y Y ℂ) := by
          ext ⟨a, b⟩ ⟨c, e⟩; simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]; by_cases h1 : a = c <;> by_cases h2 : b = e <;> simp [h1, h2]
        rw [hLw, hk, Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]
      rw [e2, hN, sub_zero]
    · have h1 : leftMulR A y * ptrOpen Θ = 0 := by
        rw [← ptrOpen_kron_one_mul, h0]; ext a b; simp [ptrOpen]
      have h2 : leftMulR A y * E = 0 := by
        rw [hEeq, Matrix.mul_smul, h1, smul_zero]
      apply hinj
      rw [leftMulR_zero', ← hyw, leftMulR_regAlgProd A hA, hLw, h2]

include hA hmu hadj in
/-- **The support of the partial trace of a projection, on the right** (Lemma 15.69): for a self-adjoint idempotent
`Θ'` on `Y ⊗ 𝒩` whose partial trace over `Y` commutes with the two multiplications and is a nonnegative multiple of a
projection, there is a central projection `w` with `Θ' (1 ⊗ R_w) = Θ'`, below which no nonzero central projection
annihilates `Θ'` from the right, and the partial trace is a nonzero multiple of `L_w`. -/
theorem rightSupport_of_ptrCarried (Θ : Matrix (Y × X) (Y × X) ℂ) (hh : Θᴴ = Θ) (hi : Θ * Θ = Θ)
    (hl : ∀ v, ptrCarried Θ * leftMulR A v = leftMulR A v * ptrCarried Θ)
    (hr : ∀ v, ptrCarried Θ * rightMulR A v = rightMulR A v * ptrCarried Θ)
    (hpf : ∃ (l : ℝ) (E : Matrix X X ℂ), 0 ≤ l ∧ E * E = E ∧ Eᴴ = E ∧ ptrCarried Θ = (l : ℂ) • E) :
    ∃ w, IsRegCentralProj A w ∧ Θ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A w) = Θ ∧
      (∀ y, IsRegCentralProj A y → regAlgProd A y w = y → Θ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A y) = 0 →
        y = 0) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ptrCarried Θ = c • leftMulR A w := by
  obtain ⟨l, E, hl0, hE, hEh, hT⟩ := hpf
  have hΘ : Θ * Θᴴ = Θ := by rw [hh, hi]
  have hinj : ∀ x y, leftMulR A x = leftMulR A y → x = y := fun x y h => by
    rw [← eq_leftMulR_mulVec_unit hmu x, ← eq_leftMulR_mulVec_unit hmu y, h]
  by_cases hlz : (l : ℂ) = 0
  · have hT0 : ptrCarried Θ = 0 := by rw [hT, hlz, zero_smul]
    have hΘ0 : Θ = 0 := eq_zero_of_ptrCarried_mul_conjTranspose Θ (by rw [hΘ, hT0])
    refine ⟨0, isRegCentralProj_zero, by rw [hΘ0, Matrix.zero_mul], fun y _ hy _ => ?_, 1, one_ne_zero, ?_⟩
    · rw [← hy]; funext i; simp [regAlgProd]
    · rw [hT0, leftMulR_zero', smul_zero]
  · have hEeq : E = ((l : ℂ)⁻¹) • ptrCarried Θ := by rw [hT, smul_smul, inv_mul_cancel₀ hlz, one_smul]
    have hEl : ∀ v, E * leftMulR A v = leftMulR A v * E := fun v => by
      rw [hEeq, Matrix.smul_mul, Matrix.mul_smul, hl v]
    have hEr : ∀ v, E * rightMulR A v = rightMulR A v * E := fun v => by
      rw [hEeq, Matrix.smul_mul, Matrix.mul_smul, hr v]
    obtain ⟨hw, hLw⟩ := centralProj_of_comm hA hmu hadj hE hEh hEl hEr
    have hRw : rightMulR A (E *ᵥ A.unit) = E := (eq_leftMulR_of_comm hA hmu hEl hEr).2.symm
    refine ⟨E *ᵥ A.unit, hw, ?_, fun y hy hyw h0 => ?_, (l : ℂ), hlz, by rw [hT, hLw]⟩
    · have hN : ((1 : Matrix Y Y ℂ) ⊗ₖ (1 - E)) * Θ = 0 := by
        refine eq_zero_of_ptrCarried_mul_conjTranspose _ ?_
        have e : ((1 : Matrix Y Y ℂ) ⊗ₖ (1 - E)) * Θ * (((1 : Matrix Y Y ℂ) ⊗ₖ (1 - E)) * Θ)ᴴ =
            ((1 : Matrix Y Y ℂ) ⊗ₖ (1 - E)) * Θ * ((1 : Matrix Y Y ℂ) ⊗ₖ (1 - E)) := by
          rw [Matrix.conjTranspose_mul, hh, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub,
            Matrix.conjTranspose_one, Matrix.conjTranspose_one, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc Θ Θ, hi]
          simp only [Matrix.mul_assoc]
        rw [e, ptrCarried_mul_one_kron, ptrCarried_one_kron_mul, hT, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.sub_mul, Matrix.one_mul, hE, sub_self, Matrix.zero_mul, smul_zero]
      have hN' : Θ * ((1 : Matrix Y Y ℂ) ⊗ₖ (1 - E)) = 0 := by
        have := congrArg Matrix.conjTranspose hN
        rwa [Matrix.conjTranspose_mul, hh, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_one, Matrix.conjTranspose_one, hEh, Matrix.conjTranspose_zero] at this
      have hk : (1 : Matrix Y Y ℂ) ⊗ₖ (1 - E) = 1 - (1 : Matrix Y Y ℂ) ⊗ₖ E := by
        ext ⟨a, b⟩ ⟨c, e⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
        by_cases h1 : a = c <;> by_cases h2 : b = e <;> simp [h1, h2]
      rw [hk, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hN'
      rw [hRw, ← hN']
    · have hyc : leftMulR A y = rightMulR A y := hy.1
      have h1 : ptrCarried Θ * rightMulR A y = 0 := by
        rw [← ptrCarried_mul_one_kron, h0]; ext a b; simp [ptrCarried]
      have h2 : leftMulR A y * E = 0 := by
        rw [← hEl, hyc, hEeq, Matrix.smul_mul, h1, smul_zero]
      apply hinj
      rw [leftMulR_zero', ← hyw, leftMulR_regAlgProd A hA, hLw, h2]

end Core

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
  {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

/-! ### The open and the carried partial traces of a piece -/

theorem frobRegAlg_mul_eq : (frobRegAlg R).mul = R.toSlotFrame.mul := rfl

theorem leftMulM_eq_leftMulR (v : Fin k → ℂ) : leftMulM R.toSlotFrame.mul v = leftMulR (frobRegAlg R) v := rfl

theorem rightMulM_eq_rightMulR (v : Fin k → ℂ) : rightMulM R.toSlotFrame.mul v = rightMulR (frobRegAlg R) v := rfl

/-- The open partial trace of `N Nᴴ` is positive semidefinite. -/
theorem ptrOpen_mul_conjTranspose_posSemidef {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype Z] (N : Matrix (X × Y) Z ℂ) : (ptrOpen (N * Nᴴ)).PosSemidef := by
  have e : ptrOpen (N * Nᴴ) = (Matrix.of fun a (p : Y × Z) => N (a, p.1) p.2) *
      (Matrix.of fun a (p : Y × Z) => N (a, p.1) p.2)ᴴ := by
    ext a b
    simp [ptrOpen, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [e]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- The carried partial trace of `N Nᴴ` is positive semidefinite. -/
theorem ptrCarried_mul_conjTranspose_posSemidef {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype Z] (N : Matrix (Y × X) Z ℂ) : (ptrCarried (N * Nᴴ)).PosSemidef := by
  have e : ptrCarried (N * Nᴴ) = (Matrix.of fun a (p : Y × Z) => N (p.1, a) p.2) *
      (Matrix.of fun a (p : Y × Z) => N (p.1, a) p.2)ᴴ := by
    ext a b
    simp [ptrCarried, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [e]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- **The right action of `𝒩` on `𝒩 ⊗ Vᵛ V` through the passage**: `numRight v = cᴴ (1 ⊗ R_v) c`. -/
theorem numRight_eq_carrierConj (v : Fin k → ℂ) :
    numRight M xfer roots conj keep positive d lxfer hpc R v =
      (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ *
        ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ rightMulR (frobRegAlg R) v) *
        R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hU := frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  have e := SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    _ hL hU v
  rw [numRight, ← e]
  rfl

/-- **A piece commutes with the right action of `𝒩`**, from its commutation with the right action through the
inverse passage. -/
theorem pieceProj_comm_numRight
    (hLP : SymPlGH.Paper.Section15.LabelProjections R pieceSort (pieceAction M xfer roots conj keep positive d lxfer hpc)
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) (x : Cs.X pieceSort) (v : Fin k → ℂ) :
    pieceProj M xfer roots conj keep positive d lxfer hpc R x * numRight M xfer roots conj keep positive d lxfer hpc R v =
      numRight M xfer roots conj keep positive d lxfer hpc R v * pieceProj M xfer roots conj keep positive d lxfer hpc R x := by
  set Θ := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  set c := R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have h5 : Θ * rightActThrough R.toSlotFrame.mul cᴴ =
      rightActThrough R.toSlotFrame.mul cᴴ * (Θ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := hLP.2.2.2.2 x
  let J : Matrix ((Fin k × strType q [false, true]) × Fin k) (Fin k × strType q [false, true]) ℂ :=
    Matrix.of fun p r => if p.1 = r then v p.2 else 0
  have hJ : (Θ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J = J * Θ := by
    ext ⟨p, w⟩ r
    simp [J, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]
  have hN : numRight M xfer roots conj keep positive d lxfer hpc R v = rightActThrough R.toSlotFrame.mul cᴴ * J := by
    ext ⟨b', y'⟩ ⟨b, y⟩
    simp only [numRight, SymPlGH.Paper.numberedRightAct, rightActThrough, J, Matrix.of_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
      Prod.mk.injEq]
    simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_assoc]; rfl
  rw [hN, ← Matrix.mul_assoc, h5, Matrix.mul_assoc, hJ, ← Matrix.mul_assoc]


/-- **The left end projection of a piece is a realisable central projection, from the realisability of its partial
trace** (Lemma 15.69): the partial trace `T = tr_{Vᵛ V} Θ_x` of the piece is positive semidefinite and commutes with
the two multiplications of `𝒩`; realisable, it is by (PF) a nonnegative multiple of a projection, which is then the
multiplication `L_w` by a central projection `w`; `w` fixes the piece at the left end, no nonzero central projection
below it annihilates the piece there, so `w = sp′`, and `ι L_w ιᴴ` is a nonzero multiple of `ι T ιᴴ`. -/
theorem leftEndProj_realisable_of
    (hLP : SymPlGH.Paper.Section15.LabelProjections R pieceSort (pieceAction M xfer roots conj keep positive d lxfer hpc)
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
    (hsw : frameSwap (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) *
      (frameSwap (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)))ᴴ = 1)
    (x : Cs.X pieceSort)
    (hreal : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (ptrOpen (pieceProj M xfer roots conj keep positive d lxfer hpc R x))) :
    RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R
      (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) := by
  set Θ := pieceProj M xfer roots conj keep positive d lxfer hpc R x with hΘdef
  have hh : Θᴴ = Θ := hLP.1 x
  have hi : Θ * Θ = Θ := by have := hLP.2.1 x x; rwa [if_pos rfl] at this
  have hl : ∀ v, ptrOpen Θ * leftMulR (frobRegAlg R) v = leftMulR (frobRegAlg R) v * ptrOpen Θ := fun v =>
    CentreRange.ptrOpen_comm_leftMulM_of_left R.toSlotFrame.mul Θ v (hLP.2.2.2.1 x v)
  have hr : ∀ v, ptrOpen Θ * rightMulR (frobRegAlg R) v = rightMulR (frobRegAlg R) v * ptrOpen Θ := fun v =>
    CentreRange.ptrOpen_comm_rightMulM_of_right R.toSlotFrame.mul _ (R.carrierPass_unitary _).1 hsw Θ
      (hLP.2.2.2.2 x) v
  have psd : (ptrOpen Θ).PosSemidef := by
    have e : Θ = Θ * Θᴴ := by rw [hh, hi]
    rw [e]; exact ptrOpen_mul_conjTranspose_posSemidef Θ
  have hpf := printedFamily_realisableEndos_principle M xfer roots conj keep positive d lxfer hpc hper R
    (ptrOpen Θ) (Or.inr hreal) psd
  obtain ⟨w, hw, hfix, hmin, c, hc, hT⟩ := leftSupport_of_ptrOpen (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    (frobRegAlg_leftMulR_adj R) Θ hh hi hl hr hpf
  have hend : IsLeftEndProj M xfer roots conj keep positive d lxfer hpc R Θ w :=
    ⟨hw, hfix, fun y hy hyw h0 => hmin y hy hyw h0⟩
  rw [← eq_leftEndProj M xfer roots conj keep positive d lxfer hpc R hend]
  refine ⟨hw.1, hw.2.1, hw.2.2, ?_⟩
  have e : leftMulR (frobRegAlg R) w = c⁻¹ • ptrOpen Θ := by rw [hT, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [e]
  exact numberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R hreal (inv_ne_zero hc)

/-- **The right end projection of a piece is a realisable central projection, from the realisability of its other
partial trace** (Lemma 15.69): with `𝒩` carried to the other side by the passage `c` of the doubled wire, the partial
trace `T′ = tr_{Vᵛ V} (c Θ_x cᴴ)` is positive semidefinite and commutes with the two multiplications; by (PF) it is a
nonzero multiple of `L_w` for a central projection `w`, which is `sp`. -/
theorem rightEndProj_realisable_of
    (hLP : SymPlGH.Paper.Section15.LabelProjections R pieceSort (pieceAction M xfer roots conj keep positive d lxfer hpc)
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
    (hsw : frameSwap (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) *
      (frameSwap (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)))ᴴ = 1)
    (x : Cs.X pieceSort)
    (hreal : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (ptrCarried (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ))) :
    RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R
      (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) := by
  set Θ := pieceProj M xfer roots conj keep positive d lxfer hpc R x with hΘdef
  set c := R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) with hcdef
  have hu : cᴴ * c = 1 := (R.carrierPass_unitary _).1
  have hu' : c * cᴴ = 1 := (R.carrierPass_unitary _).2
  have hh : Θᴴ = Θ := hLP.1 x
  have hi : Θ * Θ = Θ := by have := hLP.2.1 x x; rwa [if_pos rfl] at this
  set Θ' := c * Θ * cᴴ with hΘ'
  have hh' : Θ'ᴴ = Θ' := by
    rw [hΘ', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hh,
      Matrix.mul_assoc]
  have hi' : Θ' * Θ' = Θ' := by
    rw [hΘ']
    calc c * Θ * cᴴ * (c * Θ * cᴴ) = c * (Θ * (cᴴ * c) * Θ) * cᴴ := by simp only [Matrix.mul_assoc]
      _ = c * Θ * cᴴ := by rw [hu, Matrix.mul_one, hi]
  set K : (Fin k → ℂ) → Matrix (strType q [false, true] × Fin k) (strType q [false, true] × Fin k) ℂ :=
    fun v => (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ rightMulR (frobRegAlg R) v with hK
  have hnum : ∀ v, numRight M xfer roots conj keep positive d lxfer hpc R v = cᴴ * K v * c := fun v =>
    numRight_eq_carrierConj M xfer roots conj keep positive d lxfer hpc R v
  have hcomm : ∀ v, Θ' * K v = K v * Θ' := by
    intro v
    have h := pieceProj_comm_numRight M xfer roots conj keep positive d lxfer hpc R hLP x v
    rw [hnum] at h
    calc Θ' * K v = c * (Θ * (cᴴ * K v * c)) * cᴴ := by
          rw [hΘ']; simp only [Matrix.mul_assoc]; rw [hu', Matrix.mul_one]
      _ = c * (cᴴ * K v * c * Θ) * cᴴ := by rw [h]
      _ = K v * Θ' := by
          rw [hΘ']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc c cᴴ, hu', Matrix.one_mul]
  have hrc : ∀ y, Θ * numRight M xfer roots conj keep positive d lxfer hpc R y = cᴴ * (Θ' * K y) * c := by
    intro y
    rw [hnum, hΘ']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc cᴴ c, hu, Matrix.one_mul]
  have hl : ∀ v, ptrCarried Θ' * leftMulR (frobRegAlg R) v = leftMulR (frobRegAlg R) v * ptrCarried Θ' := fun v =>
    ptrCarried_conj_comm_leftMulM R.toSlotFrame.mul c hu hu' hsw (R.carrierPass_natural_mul _) Θ
      (fun x' => hLP.2.2.2.1 x (Pi.single x' 1)) v
  have hr : ∀ v, ptrCarried Θ' * rightMulR (frobRegAlg R) v = rightMulR (frobRegAlg R) v * ptrCarried Θ' := by
    intro v
    rw [← ptrCarried_mul_one_kron, ← ptrCarried_one_kron_mul]
    exact congrArg ptrCarried (hcomm v)
  have psd : (ptrCarried Θ').PosSemidef := by
    have e : Θ' = Θ' * Θ'ᴴ := by rw [hh', hi']
    rw [e]; exact ptrCarried_mul_conjTranspose_posSemidef Θ'
  have hpf := printedFamily_realisableEndos_principle M xfer roots conj keep positive d lxfer hpc hper R
    (ptrCarried Θ') (Or.inr hreal) psd
  obtain ⟨w, hw, hfix, hmin, c₀, hc₀, hT⟩ := rightSupport_of_ptrCarried (frobRegAlg_assoc R)
    (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) Θ' hh' hi' hl hr hpf
  have hend : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R Θ w := by
    refine ⟨hw, ?_, fun y hy hyw h0 => hmin y hy hyw ?_⟩
    · show Θ * numRight M xfer roots conj keep positive d lxfer hpc R w = Θ
      rw [hrc, hfix, hΘ']
      simp only [Matrix.mul_assoc]
      rw [hu, Matrix.mul_one, ← Matrix.mul_assoc cᴴ c, hu, Matrix.one_mul]
    · have h0' : Θ * numRight M xfer roots conj keep positive d lxfer hpc R y = 0 := h0
      rw [hrc] at h0'
      calc Θ' * K y = c * (cᴴ * (Θ' * K y) * c) * cᴴ := by
            simp only [Matrix.mul_assoc]; rw [hu', Matrix.mul_one, ← Matrix.mul_assoc c cᴴ, hu', Matrix.one_mul]
        _ = 0 := by rw [h0', Matrix.mul_zero, Matrix.zero_mul]
  rw [← eq_rightEndProj M xfer roots conj keep positive d lxfer hpc R hend]
  refine ⟨hw.1, hw.2.1, hw.2.2, ?_⟩
  have e : leftMulR (frobRegAlg R) w = c₀⁻¹ • ptrCarried Θ' := by rw [hT, smul_smul, inv_mul_cancel₀ hc₀, one_smul]
  rw [e]
  exact numberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R hreal (inv_ne_zero hc₀)

/-- **The left end projection of a piece is a realisable central projection** (Lemma 15.69), from the naturality of
`υ_J` for the passages of the family through the doubled wire, the doubled wire being its own mate, and the piece
realisable on `𝒩 ⊗ Vᵛ V`: its partial trace is then a realisable map of `𝒩`. -/
theorem leftEndProj_realisable_of_inputs {e : strType q [false, true] ≃ strType q [false, true]}
    (nat : ∀ t, PassReaderNatural ((doubledCarrier M xfer roots conj keep positive d lxfer hpc).pass t)
      ((Fp).T t pieceSort) (Codes.placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc)))
    (hm : (doubledCarrier M xfer roots conj keep positive d lxfer hpc).MateOf
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc) e)
    (x : Cs.X pieceSort)
    (hG : DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) :
    RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R
      (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) :=
  leftEndProj_realisable_of M xfer roots conj keep positive d lxfer hpc hper R
    (SymPlGH.Paper.Section15.labelProjections_of R (pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc)
      _ nat)
    (frameSwap_carrierPass_unitary R _ e hm) x
    (partialTraceNum_realisable M xfer roots conj keep positive d lxfer hpc hper R hG)

/-- **The right end projection of a piece is a realisable central projection** (Lemma 15.69), from the same inputs
and the realisability on `𝒩` of the partial trace of the piece carried to `Vᵛ V ⊗ 𝒩`. -/
theorem rightEndProj_realisable_of_inputs {e : strType q [false, true] ≃ strType q [false, true]}
    (nat : ∀ t, PassReaderNatural ((doubledCarrier M xfer roots conj keep positive d lxfer hpc).pass t)
      ((Fp).T t pieceSort) (Codes.placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc)))
    (hm : (doubledCarrier M xfer roots conj keep positive d lxfer hpc).MateOf
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc) e)
    (x : Cs.X pieceSort)
    (hreal : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (ptrCarried (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ))) :
    RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R
      (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) :=
  rightEndProj_realisable_of M xfer roots conj keep positive d lxfer hpc hper R
    (SymPlGH.Paper.Section15.labelProjections_of R (pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc)
      _ nat)
    (frameSwap_carrierPass_unitary R _ e hm) x hreal

/-- **The left end projection of a piece is a realisable central projection** (Lemma 15.69). -/
theorem leftEndProj_realisable (x : Cs.X pieceSort) :
    RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R
      (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) :=
  leftEndProj_realisable_of_inputs M xfer roots conj keep positive d lxfer hpc hper R
    (pieceAction_natural_all M xfer roots conj keep positive d lxfer hpc)
    (doubledCarrier_mateOf M xfer roots conj keep positive d lxfer hpc) x
    (pieceProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)

/-- **The right end projection of a piece is a realisable central projection** (Lemma 15.69). -/
theorem rightEndProj_realisable (x : Cs.X pieceSort) :
    RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R
      (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) :=
  rightEndProj_realisable_of_inputs M xfer roots conj keep positive d lxfer hpc hper R
    (pieceAction_natural_all M xfer roots conj keep positive d lxfer hpc)
    (doubledCarrier_mateOf M xfer roots conj keep positive d lxfer hpc) x
    (partialTraceLNum_realisable M xfer roots conj keep positive d lxfer hpc hper R
      (carriedPieceProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x))

end SymPlGH.Paper.Section15Steps
