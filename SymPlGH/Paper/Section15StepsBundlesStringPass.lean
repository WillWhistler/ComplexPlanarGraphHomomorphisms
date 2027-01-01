module

public import SymPlGH.Paper.Section15StepsBundlesCoarseFree

/-!
# Section 15.11, group D10: the bundle passes every string of legs (Lemma 15.57)

For an object `X` with its lift `X^♮` at the place of `𝒪 = 𝒞_L ⊗ 𝒞_R` (the bundle `X̲`, regarded as a wire), and a
string `T` of legs, the passage `R_{X,T} : X^♮ ⊗_𝒪 (𝒪 ⊗ T) → (𝒪 ⊗ T) ⊗_𝒪 X^♮` of the lift, read on the free modules
`X̲ ⊗ T` and `T ⊗ X̲` (`freeR`, `freeL`), is the passage of the bundle through the string,

  `R̲_{X,T} = freeL^* R_{X,T} freeR : X̲ ⊗ T → T ⊗ X̲`

(proof of Lemma 15.57).

* `bundlePass`, `bundlePass_unitary`: `R̲_{X,T}` is unitary.
* `liftR_freeR`: `R_{X,T} freeR = freeL R̲_{X,T}`.
* `bundlePass_natural`: `R̲_{X,T}` commutes with the lifts `f̲` of maps that commute with the passages `R`.
* `bundlePassRealised`, `bundlePass_realisable`: read through a realisation `ρ` of the lift, `R̲_{X,T}` is realisable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

section Herm

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {L : Type} [Fintype L] [DecidableEq L]

include hM in
theorem bundle_leftMulM_single_herm (g : F.Tup bundleSort) :
    (leftMulM (F.frameMul bundleSort) (bpt g))ᴴ = leftMulM (F.frameMul bundleSort) (bpt g) := by
  rw [leftMulM_bundleSort hM, Matrix.diagonal_conjTranspose]
  congr 1
  funext z
  simp only [Pi.star_apply, Pi.single_apply]
  split_ifs <;> simp

include hM in
theorem bimod_l_single_herm (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L)
    (g : F.Tup bundleSort) : (B.l (bpt g))ᴴ = B.l (bpt g) :=
  B.l_adj _ _ (bundle_leftMulM_single_herm hM g)

include hM in
theorem bimod_r_single_herm (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L)
    (g : F.Tup bundleSort) : (B.r (bpt g))ᴴ = B.r (bpt g) :=
  B.r_adj _ _ (bundle_leftMulM_single_herm hM g)

end Herm

section Natural

variable {F : CodeFamily Bool} {Yt : Type} [Fintype Yt] [DecidableEq Yt]

theorem freeR_natural {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
    {r : (F.Tup bundleSort → ℂ) → Matrix L L ℂ} {r' : (F.Tup bundleSort → ℂ) → Matrix L' L' ℂ} (fl : Matrix L' L ℂ)
    (h : ∀ η, fl * r η = r' η * fl) :
    freeR Yt r' * (fl ⊗ₖ (1 : Matrix Yt Yt ℂ)) =
      (fl ⊗ₖ (1 : Matrix (F.Tup bundleSort × Yt) (F.Tup bundleSort × Yt) ℂ)) * freeR Yt r := by
  rw [freeR, freeR, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, h]

theorem freeL_adj_natural {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L'] (Pc : F.Carrier Yt)
    {l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ} {l' : (F.Tup bundleSort → ℂ) → Matrix L' L' ℂ} (fl : Matrix L' L ℂ)
    (h : ∀ η, fl * l η = l' η * fl) (lh : ∀ g, (l (bpt g))ᴴ = l (bpt g)) (lh' : ∀ g, (l' (bpt g))ᴴ = l' (bpt g)) :
    (freeL Pc l')ᴴ * ((1 : Matrix (F.Tup bundleSort × Yt) (F.Tup bundleSort × Yt) ℂ) ⊗ₖ fl) =
      ((1 : Matrix Yt Yt ℂ) ⊗ₖ fl) * (freeL Pc l)ᴴ := by
  rw [freeL, freeL, Matrix.conjTranspose_sum, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, lh, lh', h]

end Natural

section Pass

variable (hM : MixedLiteral (shoreFamily M)) {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ} {Xo : Type}
  [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

/-- **The passage `R̲_{X,T} : X̲ ⊗ T → T ⊗ X̲` of the bundle through a string of legs** (Lemma 15.57): the passage of the
lift over `𝒪` read on the free modules, `freeL^* R_{X,T} freeR`. -/
def bundlePass (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (T : List Bool) :
    Matrix (strType q T × Y.Λ.L) (Y.Λ.L × strType q T) ℂ :=
  (freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l)ᴴ * Y.R T * freeR (strType q T) Y.Λ.bim.r

variable (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)

include hM in
theorem bundle_freeR_range (T : List Bool) :
    freeR (strType q T) Y.Λ.bim.r * (freeR (strType q T) Y.Λ.bim.r)ᴴ = (Y.R T)ᴴ * Y.R T :=
  (freeR_range hM Y.Λ.bim.isRightActionOf (bimod_r_single_herm hM Y.Λ.bim)).trans (Y.isPass T).1.symm

include hM in
theorem bundle_freeL_range (T : List Bool) :
    freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l * (freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l)ᴴ =
      Y.R T * (Y.R T)ᴴ :=
  (freeL_range hM _ Y.Λ.bim.isLeftActionOf (bimod_l_single_herm hM Y.Λ.bim)).trans (Y.isPass T).2.1.symm

include hM in
theorem bundle_freeR_iso (T : List Bool) :
    (freeR (strType q T) Y.Λ.bim.r)ᴴ * freeR (strType q T) Y.Λ.bim.r = 1 :=
  freeR_iso hM Y.Λ.bim.isRightActionOf (bimod_r_single_herm hM Y.Λ.bim)

include hM in
theorem bundle_freeL_iso (T : List Bool) :
    (freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l)ᴴ * freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l = 1 :=
  freeL_iso hM _ Y.Λ.bim.isLeftActionOf (bimod_l_single_herm hM Y.Λ.bim)

section Abstract

variable {A B U V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V]

/-- The compression of a partial isometry by isometries onto its source and its range. -/
theorem bundleCompress_intertwine (R : Matrix A B ℂ) (fR : Matrix B U ℂ) (fL : Matrix A V ℂ)
    (hR : fR * fRᴴ = Rᴴ * R) (hL : fL * fLᴴ = R * Rᴴ) (iR : fRᴴ * fR = 1) :
    R * fR = fL * (fLᴴ * R * fR) := by
  have e1 : R * fR = R * ((Rᴴ * R) * fR) := by
    rw [← hR, Matrix.mul_assoc fR, iR, Matrix.mul_one]
  rw [e1, ← Matrix.mul_assoc fL, ← Matrix.mul_assoc fL, hL]
  simp only [Matrix.mul_assoc]

theorem bundleCompress_unitary (R : Matrix A B ℂ) (fR : Matrix B U ℂ) (fL : Matrix A V ℂ)
    (hR : fR * fRᴴ = Rᴴ * R) (hL : fL * fLᴴ = R * Rᴴ) (iR : fRᴴ * fR = 1) (iL : fLᴴ * fL = 1) :
    (fLᴴ * R * fR)ᴴ * (fLᴴ * R * fR) = 1 ∧ (fLᴴ * R * fR) * (fLᴴ * R * fR)ᴴ = 1 := by
  constructor
  · have : (fLᴴ * R * fR)ᴴ * (fLᴴ * R * fR) = fRᴴ * ((Rᴴ * R) * (Rᴴ * R)) * fR := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc fL fLᴴ, hL]
      simp only [Matrix.mul_assoc]
    rw [this, ← hR]
    simp only [Matrix.mul_assoc, iR, Matrix.mul_one]
  · have : (fLᴴ * R * fR) * (fLᴴ * R * fR)ᴴ = fLᴴ * ((R * Rᴴ) * (R * Rᴴ)) * fL := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc fR fRᴴ, hR]
      simp only [Matrix.mul_assoc]
    rw [this, ← hL]
    simp only [Matrix.mul_assoc, iL, Matrix.mul_one]

end Abstract

include hM in
/-- **`R_{X,T} freeR = freeL R̲_{X,T}`**: the passage of the lift, read on the free modules. -/
theorem liftR_freeR (T : List Bool) :
    Y.R T * freeR (strType q T) Y.Λ.bim.r = freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l * bundlePass Y T :=
  bundleCompress_intertwine _ _ _ (bundle_freeR_range hM Y T) (bundle_freeL_range hM Y T) (bundle_freeR_iso hM Y T)

include hM in
/-- **`R̲_{X,T}` is unitary** (Lemma 15.57): `R̲^* R̲ = 1` and `R̲ R̲^* = 1`. -/
theorem bundlePass_unitary (T : List Bool) :
    (bundlePass Y T)ᴴ * bundlePass Y T = 1 ∧ bundlePass Y T * (bundlePass Y T)ᴴ = 1 :=
  bundleCompress_unitary _ _ _ (bundle_freeR_range hM Y T) (bundle_freeL_range hM Y T) (bundle_freeR_iso hM Y T)
    (bundle_freeL_iso hM Y T)

include hM in
/-- **`R̲_{X,T}` commutes with the lifted maps** (Lemma 15.57, by (L2)): for a map `f^♮ : X^♮ → X'^♮` of bimodules that
commutes with the passages through `T`, `R̲_{X',T} (f̲ ⊗ 1) = (1 ⊗ f̲) R̲_{X,T}`. -/
theorem bundlePass_natural {Xo' : Type} [Fintype Xo'] [DecidableEq Xo']
    {cX' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo') (Xo' × (G × strType q (padded T))) ℂ}
    (Y' : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo' cX') (fl : Matrix Y'.Λ.L Y.Λ.L ℂ)
    (hfl : BimodHom bundleSort Y.Λ.bim Y'.Λ.bim fl) (T : List Bool)
    (hT : Y'.R T * (fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ fl) * Y.R T) :
    bundlePass Y' T * (fl ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ fl) * bundlePass Y T := by
  unfold bundlePass
  calc (freeL ((shoreKindCharts M).strCarrier T) Y'.Λ.bim.l)ᴴ * Y'.R T * freeR (strType q T) Y'.Λ.bim.r *
        (fl ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))
      = (freeL ((shoreKindCharts M).strCarrier T) Y'.Λ.bim.l)ᴴ *
          (Y'.R T * (fl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) ℂ))) *
          freeR (strType q T) Y.Λ.bim.r := by
        rw [Matrix.mul_assoc _ (freeR (strType q T) Y'.Λ.bim.r), freeR_natural fl (fun η => (hfl η).2)]
        simp only [Matrix.mul_assoc]
    _ = ((freeL ((shoreKindCharts M).strCarrier T) Y'.Λ.bim.l)ᴴ *
          ((1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) (CodeFamily.Tup (shoreFamily M) bundleSort × strType q T) ℂ) ⊗ₖ fl)) * Y.R T *
          freeR (strType q T) Y.Λ.bim.r := by
        rw [hT]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [freeL_adj_natural _ fl (fun η => (hfl η).1) (bimod_l_single_herm hM Y.Λ.bim)
          (bimod_l_single_herm hM Y'.Λ.bim)]
        simp only [Matrix.mul_assoc]

theorem eq_of_gram_idem {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (R : Matrix A B ℂ)
    (h : (Rᴴ * R) * (Rᴴ * R) = Rᴴ * R) : R * (Rᴴ * R) = R := by
  have hz : (R * (Rᴴ * R) - R)ᴴ * (R * (Rᴴ * R) - R) = 0 := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub]
    have e1 : Rᴴ * R * Rᴴ * (R * (Rᴴ * R)) = Rᴴ * R := by
      calc Rᴴ * R * Rᴴ * (R * (Rᴴ * R)) = ((Rᴴ * R) * (Rᴴ * R)) * (Rᴴ * R) := by simp only [Matrix.mul_assoc]
        _ = Rᴴ * R := by rw [h, h]
    have e2 : Rᴴ * R * Rᴴ * R = Rᴴ * R := by rw [Matrix.mul_assoc (Rᴴ * R), h]
    have e3 : Rᴴ * (R * (Rᴴ * R)) = Rᴴ * R := by rw [← Matrix.mul_assoc, h]
    rw [e1, e2, e3]
    abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)

include hM in
/-- **The passage of the lift is the passage of the bundle on the free modules**: `freeL R̲_{X,T} freeR^* = R_{X,T}`. -/
theorem freeL_bundlePass_freeR (T : List Bool) :
    freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l * bundlePass Y T * (freeR (strType q T) Y.Λ.bim.r)ᴴ = Y.R T := by
  rw [← liftR_freeR hM Y T, Matrix.mul_assoc, bundle_freeR_range hM Y T]
  refine eq_of_gram_idem _ ?_
  rw [← bundle_freeR_range hM Y T, Matrix.mul_assoc, ← Matrix.mul_assoc _ (freeR (strType q T) Y.Λ.bim.r),
    bundle_freeR_iso hM Y T, Matrix.one_mul]

/-- **`R̲_{X,T}` read through a realisation** `ρ` of the lift: `ν⁻¹ ε_{T,T_X} (1 ⊗ ρ) (freeL R̲ freeR^*) (ρ^* ⊗ 1)
ε_{T_X,T}^*`, a map of strings with the list `𝒪` adjoined. -/
def bundlePassRealised (T : List Bool) (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) :
    Matrix (G × strType q (T ++ realPow n)) (G × strType q (realPow n ++ T)) ℂ :=
  ((ν : ℂ)⁻¹) • (strConcat (shoreKindCharts M) bundleSort T (realPow n) *
    (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
      (freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l * bundlePass Y T * (freeR (strType q T) Y.Λ.bim.r)ᴴ) *
      (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
    (strConcat (shoreKindCharts M) bundleSort (realPow n) T)ᴴ)

include hM in
/-- **`R̲_{X,T}` is realisable** (Lemma 15.57): read through a realisation `ρ` of the lift whose passages are realisable
(Lemma 15.46), it is a realisable map of strings. -/
theorem bundlePass_realisable {n : ℕ} {ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ} {ν : ℝ}
    (hρ : PassagesRealised Y n ρ ν) (T : List Bool) :
    (shoreKindCharts M).Realisable bundleSort (realPow n ++ T) (T ++ realPow n) (bundlePassRealised Y T n ρ ν) := by
  unfold bundlePassRealised
  rw [freeL_bundlePass_freeR hM Y T]
  exact hρ T

end Pass

end SymPlGH.Paper.Section15Steps
