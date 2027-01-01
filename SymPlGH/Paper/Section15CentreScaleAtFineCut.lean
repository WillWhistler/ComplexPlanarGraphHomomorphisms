module

public import SymPlGH.Paper.Section15PairsOfLoopsOverSummands
public import SymPlGH.Paper.Section15BundlesCentreProducts

/-!
# The scale of the product of the centre (Lemma 15.66)

At a fine cut the centre diagram of the vacuum `m (Z ⊗ Z) m^* = d_B⁻¹ Z` (`RangeCentre.comul_centre_mul`), with
`Z = e Λ` the loop projection on the vacuum and `m = k (e ⊗ e) μ e`, opens on the carriers
(`carrier_centreGram`). On the doubled wire, where `μ` is the product of `𝖢`, `e` the part of grade zero and `Λ` the
projection of the loops, it says that the product of the centre read through an isometry onto its range has the Gram
`(d_B k²)⁻¹`: **the scale of the product of the centre is `(d_B k²)⁻¹`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

/-- **The centre diagram of the vacuum on the carriers**: `m (Z ⊗ Z) m^* = d_B⁻¹ Z` with `Z = e Λ`. -/
theorem carrier_centreGram :
    PassedCarrier.mat c.cVMul * (PassedCarrier.mat (c.cVacE ≫ c.cLoop) ⊗ₖ PassedCarrier.mat (c.cVacE ≫ c.cLoop)) *
        (PassedCarrier.mat c.cVMul)ᴴ =
      ((c.vacuum.V.dB : ℂ))⁻¹ • PassedCarrier.mat (c.cVacE ≫ c.cLoop) := by
  have hcut := c.vacuum.V.comul_centre_mul
  rw [c.vacuum.sepMorW_eq_vac_loopProjH] at hcut
  have hZ := c.opens_vacE.comp c.opens_loop
  have h := Opens.eq c.r_pos ((c.opens_VMul.adjoint).comp ((hZ.tensor hZ).comp c.opens_VMul)) (hZ.smul _) hcut
  have h2 := congrArg PassedCarrier.mat h
  simp only [PassedCarrier.mat_comp, PassedCarrier.mat_adj, PassedCarrier.mat_tensorHom,
    PassedCarrier.mat_smul] at h2
  simp only [PassedCarrier.mat_comp]
  rw [← h2]

/-- The product of the vacuum on the carriers is `k (e ⊗ e) μ e`. -/
theorem mat_cVMul : PassedCarrier.mat c.cVMul = (c.vacuum.k : ℂ) •
    (PassedCarrier.mat c.cVacE * PassedCarrier.mat c.cHostMul *
      (PassedCarrier.mat c.cVacE ⊗ₖ PassedCarrier.mat c.cVacE)) := by
  unfold FineCut.cVMul
  simp only [PassedCarrier.mat_smul, PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom, Matrix.mul_assoc]

theorem sub_inj {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (e : A ≃ B)
    {M N : Matrix B B ℂ} (h : M.submatrix e e = N.submatrix e e) : M = N := by
  have h2 := congrArg (fun K => K.submatrix e.symm e.symm) h
  simpa [Matrix.submatrix_submatrix] using h2

theorem hLoop_herm : (hLoop c)ᴴ = hLoop c := by
  have h := ((loopProj_spec d true).2.2.2.1).hermitian
  rw [loopProj_eq_cLoop c, Matrix.conjTranspose_submatrix] at h
  exact sub_inj (hostEquiv d) h

theorem hVac_hLoop_comm : hVac c * hLoop c = hLoop c * hVac c := by
  have h := loopProj_comm d true
  rw [loopProj_eq_cLoop c, gradeZeroProj_eq_cVacE c, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv] at h
  exact (sub_inj (hostEquiv d) h).symm

/-- **The Gram of the product of the centre on the carriers**: read through an isometry `κ` onto the range of the
centre `Λ e`, the host product `μ` has `(κ^* μ (κ ⊗ κ)) (κ^* μ (κ ⊗ κ))^* = (d_B k²)⁻¹`. -/
theorem carrier_centre_gram {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (κ : Matrix c.cHost.Y Xo ℂ) (hκ : κᴴ * κ = 1)
    (hp : κ * κᴴ = PassedCarrier.mat c.cLoop * PassedCarrier.mat c.cVacE) :
    (κᴴ * PassedCarrier.mat c.cHostMul * (κ ⊗ₖ κ)) * (κᴴ * PassedCarrier.mat c.cHostMul * (κ ⊗ₖ κ))ᴴ =
      (((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2))⁻¹ • 1 := by
  have h := carrier_centreGram c
  rw [mat_cVMul, PassedCarrier.mat_comp] at h
  set E : Matrix c.cHost.Y c.cHost.Y ℂ := PassedCarrier.mat c.cVacE with hEdef
  set L : Matrix c.cHost.Y c.cHost.Y ℂ := PassedCarrier.mat c.cLoop with hLdef
  set Hm : Matrix c.cHost.Y (c.cHost.Y × c.cHost.Y) ℂ := PassedCarrier.mat c.cHostMul with hHm
  have hEe : E * E = E := hVac_idem c
  have hEh : Eᴴ = E := hVac_herm c
  have hEL : E * L = L * E := hVac_hLoop_comm c
  have hLE : L * E * E = L * E := by rw [Matrix.mul_assoc, hEe]
  have hELE : E * (L * E) = L * E := by rw [← Matrix.mul_assoc, hEL, hLE]
  have hκκ : κ * κᴴ * κ = κ := by rw [Matrix.mul_assoc, hκ, Matrix.mul_one]
  have hEk : E * κ = κ := by
    calc E * κ = E * (κ * κᴴ * κ) := by rw [hκκ]
      _ = (E * (L * E)) * κ := by rw [hp]; simp only [Matrix.mul_assoc]
      _ = κ := by rw [hELE, ← hp, hκκ]
  have hkE : κᴴ * E = κᴴ := by
    have := congrArg Matrix.conjTranspose hEk
    rwa [Matrix.conjTranspose_mul, hEh] at this
  have hKK : (κ ⊗ₖ κ) * (κ ⊗ₖ κ)ᴴ = (L * E) ⊗ₖ (L * E) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hp]
  have hmid : (E ⊗ₖ E) * ((L * E) ⊗ₖ (L * E)) * (E ⊗ₖ E)ᴴ = (L * E) ⊗ₖ (L * E) := by
    rw [Matrix.conjTranspose_kronecker, hEh, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hELE, hLE]
  have hk : (starRingEnd ℂ) (c.vacuum.k : ℂ) = c.vacuum.k := Complex.conj_ofReal _
  have hkey := congrArg (fun A => κᴴ * A * κ) h
  simp only at hkey
  have hR : κᴴ * ((c.vacuum.V.dB : ℂ)⁻¹ • (L * E)) * κ = (c.vacuum.V.dB : ℂ)⁻¹ • 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← hp]
    simp only [← Matrix.mul_assoc, hκ, Matrix.one_mul]
  rw [hR] at hkey
  have hL' : κᴴ * ((c.vacuum.k : ℂ) • (E * Hm * (E ⊗ₖ E)) * ((L * E) ⊗ₖ (L * E)) *
      ((c.vacuum.k : ℂ) • (E * Hm * (E ⊗ₖ E)))ᴴ) * κ =
      ((c.vacuum.k : ℂ) ^ 2) • ((κᴴ * Hm * (κ ⊗ₖ κ)) * (κᴴ * Hm * (κ ⊗ₖ κ))ᴴ) := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, hk]
    rw [show (c.vacuum.k : ℂ) * c.vacuum.k = (c.vacuum.k : ℂ) ^ 2 by ring]
    refine congrArg (fun A => ((c.vacuum.k : ℂ) ^ 2) • A) ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hEh,
      ← hKK, Matrix.conjTranspose_conjTranspose]
    calc κᴴ * (E * Hm * (E ⊗ₖ E) * ((κ ⊗ₖ κ) * (κ ⊗ₖ κ)ᴴ) * ((E ⊗ₖ E)ᴴ * (Hmᴴ * E))) * κ
        = (κᴴ * E) * Hm * ((E ⊗ₖ E) * ((κ ⊗ₖ κ) * (κ ⊗ₖ κ)ᴴ) * (E ⊗ₖ E)ᴴ) * Hmᴴ * (E * κ) := by
          simp only [Matrix.mul_assoc]
      _ = κᴴ * Hm * ((κ ⊗ₖ κ) * (κ ⊗ₖ κ)ᴴ) * Hmᴴ * κ := by
          rw [hkE, hEk, hKK, hmid]
      _ = κᴴ * Hm * (κ ⊗ₖ κ) * ((κ ⊗ₖ κ)ᴴ * (Hmᴴ * κ)) := by simp only [Matrix.mul_assoc]
  rw [hL'] at hkey
  have hk0 : (c.vacuum.k : ℂ) ≠ 0 := fun h0 => by
    have e := c.vacuum.k_mul; rw [h0, zero_mul] at e; exact zero_ne_one e
  have hd0 : (c.vacuum.V.dB : ℂ) ≠ 0 := RangeCentre.dB_ne_zero (B := c.vacuum.V)
  have h2 := congrArg (fun A => ((c.vacuum.k : ℂ) ^ 2)⁻¹ • A) hkey
  simp only [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hk0), one_smul] at h2
  rw [h2]
  refine congrArg (fun z : ℂ => z • (1 : Matrix Xo Xo ℂ)) ?_
  field_simp

/-- **The scale of the product of the centre** (Lemma 15.66): read through an isometry `ι` onto the range of the
centre `Z = Q Λ` of the doubled wire, the product of `𝖢` has the Gram `m₀ m₀^* = (d_B k²)⁻¹`, `d_B` and `k` the
scales of the vacuum of any fine cut. -/
theorem centreMul₀_gram_eq {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {ι : Matrix (stringWire d (loopWord true)) Xo ℂ} (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = centreProj d true) :
    centreMul₀ d true ι * (centreMul₀ d true ι)ᴴ = (((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2))⁻¹ • 1 := by
  set e := hostEquiv d with he
  set κ : Matrix (FineCodeData.HostLabel S T) Xo ℂ := ι.submatrix e.symm id with hκdef
  have hικ : ι = κ.submatrix e id := by
    rw [hκdef, Matrix.submatrix_submatrix]
    ext a b
    simp
  have hκ : κᴴ * κ = 1 := by
    rw [hκdef, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hι]
    rfl
  have hκp : κ * κᴴ = hLoop c * hVac c := by
    rw [hκdef, Matrix.conjTranspose_submatrix]
    erw [Matrix.submatrix_mul_equiv ι ιᴴ e.symm (Equiv.refl Xo) e.symm]
    rw [hp, centreProj,
      gradeZeroProj_eq_cVacE c, loopProj_eq_cLoop c, Matrix.submatrix_mul_equiv, Matrix.submatrix_submatrix]
    rw [← hVac_hLoop_comm c]
    ext a b
    simp [← he]
  have hkr : κ.submatrix e id ⊗ₖ κ.submatrix e id = (κ ⊗ₖ κ).submatrix (e.prodCongr e) id := by
    ext a b
    rfl
  set Hm : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ℂ :=
    PassedCarrier.mat c.cHostMul with hHm
  have hm : centreMul₀ d true ι = κᴴ * Hm * (κ ⊗ₖ κ) := by
    unfold centreMul₀
    rw [loopMul_eq_cHostMul c, hικ, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hkr]
    exact Matrix.submatrix_mul_equiv _ _ _ (e.prodCongr e) _
  rw [hm]
  exact carrier_centre_gram c κ hκ hκp

section Scale

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Selection SymPlGH.Paper.Section15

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The scale of the product of the centre is `(d_B k²)⁻¹`** (Lemma 15.66): `d_B` and `k` the scales of the vacuum
of any fine cut. -/
theorem centreScale_eq (hpc : IsPlace M bundleSort pc) (c : FineCut d) :
    ((centreScale M xfer roots conj keep positive d hpc : ℝ) : ℂ) =
      (((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2))⁻¹ := by
  set ι := (centreBundle M xfer roots conj keep positive d hpc).X.incl
  have hι : ιᴴ * ι = 1 := (centreBundle M xfer roots conj keep positive d hpc).X.iso
  have hp : ι * ιᴴ = centreProj d true := centreRange_range xfer conj keep
  have h1 := (centreBundle_gram M xfer roots conj keep positive d hpc).choose_spec.2
  change centreMul₀ d true ι * (centreMul₀ d true ι)ᴴ =
    ((centreScale M xfer roots conj keep positive d hpc : ℝ) : ℂ) • 1 at h1
  have h2 := centreMul₀_gram_eq c hι hp
  rw [h1] at h2
  obtain ⟨x⟩ : Nonempty (centreBundle M xfer roots conj keep positive d hpc).X.Xo := by
    by_contra hx
    rw [not_nonempty_iff] at hx
    have h0 : centreProj d true = 0 := by
      rw [← hp]
      ext i j
      simp [Matrix.mul_apply]
    have h3 := (centreProj_spec d true).2.2.2.2
    rw [h0, Matrix.zero_mulVec] at h3
    exact stringOnes_ne' d (loopWord true) h3.symm
  have e := congrFun (congrFun h2 x) x
  simpa using e

/-- **The constant of the count of the labels over a pair of summands is the order of `Γ₀`** (Lemma 15.66): the
scale `ρ` of the product of `J` (or of `J′`) over the square of the scale of the product of the centre is `|Γ_a|`,
for every fine cut and every summand `a` of its cut refined by the numbered centre. -/
theorem pairLoopsScale_div_centreScale_sq (hpc : IsPlace M bundleSort pc) (b : Bool) (c : FineCut d)
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt c)).r) :
    ((pairLoopsScale M xfer roots conj keep positive d hpc b : ℝ) : ℂ) /
        ((centreScale M xfer roots conj keep positive d hpc : ℝ) : ℂ) ^ 2 =
      (Nat.card (gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt c)) a) : ℂ) := by
  rw [← pairLoopsScale_mul_sq_eq_card_gradesWithLoop M xfer roots conj keep positive d hpc b c a,
    centreScale_eq M xfer roots conj keep positive d hpc c]
  field_simp

end Scale

end SymPlGH.Paper.Section15Steps
