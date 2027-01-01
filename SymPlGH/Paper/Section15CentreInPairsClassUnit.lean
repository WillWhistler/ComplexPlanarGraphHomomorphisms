module

public import SymPlGH.Paper.Section15CentreInPairsCentral

@[expose] public section

/-!
# Lemmas 15.66, 15.67: the unit of the equal-labels part of `Z̲ ⊗ Z̲`, and the count of the two insertions

The unit `u_Z ⊗ u_Z` of the object `Z ⊗ Z` is a map of `𝔉₀` from the unit object (`centrePairUnit`); its lift,
applied to the lifted unit of the unit object and carried into `Z̲ ⊗ Z̲` by the identification `U` of rule (L2)
(`U U^* = π_=`), is the state `p` of the words `[Z, Z]` (`centreClassState`): the unit of the part of `Z̲ ⊗ Z̲` on
which the two pairs of labels are equal. The pairing of the product of the two insertions of the centre with the unit
of `J` is `κ p^*`, `κ = c_J / c_Z²` (`centreClassState_count`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]

variable {Xo Xo' Xu : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo'] [Fintype Xu] [DecidableEq Xu]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cXu : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xu)
    (Xu × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × (Xo × Xo))
    ((Xo × Xo) × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX'₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × (Xo' × Xo'))
    ((Xo' × Xo') × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX} {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'}
  {Yu : PlaceLift (M := M) (sort := sort) (pc := pc) Xu cXu}
  {Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) (Xo × Xo) cX₂}
  {Y'₂ : PlaceLift (M := M) (sort := sort) (pc := pc) (Xo' × Xo') cX'₂}

/-- **A pairing of two lifted maps through a bundled product, from its object form**: if
`u'^* m' (f ⊗ g) = κ k^*` on the objects, then `u'^♮* m̲' (f^♮ ⊗ g^♮) = κ k^♮* U^*` on the bundles. -/
theorem liftedPair_count (hpc : IsPlace M sort pc) {U : Matrix (Y.Λ.L × Y.Λ.L) Y₂.Λ.L ℂ}
    {U' : Matrix (Y'.Λ.L × Y'.Λ.L) Y'₂.Λ.L ℂ} {m' : Matrix Xo' (Xo' × Xo') ℂ} {ml' : Matrix Y'.Λ.L Y'₂.Λ.L ℂ}
    {u' : Matrix Xo' Xu ℂ} {ul' : Matrix Y'.Λ.L Yu.Λ.L ℂ} {f g : Matrix Xo' Xo ℂ} {fl gl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    {k : Matrix (Xo × Xo) Xu ℂ} {kl : Matrix Y₂.Λ.L Yu.Λ.L ℂ} (κ : ℂ)
    (hU : IsProductLift Y Y Y₂ (1 : Matrix (Xo × Xo) (Xo × Xo) ℂ) U)
    (hU' : IsProductLift Y' Y' Y'₂ (1 : Matrix (Xo' × Xo') (Xo' × Xo') ℂ) U') (hml' : IsLiftOf Y'₂ Y' m' ml')
    (hul' : IsLiftOf Yu Y' u' ul') (hf : IsLiftOf Y Y' f fl) (hg : IsLiftOf Y Y' g gl) (hk : IsLiftOf Yu Y₂ k kl)
    (h : u'ᴴ * m' * (f ⊗ₖ g) = κ • kᴴ) :
    ul'ᴴ * (ml' * U'ᴴ) * (fl ⊗ₖ gl) = κ • (klᴴ * Uᴴ) := by
  have hua' := isLiftOf_adjoint hpc hul'
  have hka := isLiftOf_adjoint hpc hk
  refine liftedMixed_cancel hpc hU ?_ ?_ ?_
  · have e : fl ⊗ₖ gl = ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ gl) * (fl ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hl := balanceWith_map_left (sort := sort) (rX := Y.Λ.bim.r) (rX' := Y'.Λ.bim.r) (lZ := Y.Λ.bim.l) (A := fl)
      (fun η => (hf.1 η).2)
    have hr := balanceWith_map_right (sort := sort) (rX := Y'.Λ.bim.r) (lZ := Y.Λ.bim.l) (lZ' := Y'.Λ.bim.l)
      (A := gl) (fun η => (hg.1 η).1)
    calc ul'ᴴ * (ml' * U'ᴴ) * (fl ⊗ₖ gl) * balanceWith sort Y.Λ.bim.r Y.Λ.bim.l
        = ul'ᴴ * (ml' * U'ᴴ) * (((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ gl) *
            ((fl ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort Y.Λ.bim.r Y.Λ.bim.l)) := by
          rw [e]; simp only [Matrix.mul_assoc]
      _ = ul'ᴴ * (ml' * U'ᴴ * balanceWith sort Y'.Λ.bim.r Y'.Λ.bim.l) * (fl ⊗ₖ gl) := by
          rw [hl, ← Matrix.mul_assoc ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ gl), hr, e]; simp only [Matrix.mul_assoc]
      _ = ul'ᴴ * (ml' * U'ᴴ) * (fl ⊗ₖ gl) := by rw [liftedProduct_bal hU' hml']
  · rw [Matrix.smul_mul, Matrix.mul_assoc, ← hU.2.1, ← Matrix.mul_assoc Uᴴ, hU.1, Matrix.one_mul]
  · have e1 : (1 : Matrix Gm Gm ℂ) ⊗ₖ (fl ⊗ₖ gl) * padProd Y.Λ.φ Y.Λ.φ =
        padProd Y'.Λ.φ Y'.Λ.φ * ((f ⊗ₖ g) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [padProd_one_kron, ← hf.2.1, ← hg.2.1, padProd_mul_kron]
    have hL : (1 : Matrix Gm Gm ℂ) ⊗ₖ (ul'ᴴ * (ml' * U'ᴴ) * (fl ⊗ₖ gl)) * padProd Y.Λ.φ Y.Λ.φ =
        Yu.Λ.φ * ((u'ᴴ * m' * (f ⊗ₖ g)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [one_kron_mul_split (ul'ᴴ * (ml' * U'ᴴ)), one_kron_mul_split ul'ᴴ, Matrix.mul_assoc, e1,
        Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Gm Gm ℂ) ⊗ₖ (ml' * U'ᴴ)), liftedProduct_pad hU' hml']
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc _ Y'.Λ.φ, ← hua'.2.1]
      simp only [Matrix.mul_assoc]
      rw [← kron_one_mul_split m' (f ⊗ₖ g), ← kron_one_mul_split u'ᴴ]
    have hR : (1 : Matrix Gm Gm ℂ) ⊗ₖ (κ • (klᴴ * Uᴴ)) * padProd Y.Λ.φ Y.Λ.φ =
        Yu.Λ.φ * ((κ • kᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [Matrix.kronecker_smul, Matrix.smul_mul, Matrix.smul_kronecker, Matrix.mul_smul, one_kron_mul_split,
        Matrix.mul_assoc, productLift_phi_one_adj hU, ← hka.2.1]
    rw [hL, hR, h]

end Generic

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)

/-- **The unit of `Z ⊗ Z`**, `u_Z ⊗ u_Z`, as a map from the unit object. -/
def centrePairUnit :
    Matrix ((centreWithProduct M xfer roots conj keep positive d hpc).B.juxt
        (centreWithProduct M xfer roots conj keep positive d hpc).B).X.Xo
      (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ :=
  Matrix.of fun p _ => (centreWithProduct M xfer roots conj keep positive d hpc).u p.1 () *
    (centreWithProduct M xfer roots conj keep positive d hpc).u p.2 ()

/-- **The unit of `Z ⊗ Z` is a nonzero multiple of a map of `𝔉₀`**: the compression of `𝟙 ⊗ 𝟙`. -/
theorem centrePairUnit_F0 :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X
      ((centreWithProduct M xfer roots conj keep positive d hpc).B.juxt
        (centreWithProduct M xfer roots conj keep positive d hpc).B).X
      (c • centrePairUnit M xfer roots conj keep positive d hpc) := by
  have hs := centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  refine ⟨((((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ)) ^ 2)⁻¹,
    inv_ne_zero (pow_ne_zero 2 hs), ?_⟩
  have h := F0Map.of_raw xfer conj keep (unitBundle M xfer roots conj keep positive d hpc).X
    ((centreWithProduct M xfer roots conj keep positive d hpc).B.juxt
      (centreWithProduct M xfer roots conj keep positive d hpc).B).X
    (FineMap.juxt (loopOnes_fineMap true) (loopOnes_fineMap true))
  refine (congrArg _ ?_).mpr h
  ext ⟨a, c⟩ u
  simp only [centrePairUnit, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [centreWithProduct_u]
  simp only [Matrix.smul_apply, smul_eq_mul, centreUnit₀, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id, Matrix.of_apply, mul_one]
  have hu : ∀ x, (unitBundle M xfer roots conj keep positive d hpc).X.incl x u = 1 := fun x => by
    cases x; cases u; exact Matrix.one_apply_eq _
  simp only [hu, mul_one, Fintype.sum_unique]
  rw [Equiv.sum_comp (stringAppendEquiv d (centreWithProduct M xfer roots conj keep positive d hpc).B.X.word
    (centreWithProduct M xfer roots conj keep positive d hpc).B.X.word)
    (fun p => star ((centreWithProduct M xfer roots conj keep positive d hpc).B.X.incl p.1 a *
      (centreWithProduct M xfer roots conj keep positive d hpc).B.X.incl p.2 c))]
  rw [Fintype.sum_prod_type]
  simp only [star_mul', ← Finset.sum_mul_sum]
  field_simp
  haveI : Unique (unitBundle M xfer roots conj keep positive d hpc).X.Xo := inferInstanceAs (Unique Unit)
  haveI : Unique (stringWire d (unitBundle M xfer roots conj keep positive d hpc).X.word) :=
    inferInstanceAs (Unique Unit)
  conv_rhs => rw [Fintype.sum_unique]
  rfl

/-- The lift of the unit of `Z ⊗ Z` (rule (L2)). -/
def centrePairUnitLift :
    Matrix ((centreWithProduct M xfer roots conj keep positive d hpc).B.juxt
        (centreWithProduct M xfer roots conj keep positive d hpc).B).L
      (unitBundle M xfer roots conj keep positive d hpc).L ℂ :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (centrePairUnit_F0 M xfer roots conj keep positive d hpc)).choose

theorem centrePairUnitLift_isLift :
    IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base
      ((centreWithProduct M xfer roots conj keep positive d hpc).B.juxt
        (centreWithProduct M xfer roots conj keep positive d hpc).B).base
      (centrePairUnit M xfer roots conj keep positive d hpc) (centrePairUnitLift M xfer roots conj keep positive d hpc) :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (centrePairUnit_F0 M xfer roots conj keep positive d hpc)).choose_spec

/-- **The unit of the equal-labels part of `Z̲ ⊗ Z̲`**, as a column: `U (u_Z ⊗ u_Z)^♮ u_∅(𝟙)`. -/
def centreClassCol :
    Matrix ((centreWithProduct M xfer roots conj keep positive d hpc).B.L ×
      (centreWithProduct M xfer roots conj keep positive d hpc).B.L) Unit ℂ :=
  (centreWithProduct M xfer roots conj keep positive d hpc).U *
    centrePairUnitLift M xfer roots conj keep positive d hpc * unitLiftCol (hpc := hpc)

/-- **The class state `p`**: the unit of the equal-labels part of `Z̲ ⊗ Z̲`, a state of the words `[Z, Z]` of the
family. -/
def centreClassState :
    Matrix ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word [centreSort, centreSort])
      ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word []) ℂ :=
  (centreClassCol M xfer roots conj keep positive d hpc).submatrix
    (wordTwo (fun s => ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).code s).H) centreSort centreSort)
    (fun _ => ())

variable {M xfer roots conj keep positive d hpc}

/-- The object form of the count with the unit of `Z ⊗ Z`: `u_J^* m_J (f ⊗ g) = κ (u_Z ⊗ u_Z)^*`. -/
theorem centreInsert_count_pairUnit :
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).uᴴ *
        (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).m *
        (centreLeftMap M xfer roots conj keep positive d hpc ⊗ₖ centreRightMap M xfer roots conj keep positive d hpc) =
      centreInsertScale M xfer roots conj keep positive d hpc • (centrePairUnit M xfer roots conj keep positive d hpc)ᴴ := by
  rw [centreInsert_count]
  congr 1
  ext u ⟨a, c⟩
  simp only [centrePairUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_mul', id]

/-- **The count on the lifts**: `u_J^♮* m̲_J (f^♮ ⊗ g^♮) = κ (u_Z ⊗ u_Z)^♮* U^*`. -/
theorem centreInsert_count_lifted :
    HMul.hMul (HMul.hMul (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).flᴴ
        (HMul.hMul (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).ml (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).Uᴴ))
        (centreLeftLift M xfer roots conj keep positive d hpc ⊗ₖ centreRightLift M xfer roots conj keep positive d hpc) =
      centreInsertScale M xfer roots conj keep positive d hpc •
        HMul.hMul (centrePairUnitLift M xfer roots conj keep positive d hpc)ᴴ (centreWithProduct M xfer roots conj keep positive d hpc).Uᴴ :=
  liftedPair_count hpc _ (centreWithProduct M xfer roots conj keep positive d hpc).hU
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).hU
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).hml
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).hfl
    (centreLeftLift_isLift M xfer roots conj keep positive d hpc) (centreRightLift_isLift M xfer roots conj keep positive d hpc)
    (centrePairUnitLift_isLift M xfer roots conj keep positive d hpc) centreInsert_count_pairUnit

/-- **The count on the bundled codes**: `η_J^* m̲_J (f^♮ ⊗ g^♮) = κ p^*`. -/
theorem centreInsert_count_code :
    HMul.hMul (HMul.hMul ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.η)ᴴ (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.m)
        (id (centreLeftLift M xfer roots conj keep positive d hpc ⊗ₖ centreRightLift M xfer roots conj keep positive d hpc) :
          Matrix ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H × (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H) ((centreWithProduct M xfer roots conj keep positive d hpc).code.H × (centreWithProduct M xfer roots conj keep positive d hpc).code.H) ℂ) =
      centreInsertScale M xfer roots conj keep positive d hpc •
        (id (centreClassCol M xfer roots conj keep positive d hpc)ᴴ : Matrix Unit ((centreWithProduct M xfer roots conj keep positive d hpc).code.H × (centreWithProduct M xfer roots conj keep positive d hpc).code.H) ℂ) := by
  simp only [id]
  rw [code_eta_eq, Matrix.conjTranspose_mul]
  have k := congrArg (fun A => (unitLiftCol (hpc := hpc))ᴴ * A) (centreInsert_count_lifted (M := M) (xfer := xfer)
    (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc))
  simp only [Matrix.mul_smul, ← Matrix.mul_assoc] at k
  simp only [BundleWithProduct.code, bundleProductMap, ← Matrix.mul_assoc]
  rw [k, centreClassCol, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **(P2) The count of the two insertions with the class state**: on the words of the family,
`(η_J)^* m_J (f ⊗ g) = κ p^*`, `κ = c_J / c_Z²` (`centreInsertScale`), `p` the unit of the equal-labels part of
`Z̲ ⊗ Z̲` (`centreClassState`). -/
theorem centreClassState_count :
    HMul.hMul (HMul.hMul ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).unitGen (pairLoopsSort true))ᴴ ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).mulGen (pairLoopsSort true)))
        (id (wordKron (centreLeftWord M xfer roots conj keep positive d hpc lxfer)
          (centreRightWord M xfer roots conj keep positive d hpc lxfer)) :
          Matrix ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word [pairLoopsSort true, pairLoopsSort true]) ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word [centreSort, centreSort]) ℂ) =
      centreInsertScale M xfer roots conj keep positive d hpc •
        (centreClassState M xfer roots conj keep positive d hpc lxfer)ᴴ := by
  have hk := centreInsert_count_code (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (hpc := hpc)
  simp only [id] at hk
  exact oneWordMap_pair_count _ (pairLoopsFamily_P_pair M xfer roots conj keep positive d hpc lxfer) _ _ _ _ hk

end SymPlGH.Paper.Section15Steps
