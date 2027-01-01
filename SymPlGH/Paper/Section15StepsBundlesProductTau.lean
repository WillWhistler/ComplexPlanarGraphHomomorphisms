module

public import SymPlGH.Paper.Section15StepsBundlesProductPass
public import SymPlGH.Paper.Section15StepsBundlesCrossRealised
public import SymPlGH.Paper.Section15StepsBundlesPhiNatural
public import SymPlGH.Paper.Section15StepsBundlesTauRealIntertwinePlace
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsCore
public import SymPlGH.Paper.Section15StepsLiftsRealisationJuxt
public import SymPlGH.Paper.Section15StepsLiftsStringReadoutProducts
public import SymPlGH.Paper.Section15StepsLiftsRuleProductStrings
public import SymPlGH.Paper.Section15StepsLiftsInverseConcrete
public import SymPlGH.Paper.Section15StepsLiftsInverseConcreteAssembly
public import SymPlGH.Paper.Section15StepsAssemblyConcreteRealisations

/-!
# Section 15.11, Lemma 15.58: the coarse label wires pass the bundle of `X ⊗ Y` factor by factor

Let `U : (X ⊗ Y)^♮ → X^♮ ⊗ Y^♮` identify the bundle of a juxtaposition with the product of the bundles over `𝒪`
(rule (L2)). The passage `τ` of the two coarse numbers through a bundle (Lemma 15.56) is read through the realisation:
`(ρ_X ⊗ 1) τ_X = Φ_{T_X} (1 ⊗ ρ_X)`, `Φ_T` the passage of `𝒪` through `𝒪 ⊗ T`. The realisation of the juxtaposition is
`ρ_{X⊗Y} = K U` with `K = ε (ρ_X ⊗ ρ_Y)`, `ε` the concatenation of the two strings (Lemma 15.46 at the strings, the lifted
inclusions and the square `U_W ι_{X⊗Y}^♮ = (ι_X^♮ ⊗ ι_Y^♮) U`), and `K^* K = ν_X ν_Y U U^*`. The concatenation commutes with
the passages of `𝒪`; so

  `τ_{X ⊗ Y}` read through `U` is `τ_X` followed by `τ_Y`: `(τ_X ⊗ 1)(1 ⊗ τ_Y) (1 ⊗ U) = (U ⊗ 1) τ_{X⊗Y}`.

* `commutesPass_of_realised`: the algebra, from `K U = ρ`, `K^* K = ν U U^*` and the unitarity of the passages;
* `stringJuxt_juxt_incl`: the inclusion of `X ⊗ Y` read on the two strings;
* `prodLift_incl_square`: `U_W ι_{X⊗Y}^♮ = (ι_X^♮ ⊗ ι_Y^♮) U`, by the paddings `φ`;
* `realOf_juxt`: `ρ_{X⊗Y} = ε (ρ_X ⊗ ρ_Y) U`;
* `bundleReal_juxt`, `bundleReal_juxt_gram`: the same for the bundle of `X ⊗ Y`, and `K^* K = ν_X ν_Y U U^*`;
* `bundleTau_juxt`: **the passage of the coarse numbers through the bundle of `X ⊗ Y`**;
* `bundleTau_juxt_adj`: the same for the reverse passages, as a successive passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Algebra

variable {Dw Tw Lx Ly LP : Type} [Fintype Dw] [DecidableEq Dw] [Fintype Tw] [DecidableEq Tw] [Fintype Lx]
  [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly] [Fintype LP] [DecidableEq LP]

/-- **A passage through a product, from a realisation**: if `K` and `ρ = K U` carry the passages `S`, `τ` to the same
passage `Φ`, `K^* K = ν U U^*` with `ν ≠ 0`, `U` an isometry and `τ`, `S` unitary, then `U` carries `τ` to `S`. -/
theorem commutesPass_of_realised (K : Matrix Tw (Lx × Ly) ℂ) (U : Matrix (Lx × Ly) LP ℂ) (ρ : Matrix Tw LP ℂ)
    (τ : Matrix (LP × Dw) (Dw × LP) ℂ) (S : Matrix ((Lx × Ly) × Dw) (Dw × (Lx × Ly)) ℂ)
    (Φ : Matrix (Tw × Dw) (Dw × Tw) ℂ) (ν : ℂ) (hν : ν ≠ 0) (hK : CommutesPass S Φ K) (hρ : CommutesPass τ Φ ρ)
    (hKU : K * U = ρ) (hgram : Kᴴ * K = ν • (U * Uᴴ)) (hU : Uᴴ * U = 1) (hτ : τᴴ * τ = 1) (hS : Sᴴ * S = 1) :
    CommutesPass τ S U := by
  obtain ⟨E, hE⟩ : ∃ E, E = U * Uᴴ := ⟨_, rfl⟩
  have hEU : E * U = U := by rw [hE, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hEh : Eᴴ = E := by rw [hE, conjTranspose_mul, conjTranspose_conjTranspose]
  have hEE : E * E = E := by rw [hE, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
  obtain ⟨F, hF⟩ : ∃ F, F = E ⊗ₖ (1 : Matrix Dw Dw ℂ) := ⟨_, rfl⟩
  have hFh : Fᴴ = F := by rw [hF, conjTranspose_kronecker, conjTranspose_one, hEh]
  have hFF : F * F = F := by rw [hF, ← Matrix.mul_kronecker_mul, hEE, Matrix.one_mul]
  obtain ⟨V, hV⟩ : ∃ V, V = S * ((1 : Matrix Dw Dw ℂ) ⊗ₖ U) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = (U ⊗ₖ (1 : Matrix Dw Dw ℂ)) * τ := ⟨_, rfl⟩
  -- `(K ⊗ 1) V = (K ⊗ 1) W`
  have h1 : (K ⊗ₖ (1 : Matrix Dw Dw ℂ)) * V = (K ⊗ₖ (1 : Matrix Dw Dw ℂ)) * W := by
    have hK' : Φ * ((1 : Matrix Dw Dw ℂ) ⊗ₖ K) = (K ⊗ₖ (1 : Matrix Dw Dw ℂ)) * S := hK
    have hρ' : Φ * ((1 : Matrix Dw Dw ℂ) ⊗ₖ ρ) = (ρ ⊗ₖ (1 : Matrix Dw Dw ℂ)) * τ := hρ
    rw [hV, hW, ← Matrix.mul_assoc, ← hK', Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hKU, hρ',
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hKU]
  -- multiplied by `K^* ⊗ 1`: `F V = W`
  have h2 : F * V = W := by
    have eL : ∀ Z : Matrix ((Lx × Ly) × Dw) (Dw × LP) ℂ,
        (Kᴴ ⊗ₖ (1 : Matrix Dw Dw ℂ)) * ((K ⊗ₖ (1 : Matrix Dw Dw ℂ)) * Z) = ν • (F * Z) := by
      intro Z
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hgram, Matrix.smul_kronecker,
        Matrix.smul_mul, hF, hE]
    have k := congrArg (fun Z => (Kᴴ ⊗ₖ (1 : Matrix Dw Dw ℂ)) * Z) h1
    simp only [eL] at k
    calc F * V = F * W := smul_right_injective _ hν k
      _ = W := by rw [hF, hW, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hEU]
  have h_vv : Vᴴ * V = 1 := by
    rw [hV, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hS, Matrix.one_mul, conjTranspose_kronecker,
      conjTranspose_one, ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one]
  have hWW : Wᴴ * W = 1 := by
    rw [hW, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (U ⊗ₖ _), conjTranspose_kronecker,
      conjTranspose_one, ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul, hτ]
  have hVFV : Vᴴ * (F * V) = 1 := by
    rw [← hWW, ← h2, conjTranspose_mul, hFh, Matrix.mul_assoc, ← Matrix.mul_assoc F, hFF]
  have hWV : Wᴴ * V = 1 := by rw [← h2, conjTranspose_mul, hFh, Matrix.mul_assoc, hVFV]
  have hVW : Vᴴ * W = 1 := by rw [← h2, hVFV]
  have hz : (V - W)ᴴ * (V - W) = 0 := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h_vv, hVW, hWV, hWW]
    simp
  have hVeq : V = W := sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)
  show S * ((1 : Matrix Dw Dw ℂ) ⊗ₖ U) = (U ⊗ₖ (1 : Matrix Dw Dw ℂ)) * τ
  rw [← hV, ← hW]
  exact hVeq

/-- **The reverse passages, as a successive passage**: if `U` carries `τ` to `S = (τ_X ⊗ 1)(1 ⊗ τ_Y)` and all three
passages are unitary, `(1 ⊗ U) τ^* = (τ_X^* ⊗ 1)(1 ⊗ τ_Y^*) (U ⊗ 1)`. -/
theorem commutesPass_adj_of_unitary (τ : Matrix (LP × Dw) (Dw × LP) ℂ) (S : Matrix ((Lx × Ly) × Dw) (Dw × (Lx × Ly)) ℂ)
    (U : Matrix (Lx × Ly) LP ℂ) (h : CommutesPass τ S U) (hτ : τ * τᴴ = 1) (hS : Sᴴ * S = 1) :
    ((1 : Matrix Dw Dw ℂ) ⊗ₖ U) * τᴴ = Sᴴ * (U ⊗ₖ (1 : Matrix Dw Dw ℂ)) := by
  have h' : S * ((1 : Matrix Dw Dw ℂ) ⊗ₖ U) = (U ⊗ₖ (1 : Matrix Dw Dw ℂ)) * τ := h
  calc ((1 : Matrix Dw Dw ℂ) ⊗ₖ U) * τᴴ = Sᴴ * S * ((1 : Matrix Dw Dw ℂ) ⊗ₖ U) * τᴴ := by rw [hS, Matrix.one_mul]
    _ = Sᴴ * ((U ⊗ₖ (1 : Matrix Dw Dw ℂ)) * (τ * τᴴ)) := by
        rw [Matrix.mul_assoc Sᴴ, h']; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hτ, Matrix.mul_one]

end Algebra

section Successive

variable {Z X Y : Type} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The successive passage of two wires is the successive cable passage. -/
theorem successivePass_eq_cable (cX : Matrix (Z × X) (X × Z) ℂ) (cY : Matrix (Z × Y) (Y × Z) ℂ) :
    successivePass cX cY = successiveCablePassage cX cY := by
  ext ⟨z, x, y⟩ ⟨⟨x', y'⟩, z'⟩
  simp only [successivePass, successiveCablePassage, passageBlock, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, id, Fintype.sum_prod_type, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single x' (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

end Successive

section Strings

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The inclusion of `X ⊗ Y`, read on the two strings**: `j_{A,B} ι_{X⊗Y} = ι_X ⊗ ι_Y`. -/
theorem stringJuxt_juxt_incl (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (X Y : GradeZeroRange M d sort pc FP) :
    stringJuxt d X.word Y.word * (X.juxt xfer conj keep Y).incl = X.incl ⊗ₖ Y.incl := by
  ext p x
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single ((stringAppendEquiv d X.word Y.word).symm p)]
  · simp [stringJuxt, GradeZeroRange.juxt]
  · intro b _ hb
    have : stringAppendEquiv d X.word Y.word b ≠ p := fun e => hb (by rw [← e, Equiv.symm_apply_apply])
    simp [stringJuxt, this]
  · simp

/-- **The lifted inclusions of `X`, `Y` and `X ⊗ Y` into their strings form a square with the identifications of rule
(L2)**: `U_W ι_{X⊗Y}^♮ = (ι_X^♮ ⊗ ι_Y^♮) U`, both sides having the padding `(φ_{W_X} ⊗ 1)(1 ⊗ φ_{W_Y})(ι_X ⊗ ι_Y ⊗ 1)`. -/
theorem prodLift_incl_square (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (hpc : IsPlace M sort pc) {X Y : GradeZeroRange M d sort pc FP} (YX : Lifted X) (YY : Lifted Y)
    (YP : Lifted (X.juxt xfer conj keep Y)) {U : Matrix (YX.Λ.L × YY.Λ.L) YP.Λ.L ℂ}
    (hU : IsProductLift YX YY YP (1 : Matrix (X.Xo × Y.Xo) (X.Xo × Y.Xo) ℂ) U)
    (WA : LiftedString (FP := FP) X.word) (WB : LiftedString (FP := FP) Y.word)
    (WAB : LiftedString (FP := FP) (X.word ++ Y.word)) {Uw : Matrix (WA.Λ.L × WB.Λ.L) WAB.Λ.L ℂ}
    (hUw : IsProductLift WA WB WAB (stringJuxt d X.word Y.word) Uw)
    {ilX : Matrix WA.Λ.L YX.Λ.L ℂ} {ilY : Matrix WB.Λ.L YY.Λ.L ℂ} {ilP : Matrix WAB.Λ.L YP.Λ.L ℂ}
    (hX : IsLiftOf YX WA X.incl ilX) (hY : IsLiftOf YY WB Y.incl ilY)
    (hP : IsLiftOf YP WAB (X.juxt xfer conj keep Y).incl ilP) :
    Uw * ilP = (ilX ⊗ₖ ilY) * U := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  refine cancel_phi YP.Λ.φ (legSize M) (shore_size_ne_zero M) (lift_ptrL_phi hpc YP) ?_
  have hφU : (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ U * YP.Λ.φ = prodPhi YX YY := by
    have k := hU.2.2.2.2.2.1
    rw [← prodPhi_eq_kron, Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.mul_one] at k
    exact k
  have hφUw : (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ Uw * WAB.Λ.φ =
      prodPhi WA WB * (stringJuxt d X.word Y.word ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ)) := by
    have k := hUw.2.2.2.2.2.1
    rw [← prodPhi_eq_kron] at k
    rw [← k, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (stringJuxt_unitary _ _).1,
      Matrix.one_kronecker_one, Matrix.mul_one]
  have e1 : (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ (Uw * ilP) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ Uw) *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ilP) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have e2 : (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ((ilX ⊗ₖ ilY) * U) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ (ilX ⊗ₖ ilY)) *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ U) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [e1, e2, Matrix.mul_assoc, ← hP.2.1, ← Matrix.mul_assoc, hφUw, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, stringJuxt_juxt_incl xfer conj keep X Y, Matrix.mul_assoc, hφU, prodPhi_lift hX hY]

end Strings

section Bundles

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- The two strings of the realisations of `X` and `Y`, concatenated, are the string of the realisation of `X ⊗ Y`. -/
theorem realPow_juxt_word :
    realPow (wordLen B.X.word) ++ realPow (wordLen B'.X.word) = realPow (wordLen (B.juxt B').X.word) := by
  show realPow (wordLen B.X.word) ++ realPow (wordLen B'.X.word) = realPow (wordLen (B.X.word ++ B'.X.word))
  rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]

/-- The readout at the place of `𝒪`. -/
noncomputable abbrev bundleJ : Readout M d bundleSort :=
  placeReadout M d bundleSort pc (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc)

/-- **`K = ε (ρ_X ⊗ ρ_Y)`**: the realisations of the two bundles, concatenated. -/
noncomputable abbrev bundleJuxtK :
    Matrix ((shoreFamily M).Tup bundleSort × strType q (realPow (wordLen (B.juxt B').X.word)))
      (B.base.Λ.L × B'.base.Λ.L) ℂ :=
  strConcatTo (shoreKindCharts M) bundleSort (realPow (wordLen B.X.word)) (realPow (wordLen B'.X.word))
      (realPow (wordLen (B.juxt B').X.word)) (realPow_juxt_word M xfer roots conj keep positive d B B') *
    (realOf (bundleJ M xfer roots conj keep positive d (hpc := hpc)) B.base ⊗ₖ
      realOf (bundleJ M xfer roots conj keep positive d (hpc := hpc)) B'.base)

/-- **The realisation of the bundle of `X ⊗ Y`** is `K U`, for the identification `U` of rule (L2). -/
theorem bundleReal_juxt {U : Matrix (B.base.Λ.L × B'.base.Λ.L) (B.juxt B').base.Λ.L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    realOf (bundleJ M xfer roots conj keep positive d (hpc := hpc)) (B.juxt B').base =
      bundleJuxtK M xfer roots conj keep positive d B B' * U := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have hex := Corner.bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc
  obtain ⟨WA⟩ := hex.2 B.X.word
  obtain ⟨WB⟩ := hex.2 B'.X.word
  obtain ⟨WAB⟩ := hex.2 (B.X.word ++ B'.X.word)
  obtain ⟨ilX, hilX⟩ := isLiftOf_incl_exists xfer conj keep hpc B.base WA
  obtain ⟨ilY, hilY⟩ := isLiftOf_incl_exists xfer conj keep hpc B'.base WB
  obtain ⟨ilP, hilP⟩ := isLiftOf_incl_exists xfer conj keep hpc (B.juxt B').base WAB
  obtain ⟨Uw, hUw⟩ := rule_L2_product_string hpc B.X.word B'.X.word WA WB WAB
  have hrd := Corner.bothSides_stringReadout M xfer roots conj keep positive d hpc hex.2
  have hsq := prodLift_incl_square xfer conj keep hpc B.base B'.base (B.juxt B').base hU WA WB WAB hUw hilX hilY hilP
  have hX := realOf_eq_realOfString_mul hpc (bundleJ M xfer roots conj keep positive d (hpc := hpc)) B.base WA
    ilX hilX
  have hY := realOf_eq_realOfString_mul hpc (bundleJ M xfer roots conj keep positive d (hpc := hpc)) B'.base WB
    ilY hilY
  have hP := realOf_eq_realOfString_mul hpc (bundleJ M xfer roots conj keep positive d (hpc := hpc))
    (B.juxt B').base WAB ilP hilP
  have happ := realOfString_append hpc hrd WA WB WAB Uw hUw
  refine hP.trans ((congrArg (fun Z => Z * ilP) happ).trans ?_)
  simp only
  rw [bundleJuxtK, hX, hY, Matrix.mul_kronecker_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, hsq]

/-- **`K^* K = ν_X ν_Y U U^*`**: the Gram matrix of the concatenated realisations is the balance over `𝒪`. -/
theorem bundleReal_juxt_gram {U : Matrix (B.base.Λ.L × B'.base.Λ.L) (B.juxt B').base.Λ.L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    (bundleJuxtK M xfer roots conj keep positive d B B')ᴴ * bundleJuxtK M xfer roots conj keep positive d B B' =
      (((placeScale pair B.X.word * placeScale pair B'.X.word : ℝ) : ℂ)) • (U * Uᴴ) := by
  have hbX : IsRealisation B.base (wordLen B.X.word) (realOf (bundleJ M xfer roots conj keep positive d (hpc := hpc))
      B.base) (placeScale pair B.X.word) :=
    (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii).1
  have hbY : IsRealisation B'.base (wordLen B'.X.word) (realOf (bundleJ M xfer roots conj keep positive d (hpc := hpc))
      B'.base) (placeScale pair B'.X.word) :=
    (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B'.X B'.i B'.hi B'.hii).1
  unfold bundleJuxtK
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (strConcatTo _ _ _ _ _ _)ᴴ,
    strConcatTo_adjoint_mul, balance_realisations _ _ (fun η => (hbX.2.2.1 η).2) (fun η => (hbY.2.2.1 η).1),
    ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hbX.2.1, hbY.2.1,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, Matrix.smul_mul,
    Matrix.one_mul, hU.2.1]
  push_cast
  ring_nf

/-- **Lemma 15.58, the coarse numbers pass the bundle of `X ⊗ Y` factor by factor**: the identification `U` carries the
passage `τ_{X⊗Y}` to `τ_X` followed by `τ_Y`, `(τ_X ⊗ 1)(1 ⊗ τ_Y)(1 ⊗ U) = (U ⊗ 1) τ_{X⊗Y}`. -/
theorem bundleTau_juxt {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    CommutesPass (bundleTauPair M xfer roots conj keep positive d (B.juxt B'))
      (successiveCarrierPassage (bundleTauPair M xfer roots conj keep positive d B)
        (bundleTauPair M xfer roots conj keep positive d B')) U := by
  have H : ∀ Bx : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc, CommutesPass (bundleTauPair M xfer roots conj keep positive d Bx)
        (longStrPass (shoreKindCharts M) bundleSort bundleSort (realPow (wordLen Bx.X.word)))
        (realOf (bundleJ M xfer roots conj keep positive d (hpc := hpc)) Bx.base) := fun Bx =>
    (longTau_intertwines M xfer roots conj keep positive d bundleSort bundleSort hpc Bx.X
      (longerHostHyps M xfer roots conj keep positive d bundleSort hpc Bx.X) Bx.base Bx.i Bx.hi Bx.hii rfl).symm
  have hτ := fun (Bx : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) =>
    longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
      ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc Bx.X Bx.hk Bx.i Bx.hi Bx.hii
  have hK : CommutesPass (successiveCarrierPassage (bundleTauPair M xfer roots conj keep positive d B)
        (bundleTauPair M xfer roots conj keep positive d B'))
      (longStrPass (shoreKindCharts M) bundleSort bundleSort (realPow (wordLen (B.juxt B').X.word)))
      (bundleJuxtK M xfer roots conj keep positive d B B') :=
    CommutesPass.passComp (CommutesPass.passKron (H B) (H B'))
      (strConcatTo_longStrPass (shoreKindCharts M) bundleSort bundleSort _ _ _ _)
  have hρ : CommutesPass (bundleTauPair M xfer roots conj keep positive d (B.juxt B'))
      (longStrPass (shoreKindCharts M) bundleSort bundleSort (realPow (wordLen (B.juxt B').X.word)))
      (realOf (bundleJ M xfer roots conj keep positive d (hpc := hpc)) (B.juxt B').base) :=
    H (B.juxt B')
  have hS := successiveCarrierPassage_unitary (bundleTauPair M xfer roots conj keep positive d B)
    (bundleTauPair M xfer roots conj keep positive d B') (hτ B).2 (hτ B).1 (hτ B').2 (hτ B').1
  have hν : (((placeScale pair B.X.word * placeScale pair B'.X.word : ℝ) : ℂ)) ≠ 0 := by
    have h1 := (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii).1.1
    have h2 := (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B'.X B'.i B'.hi B'.hii).1.1
    exact Complex.ofReal_ne_zero.mpr (mul_pos h1 h2).ne'
  exact commutesPass_of_realised _ U _ _ _ _ _ hν hK hρ
    (bundleReal_juxt M xfer roots conj keep positive d B B' hU).symm
    (bundleReal_juxt_gram M xfer roots conj keep positive d B B' hU) hU.1 (hτ (B.juxt B')).2 hS.1

/-- **The reverse passages of the coarse numbers through the bundle of `X ⊗ Y`**, as a successive passage:
`(1 ⊗ U) τ_{X⊗Y}^* = (τ_X^* ⊗ 1)(1 ⊗ τ_Y^*)(U ⊗ 1)`. -/
theorem bundleTau_juxt_adj {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    ((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ U) *
        (bundleTauPair M xfer roots conj keep positive d (B.juxt B'))ᴴ =
      successivePass (bundleTauPair M xfer roots conj keep positive d B)ᴴ
          (bundleTauPair M xfer roots conj keep positive d B')ᴴ *
        (U ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) := by
  have hτ := fun (Bx : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) =>
    longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
      ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc Bx.X Bx.hk Bx.i Bx.hi Bx.hii
  have hS := successiveCarrierPassage_unitary (bundleTauPair M xfer roots conj keep positive d B)
    (bundleTauPair M xfer roots conj keep positive d B') (hτ B).2 (hτ B).1 (hτ B').2 (hτ B').1
  rw [successivePass_eq_cable, ← successiveCarrierPassage_adjoint]
  exact commutesPass_adj_of_unitary _ _ U (bundleTau_juxt M xfer roots conj keep positive d B B' hU)
    (hτ (B.juxt B')).1 hS.1

end Bundles

end SymPlGH.Paper.Section15Steps
