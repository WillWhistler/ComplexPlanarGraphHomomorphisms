module

public import SymPlGH.Paper.Section15BundlesJuxtWordMap
public import SymPlGH.Paper.Section15ZeroAlgSummandLift
public import SymPlGH.Paper.Section15CentreZeroAlgNatural
public import SymPlGH.Paper.Section15PiecesT2_1572Calc

/-!
# The product of the grade-zero algebra as a map of the lifts

At the family of Lemma 15.67(a), the product `m̲ = m^♮ U^*` of the bundle `𝔄̲` of the grade-zero algebra, read from
the two-letter word `[𝔄, 𝔄]` to the one-letter word `[𝔄]`, is a map of the bundles of words: realisable at the words
as wires up to a nonzero factor (Lemma 15.58), a map of the carriers of the joint family, and passed by the bundle of
every object of grade zero (Lemmas 15.57, 15.58). Beside the identity of `𝒩` it is a map of the lifts.

* `pass_adjoint_of_pass`, `passedBy_conjTranspose`, `passedBy_mul`, `passedBy_smul`, `passedBy_single`: the passage
  of a bundle through adjoints, composites, multiples and lifts of maps of words;
* `prodWord`, `prodWord_eq`: **the bundled product of a bundle on the words**, `[B, B] → [B]`, `m^♮ U^*`;
* `prodWord_passedBy`, `prodWord_carrierHom`, `prodWord_realisable`, `prodWord_isWordLiftMap`: it is passed by every
  bundle, a map of the carriers, realisable up to a factor, and beside `1_𝒩` a map of the lifts;
* `zeroMulWord`, `zeroMulWord_isWordLiftMap`, `zeroMulWord_mem_cutLiftCalc`: **the product of `𝔄̲`**, and cut by `e`
  a map of the calculus of the lifts at `e`.

Paper: Lemmas 15.57, 15.58, 15.67, 15.71 (the lift of `𝖠₀` with its product); rule (L2).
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

/-! ### The passage through the adjoint of an isometry -/

section Adjoint

variable {a a' b b' : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a'] [Fintype b] [DecidableEq b]
  [Fintype b'] [DecidableEq b']

/-- **The passage through the adjoint**: if `X′ A = B X` with `X′^* X′ = 1` and `X X^* = 1`, then
`X A^* = B^* X′`. -/
theorem pass_adjoint_of_pass {X : Matrix b a ℂ} {X' : Matrix b' a' ℂ} {A : Matrix a' a ℂ} {B : Matrix b' b ℂ}
    (h : X' * A = B * X) (hX' : X'ᴴ * X' = 1) (hX : X * Xᴴ = 1) : X * Aᴴ = Bᴴ * X' := by
  have h' := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h'
  calc X * Aᴴ = X * Aᴴ * (X'ᴴ * X') := by rw [hX', Matrix.mul_one]
    _ = X * (Aᴴ * X'ᴴ) * X' := by simp only [Matrix.mul_assoc]
    _ = X * (Xᴴ * Bᴴ) * X' := by rw [h']
    _ = Bᴴ * X' := by rw [← Matrix.mul_assoc X Xᴴ, hX, Matrix.one_mul]

/-- A matrix read through bijections of its two index sets keeps `X^* X = 1`. -/
theorem submatrix_iso_of_iso {X : Matrix b a ℂ} (hX : Xᴴ * X = 1) (eb : b' ≃ b) (ea : a' ≃ a) :
    (X.submatrix eb ea)ᴴ * X.submatrix eb ea = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hX, Matrix.submatrix_one_equiv]

/-- A matrix read through bijections of its two index sets keeps `X X^* = 1`. -/
theorem submatrix_coiso_of_coiso {X : Matrix b a ℂ} (hX : X * Xᴴ = 1) (eb : b' ≃ b) (ea : a' ≃ a) :
    X.submatrix eb ea * (X.submatrix eb ea)ᴴ = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hX, Matrix.submatrix_one_equiv]

end Adjoint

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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WW" => wordWC M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WX" => wordCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WA" => wordAppend M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UA" => zeroAlgU M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "MlA" => zeroAlgMl M xfer roots conj keep positive d hpc

/-! ### Passages through products and adjoints of maps of words -/

/-- **The passage of a bundle through a composite of maps of words.** -/
theorem passedBy_mul {U U' U'' : List LO} {f : Matrix (WL U') (WL U) ℂ} {g : Matrix (WL U'') (WL U') ℂ} (Z : LO)
    (hf : PassedBy M xfer roots conj keep positive d hpc f Z) (hg : PassedBy M xfer roots conj keep positive d hpc g Z) :
    PassedBy M xfer roots conj keep positive d hpc (g * f) Z := by
  unfold PassedBy at hf hg ⊢
  have e1 : ((g * f) ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix (WA U'' [Z]) (WA U [Z]) =
      (g ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix (WA U'' [Z]) (WA U' [Z]) *
        (f ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix (WA U' [Z]) (WA U [Z]) := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e2 : ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ (g * f)) = ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ g) * ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ f) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e1, e2, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hf, Matrix.mul_assoc]

/-- **The passage of a bundle through a multiple of a map of words.** -/
theorem passedBy_smul {U U' : List LO} {f : Matrix (WL U') (WL U) ℂ} (c : ℂ) (Z : LO)
    (hf : PassedBy M xfer roots conj keep positive d hpc f Z) :
    PassedBy M xfer roots conj keep positive d hpc (c • f) Z := by
  unfold PassedBy at hf ⊢
  have hs : ∀ {m n m' n' : Type} (A : Matrix m n ℂ) (e₁ : m' → m) (e₂ : n' → n),
      (c • A).submatrix e₁ e₂ = c • A.submatrix e₁ e₂ := fun _ _ _ => rfl
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, hs, Matrix.mul_smul, Matrix.smul_mul, hf]

include lxfer in
/-- **The passage of a bundle through the adjoint of a map of words**, the passages being unitary. -/
theorem passedBy_conjTranspose {U U' : List LO} {f : Matrix (WL U') (WL U) ℂ} (Z : LO)
    (hf : PassedBy M xfer roots conj keep positive d hpc f Z) :
    PassedBy M xfer roots conj keep positive d hpc fᴴ Z := by
  unfold PassedBy at hf ⊢
  have hX' := submatrix_iso_of_iso (wordCross_unitary M xfer roots conj keep positive d lxfer hpc U' [Z]).1
    (WA [Z] U') (WA U' [Z])
  have hX := submatrix_coiso_of_coiso (wordCross_unitary M xfer roots conj keep positive d lxfer hpc U [Z]).2
    (WA [Z] U) (WA U [Z])
  have h := pass_adjoint_of_pass hf hX' hX
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at h
  exact h

/-! ### The passage of a bundle through a map of one-letter words -/

/-- **A map of bundles natural for the passage of `Z̲` is passed by `Z̲` as a map of one-letter words.** -/
theorem passedBy_single {B B' : LO} (fl : Matrix B'.L B.L ℂ) (Z : LO)
    (hn : bundleCross M xfer roots conj keep positive d B' Z * (fl ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
      ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ fl) * bundleCross M xfer roots conj keep positive d B Z) :
    PassedBy M xfer roots conj keep positive d hpc (U := [B]) (U' := [B'])
      (fl ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) Z := by
  unfold PassedBy
  rw [wordCross_single_eq, wordCross_single_eq]
  ext ⟨z, b', ⟨⟩⟩ ⟨b, z', ⟨⟩⟩
  have e := congrFun (congrFun hn (z, b')) (b, z')
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, Fintype.sum_unique]
  have hA1 : ∀ p : WL ([B'] ++ [Z]), WA [B'] [Z] p = ((p.1, ()), p.2) := fun _ => rfl
  have hA2 : ∀ p : WL ([B] ++ [Z]), WA [B] [Z] p = ((p.1, ()), p.2) := fun _ => rfl
  have hu : ∀ u v : WL [], (u = v) = True := fun _ _ => eq_true rfl
  simp only [hA1, hA2, hu, ite_true, mul_one, one_mul, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Fintype.sum_prod_type,
    Fintype.sum_unique]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e
  refine Eq.trans ?_ (Eq.trans e ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single z']
    · exact if_pos rfl
    · intro y _ hne
      exact if_neg fun h => hne (congrArg Prod.fst h : y = z')
    · simp
  · refine Finset.sum_congr rfl fun x _ => ?_
    exact (Fintype.sum_equiv (Equiv.prodPUnit _) _ _ (fun _ => rfl)).symm

/-! ### The product of a bundle on the words -/

section Product

variable (B : LO) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ) (ml : Matrix B.L (B.juxt B).L ℂ)

/-- **The bundled product of `B̲` on the words**: `m̲ = m^♮ U^*` from `[B, B]` to `[B]`. -/
def prodWord : Matrix (WL [B]) (WL [B, B]) ℂ :=
  ((bundleProductMap M xfer roots conj keep positive d hpc B U ml) ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)).submatrix id
    (Equiv.prodAssoc B.L B.L (WL [])).symm

/-- The lift of the product on the one-letter words. -/
def mlWord : Matrix (WL [B]) (WL [B.juxt B]) ℂ := ml ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)

/-- **The product on the words is the lift after the adjoint of the identification of rule (L2).** -/
theorem prodWord_eq :
    prodWord M xfer roots conj keep positive d hpc B U ml =
      (mlWord M xfer roots conj keep positive d hpc B ml *
        (juxtWordMap M xfer roots conj keep positive d hpc B B U)ᴴ : Matrix (WL [B]) (WL [B, B]) ℂ) := by
  have e0 : ((juxtWordMap M xfer roots conj keep positive d hpc B B U)ᴴ : Matrix (WL [B.juxt B]) (WL [B, B]) ℂ) =
      (Uᴴ ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)).submatrix (Equiv.refl (WL [B.juxt B]))
        (Equiv.prodAssoc B.L B.L (WL [])).symm := by
    unfold juxtWordMap
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have e1 : mlWord M xfer roots conj keep positive d hpc B ml =
      (mlWord M xfer roots conj keep positive d hpc B ml).submatrix (Equiv.refl (WL [B]))
        (Equiv.refl (WL [B.juxt B])) := rfl
  rw [e0, e1, Matrix.submatrix_mul_equiv]
  unfold prodWord mlWord
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rfl

variable {B U ml} {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} {cm : ℂ}
  (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
  (hcm0 : cm ≠ 0) (hcm : F0Map (B.juxt B).X B.X (cm • m)) (hml : IsLiftOf (B.juxt B).base B.base m ml)

include lxfer hU hcm0 hcm hml in
/-- **The bundled product on the words is passed by every bundle** (Lemmas 15.57, 15.58). -/
theorem prodWord_passedBy (Z : LO) :
    PassedBy M xfer roots conj keep positive d hpc (prodWord M xfer roots conj keep positive d hpc B U ml) Z := by
  have hn0 := bundleCross_natural M xfer roots conj keep positive d (B.juxt B) Z B lxfer hcm (cm • ml)
    (hml.smul' M cm)
  have hn : bundleCross M xfer roots conj keep positive d B Z * (ml ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
      ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ ml) * bundleCross M xfer roots conj keep positive d (B.juxt B) Z := by
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul] at hn0
    exact smul_right_injective _ hcm0 hn0
  have h1 := passedBy_single M xfer roots conj keep positive d hpc ml Z hn
  have h2 := passedBy_conjTranspose M xfer roots conj keep positive d lxfer hpc Z
    (juxtWordMap_pass M xfer roots conj keep positive d lxfer hpc B B hU Z)
  rw [prodWord_eq]
  exact passedBy_mul M xfer roots conj keep positive d hpc Z h2 h1

include lxfer hU hcm0 hcm hml in
/-- **The bundled product on the words is a map of the carriers of the joint family.** -/
theorem prodWord_carrierHom :
    SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom (WC [B, B]) (WC [B]) (prodWord M xfer roots conj keep positive d hpc B U ml) := by
  have h := bundleJointCarrier_productMap_hom M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) B hU ⟨cm, hcm0, hcm⟩ hml
  exact frobHom_submatrix (sameBlocks_assoc _ _ _).symm (SameBlocks.refl _) (frobHom_tensor h (frobHom_one _))

include hU hcm0 hcm hml in
/-- **The bundled product on the words is realisable at the words as wires**, up to a nonzero factor (Lemmas 15.58,
15.67). -/
theorem prodWord_realisable : ∃ b : ℂ, b ≠ 0 ∧
    (WW [B, B]).Realisable (WW [B]) (b • prodWord M xfer roots conj keep positive d hpc B U ml) := by
  obtain ⟨b, hb0, hm⟩ := bundleProductMap_mem M xfer roots conj keep positive d hpc B hU hcm0 hcm hml
  have hm' : ((bundleWC M B).tensor (bundleWC M B)).Realisable (bundleWC M B)
      (b • bundleProductMap M xfer roots conj keep positive d hpc B U ml) := by kernel_exact hm
  have w0 := wordWC_wire M xfer roots conj keep positive d hpc []
  have h1 := WordChart.Realisable.assoc_symm (bundleWC_wire M B) (bundleWC_wire M B) w0
  have h2 := hm'.tensor w0
  refine ⟨b, hb0, ?_⟩
  have h := h1.comp h2
  rw [Matrix.mul_submatrix_one] at h
  have e : b • prodWord M xfer roots conj keep positive d hpc B U ml =
      (((b • bundleProductMap M xfer roots conj keep positive d hpc B U ml) ⊗ₖ
        (1 : Matrix (WL []) (WL []) ℂ)).submatrix id (⇑(Equiv.prodAssoc B.L B.L (WL [])).symm ∘ id) :
          Matrix (WL [B]) (WL [B, B]) ℂ) := by
    unfold prodWord
    rw [Matrix.smul_kronecker]
    rfl
  rw [e]
  exact h

include lxfer hU hcm0 hcm hml in
/-- **The bundled product beside the identity of `𝒩` is a map of the lifts** (the lift of `𝖠₀` with its product,
Lemma 15.71), up to a nonzero factor. -/
theorem prodWord_isWordLiftMap {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
    {k : ℕ} (R : Cs.FrameResolution k) : ∃ b : ℂ, b ≠ 0 ∧
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (b • prodWord M xfer roots conj keep positive d hpc B U ml)) := by
  obtain ⟨b, hb0, hW⟩ := prodWord_realisable M xfer roots conj keep positive d hpc hU hcm0 hcm hml
  refine ⟨b, hb0, isWordLiftMap_one_kron M xfer roots conj keep positive d lxfer hpc hper R _ hW ?_ fun Z => ?_⟩
  · intro s a a'
    rw [Matrix.mul_smul, Matrix.smul_mul,
      prodWord_carrierHom M xfer roots conj keep positive d lxfer hpc hU hcm0 hcm hml s a a']
  · exact passedBy_smul M xfer roots conj keep positive d hpc b Z
      (prodWord_passedBy M xfer roots conj keep positive d lxfer hpc hU hcm0 hcm hml Z)

end Product

/-! ### The product of the grade-zero algebra -/

/-- **The product of the grade-zero algebra `𝔄` on the words** `[𝔄, 𝔄] → [𝔄]`. -/
abbrev zeroMulWord : Matrix (WL [BA]) (WL [BA, BA]) ℂ :=
  prodWord M xfer roots conj keep positive d hpc _ (zeroAlgU M xfer roots conj keep positive d hpc)
    (zeroAlgMl M xfer roots conj keep positive d hpc)

/-- **The product of `𝔄̲` beside the identity of `𝒩` is a map of the lifts**, up to a nonzero factor. -/
theorem zeroMulWord_isWordLiftMap {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
    {k : ℕ} (R : Cs.FrameResolution k) : ∃ b : ℂ, b ≠ 0 ∧
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (b • zeroMulWord M xfer roots conj keep positive d hpc)) := by
  obtain ⟨cm, hcm0, hcm⟩ := zeroAlgBundle_mul_F0 M xfer roots conj keep positive d hpc
  exact prodWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper
    (zeroAlgU_spec M xfer roots conj keep positive d hpc) hcm0 hcm
    (zeroAlgMl_spec M xfer roots conj keep positive d hpc) R

/-- **The product of `𝔄̲`, cut by `e`, is a map of the calculus of the lifts at `e`**:
`(L_e ⊗ 1)(1_𝒩 ⊗ m̲) : [𝔄, 𝔄] → [𝔄]`. -/
theorem zeroMulWord_mem_cutLiftCalc {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
    {k : ℕ} (R : Cs.FrameResolution k) (e : Fin k → ℂ) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R [BA] e *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroMulWord M xfer roots conj keep positive d hpc) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [BA, BA] [BA] := by
  obtain ⟨b, hb0, hb⟩ := zeroMulWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
  have hmem : wordLeft M xfer roots conj keep positive d lxfer hpc R [BA] e *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (b • zeroMulWord M xfer roots conj keep positive d hpc)) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [BA, BA] [BA] :=
    Submodule.subset_span ⟨_, hb, rfl⟩
  have h := Submodule.smul_mem _ b⁻¹ hmem
  rwa [Matrix.kronecker_smul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb0, one_smul] at h

end SymPlGH.Paper.Section15Steps
