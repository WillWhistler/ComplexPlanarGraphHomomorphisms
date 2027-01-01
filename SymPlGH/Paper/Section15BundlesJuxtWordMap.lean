module

public import SymPlGH.Paper.Section15PiecesLiftDuals
public import SymPlGH.Paper.Section15PiecesLiftCross
public import SymPlGH.Paper.Section15Lemma1572WholeListCarriers
public import SymPlGH.Paper.Section15CentreZeroAlgNatural
public import SymPlGH.Paper.Section15BundlesProductsRealisable
public import SymPlGH.Paper.Section15BundlesPaidCharts
public import SymPlGH.Paper.Section15PiecesT2_1572Calc

/-!
# The identification of rule (L2) as a map of the bundles of words

For two bundles `X̲`, `Y̲` the identification `U` of rule (L2) of the bundle of `X ⊗ Y` with `X̲ ⊗_𝒪 Y̲` is a map from
the one-letter word `[X ⊗ Y]` to the two-letter word `[X, Y]` (`juxtWordMap`). It is a map of the carriers of the joint
family (Lemma 15.58) and the passage of every bundle `Z̲` through it is natural (Lemma 15.58, the passage of the bundle
of `X ⊗ Y` made factor by factor); its adjoint `U^*` has the same two properties, the passage of `Z̲` commuting with
the balance `U U^*`.

* `juxtWordMap`, `juxtWordMap_carrierHom`, `juxtWordMap_adj_carrierHom`;
* `juxtWordMap_pass`, `juxtWordMap_adj_pass`: the clause of the passage of the bundles of a map of words.

Paper: Lemmas 15.57, 15.58, 15.67; rule (L2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- The algebra of the realised identification: from `ρ₂ = K U`, `K^* K = μ U U^*`, `U^* U = 1` and `K = ε (ρ ⊗ ρ')`,
`ρ₂ U^* (ρ ⊗ ρ')^* = μ⁻¹ ρ₂ ρ₂^* ε (ρ ρ^* ⊗ ρ' ρ'^*)`. -/
theorem realised_juxtU_eq {A A' A₂ L L' L₂ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype A₂] [DecidableEq A₂] [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L'] [Fintype L₂]
    [DecidableEq L₂]
    {ρ : Matrix A L ℂ} {ρ' : Matrix A' L' ℂ} {ρ₂ : Matrix A₂ L₂ ℂ} {K : Matrix A₂ (L × L') ℂ}
    {U : Matrix (L × L') L₂ ℂ} {ε : Matrix A₂ (A × A') ℂ} {μ : ℂ}
    (hjux : ρ₂ = K * U) (hgram : Kᴴ * K = μ • (U * Uᴴ)) (hU : Uᴴ * U = 1) (hK : K = ε * (ρ ⊗ₖ ρ')) (hμ : μ ≠ 0) :
    ρ₂ * Uᴴ * (ρ ⊗ₖ ρ')ᴴ = μ⁻¹ • (ρ₂ * ρ₂ᴴ * ε * ((ρ * ρᴴ) ⊗ₖ (ρ' * ρ'ᴴ))) := by
  have e : ρ₂ᴴ * K = μ • Uᴴ := by
    rw [hjux, Matrix.conjTranspose_mul, Matrix.mul_assoc, hgram, Matrix.mul_smul, ← Matrix.mul_assoc, hU,
      Matrix.one_mul]
  have hUa : Uᴴ = μ⁻¹ • (ρ₂ᴴ * K) := by rw [e, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  rw [hUa, hK, Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WX" => wordCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WW" => wordWC M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WA" => wordAppend M xfer roots conj keep positive d hpc

/-- A map of words beside a bundle `Z` on the left: `1_Z ⊗ T`, from `Z U` to `Z U′`. -/
def juxtBeside (Z : LiftObj M xfer roots conj keep positive d hpc) {U U' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (T : Matrix (WL U') (WL U) ℂ) : Matrix (WL ([Z] ++ U')) (WL ([Z] ++ U)) ℂ :=
  (1 : Matrix Z.L Z.L ℂ) ⊗ₖ T

/-- The entries of the passage of a two-letter word through a bundle: the successive passage of its two bundles. -/
theorem wordCross_pair_entry (a b Z : LiftObj M xfer roots conj keep positive d hpc) (z : Z.L) (x : a.L) (y : b.L)
    (x' : a.L) (y' : b.L) (z' : Z.L) :
    wordCross M xfer roots conj keep positive d hpc [a, b] [Z] ((z, ()), (x, y, ())) ((x', y', ()), (z', ())) =
      successivePass (bundleCross M xfer roots conj keep positive d a Z)
        (bundleCross M xfer roots conj keep positive d b Z) (z, (x, y)) ((x', y'), z') := by
  simp only [wordCross, bundleWordCross, successivePass, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.submatrix_apply, Matrix.of_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    id, Fintype.sum_unique, Prod.mk.injEq, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Fintype.sum_equiv (Equiv.prodPUnit _) _ _ (fun _ => rfl)

theorem sum_wordL_append_cons {β : Type} [AddCommMonoid β] (a : LiftObj M xfer roots conj keep positive d hpc)
    (U V : List (LiftObj M xfer roots conj keep positive d hpc)) (f : WL ((a :: U) ++ V) → β) :
    ∑ x, f x = ∑ z : a.L, ∑ u : WL (U ++ V), f (z, u) :=
  Fintype.sum_prod_type f

theorem sum_wordL_append_nil {β : Type} [AddCommMonoid β] (V : List (LiftObj M xfer roots conj keep positive d hpc))
    (f : WL ([] ++ V) → β) : ∑ x, f x = ∑ x : WL V, f x :=
  rfl

variable (B B' : LiftObj M xfer roots conj keep positive d hpc) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}

/-- **The identification `U` of rule (L2) as a map of words**, from `[X ⊗ Y]` to `[X, Y]`. -/
def juxtWordMap (U : Matrix (B.L × B'.L) (B.juxt B').L ℂ) : Matrix (WL [B, B']) (WL [B.juxt B']) ℂ :=
  (U ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.refl _)

theorem juxtWordMap_apply (U : Matrix (B.L × B'.L) (B.juxt B').L ℂ) (x : B.L) (y : B'.L) (j : (B.juxt B').L) :
    juxtWordMap M xfer roots conj keep positive d hpc B B' U (x, y, ()) (j, ()) = U (x, y) j := by
  simp [juxtWordMap, Matrix.kroneckerMap_apply]

include lxfer in
/-- **The identification is a map of the carriers of the joint family** (Lemma 15.58). -/
theorem juxtWordMap_carrierHom
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    FrobCodeFamily.Carrier.Hom (WC [B.juxt B']) (WC [B, B']) (juxtWordMap M xfer roots conj keep positive d hpc B B' U) :=
  frobHom_submatrix (SameBlocks.refl _) (sameBlocks_assoc _ _ _).symm
    (frobHom_tensor (bundleJuxt_carrierHom M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) B B' hU) (frobHom_one _))

/-- The coordinates of `Z (X Y)` as `Z × (X × Y)`. -/
def eZXY (Z : LO) : WL ([Z] ++ [B, B']) ≃ Z.L × (B.L × B'.L) where
  toFun p := (p.1, (p.2.1, p.2.2.1))
  invFun p := (p.1, (p.2.1, (p.2.2, ())))
  left_inv := fun ⟨_, _, _, ⟨⟩⟩ => rfl
  right_inv := fun _ => rfl

/-- The coordinates of `(X Y) Z` as `(X × Y) × Z`. -/
def eXYZ (Z : LO) : WL ([B, B'] ++ [Z]) ≃ (B.L × B'.L) × Z.L where
  toFun r := ((r.1, r.2.1), r.2.2.1)
  invFun p := (p.1.1, (p.1.2, (p.2, ())))
  left_inv := fun ⟨_, _, _, ⟨⟩⟩ => rfl
  right_inv := fun _ => rfl

/-- The coordinates of `(X ⊗ Y) Z` as `(X ⊗ Y) × Z`. -/
def eJZ (Z : LO) : WL ([B.juxt B'] ++ [Z]) ≃ (B.juxt B').L × Z.L where
  toFun q := (q.1, q.2.1)
  invFun p := (p.1, (p.2, ()))
  left_inv := fun ⟨_, _, ⟨⟩⟩ => rfl
  right_inv := fun _ => rfl

/-- The coordinates of `Z (X ⊗ Y)` as `Z × (X ⊗ Y)`. -/
def eZJ (Z : LO) : WL ([Z] ++ [B.juxt B']) ≃ Z.L × (B.juxt B').L where
  toFun q := (q.1, q.2.1)
  invFun p := (p.1, (p.2, ()))
  left_inv := fun ⟨_, _, ⟨⟩⟩ => rfl
  right_inv := fun _ => rfl

theorem wordCross_pair_reindex (Z : LO) :
    (WX [B, B'] [Z]).submatrix (WA [Z] [B, B']) (WA [B, B'] [Z]) =
      (successivePass (bundleCross M xfer roots conj keep positive d B Z)
        (bundleCross M xfer roots conj keep positive d B' Z)).submatrix
        (eZXY M xfer roots conj keep positive d hpc B B' Z) (eXYZ M xfer roots conj keep positive d hpc B B' Z) := by
  ext ⟨z, x, y, ⟨⟩⟩ ⟨x', y', z', ⟨⟩⟩
  exact wordCross_pair_entry M xfer roots conj keep positive d hpc B B' Z z x y x' y' z'

theorem wordCross_juxt_reindex (Z : LO) :
    (WX [B.juxt B'] [Z]).submatrix (WA [Z] [B.juxt B']) (WA [B.juxt B'] [Z]) =
      (bundleCross M xfer roots conj keep positive d (B.juxt B') Z).submatrix
        (eZJ M xfer roots conj keep positive d hpc B B' Z) (eJZ M xfer roots conj keep positive d hpc B B' Z) := by
  ext ⟨z, j, ⟨⟩⟩ ⟨j', z', ⟨⟩⟩
  exact wordCross_single_apply M xfer roots conj keep positive d hpc (B.juxt B') Z z j j' z'

theorem juxtWordMap_kron_reindex (Z : LO) :
    (juxtWordMap M xfer roots conj keep positive d hpc B B' U ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix
        (WA [B, B'] [Z]) (WA [B.juxt B'] [Z]) =
      (U ⊗ₖ (1 : Matrix Z.L Z.L ℂ)).submatrix (eXYZ M xfer roots conj keep positive d hpc B B' Z)
        (eJZ M xfer roots conj keep positive d hpc B B' Z) := by
  ext ⟨x, y, z, ⟨⟩⟩ ⟨j, z', ⟨⟩⟩
  change (juxtWordMap M xfer roots conj keep positive d hpc B B' U ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ))
      ((x, (y, ())), (z, ())) ((j, ()), (z', ())) = (U ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) ((x, y), z) (j, z')
  rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, juxtWordMap_apply]
  by_cases h : z = z'
  · subst h; simp [Matrix.one_apply]
  · have h' : ((z, ()) : WL [Z]) ≠ (z', ()) := fun e => h (congrArg Prod.fst e)
    simp [Matrix.one_apply, h, h']

theorem juxtBeside_reindex (Z : LO) :
    juxtBeside M xfer roots conj keep positive d hpc Z (juxtWordMap M xfer roots conj keep positive d hpc B B' U) =
      ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ U).submatrix (eZXY M xfer roots conj keep positive d hpc B B' Z)
        (eZJ M xfer roots conj keep positive d hpc B B' Z) := by
  ext ⟨z, x, y, ⟨⟩⟩ ⟨z', j, ⟨⟩⟩
  simp [juxtBeside, juxtWordMap, Matrix.kroneckerMap_apply, Matrix.one_apply, eZXY, eZJ]

include lxfer in
/-- **The passage of a bundle through the identification is natural** (Lemma 15.58): the passage of `Z̲` through the
word `[X, Y]` after `U ⊗ 1` is `1 ⊗ U` after the passage of `Z̲` through `[X ⊗ Y]`. -/
theorem juxtWordMap_pass
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U)
    (Z : LO) :
    (WX [B, B'] [Z]).submatrix (WA [Z] [B, B']) (WA [B, B'] [Z]) *
        (juxtWordMap M xfer roots conj keep positive d hpc B B' U ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix
          (WA [B, B'] [Z]) (WA [B.juxt B'] [Z]) =
      juxtBeside M xfer roots conj keep positive d hpc Z (juxtWordMap M xfer roots conj keep positive d hpc B B' U) *
        (WX [B.juxt B'] [Z]).submatrix (WA [Z] [B.juxt B']) (WA [B.juxt B'] [Z]) := by
  rw [wordCross_pair_reindex, juxtWordMap_kron_reindex, juxtBeside_reindex, wordCross_juxt_reindex,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    bundleCross_juxt M xfer roots conj keep positive d B B' Z lxfer hU]

/-- **The adjoint of the identification as a map of words**, from `[X, Y]` to `[X ⊗ Y]`. -/
def juxtWordMapAdj (U : Matrix (B.L × B'.L) (B.juxt B').L ℂ) : Matrix (WL [B.juxt B']) (WL [B, B']) ℂ :=
  (Uᴴ ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)).submatrix (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm

theorem juxtWordMap_conjTranspose (U : Matrix (B.L × B'.L) (B.juxt B').L ℂ) :
    (juxtWordMap M xfer roots conj keep positive d hpc B B' U)ᴴ = juxtWordMapAdj M xfer roots conj keep positive d hpc B B' U := by
  unfold juxtWordMap juxtWordMapAdj
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

include lxfer in
/-- **The adjoint of the identification is a map of the carriers of the joint family.** -/
theorem juxtWordMapAdj_carrierHom
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    FrobCodeFamily.Carrier.Hom (WC [B, B']) (WC [B.juxt B']) (juxtWordMapAdj M xfer roots conj keep positive d hpc B B' U) := by
  rw [← juxtWordMap_conjTranspose]
  exact frobCarrierHom_adjoint (juxtWordMap_carrierHom M xfer roots conj keep positive d lxfer hpc B B' hU)

theorem juxtWordMapAdj_kron_reindex (Z : LO) :
    (juxtWordMapAdj M xfer roots conj keep positive d hpc B B' U ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix
        (WA [B.juxt B'] [Z]) (WA [B, B'] [Z]) =
      (Uᴴ ⊗ₖ (1 : Matrix Z.L Z.L ℂ)).submatrix (eJZ M xfer roots conj keep positive d hpc B B' Z)
        (eXYZ M xfer roots conj keep positive d hpc B B' Z) := by
  ext ⟨j, z', ⟨⟩⟩ ⟨x, y, z, ⟨⟩⟩
  change (juxtWordMapAdj M xfer roots conj keep positive d hpc B B' U ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ))
      ((j, ()), (z', ())) ((x, (y, ())), (z, ())) = (Uᴴ ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) (j, z') ((x, y), z)
  rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply]
  have e : juxtWordMapAdj M xfer roots conj keep positive d hpc B B' U (j, ()) (x, (y, ())) = Uᴴ j (x, y) := by
    simp [juxtWordMapAdj, Matrix.kroneckerMap_apply]
  rw [e]
  by_cases h : z' = z
  · subst h; simp [Matrix.one_apply]
  · have h' : ((z', ()) : WL [Z]) ≠ (z, ()) := fun e => h (congrArg Prod.fst e)
    simp [Matrix.one_apply, h, h']

theorem juxtBesideAdj_reindex (Z : LO) :
    juxtBeside M xfer roots conj keep positive d hpc Z (juxtWordMapAdj M xfer roots conj keep positive d hpc B B' U) =
      ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ Uᴴ).submatrix (eZJ M xfer roots conj keep positive d hpc B B' Z)
        (eZXY M xfer roots conj keep positive d hpc B B' Z) := by
  ext ⟨z, j, ⟨⟩⟩ ⟨z', x, y, ⟨⟩⟩
  simp [juxtBeside, juxtWordMapAdj, Matrix.kroneckerMap_apply, Matrix.one_apply, eZXY, eZJ]

include lxfer in
/-- **The passage of a bundle through the adjoint of the identification is natural** (Lemma 15.58): the passage of
`Z̲` commutes with the balance `U U^*`, and `U^* U = 1`. -/
theorem juxtWordMapAdj_pass
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U)
    (Z : LO) :
    (WX [B.juxt B'] [Z]).submatrix (WA [Z] [B.juxt B']) (WA [B.juxt B'] [Z]) *
        (juxtWordMapAdj M xfer roots conj keep positive d hpc B B' U ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix
          (WA [B.juxt B'] [Z]) (WA [B, B'] [Z]) =
      juxtBeside M xfer roots conj keep positive d hpc Z (juxtWordMapAdj M xfer roots conj keep positive d hpc B B' U) *
        (WX [B, B'] [Z]).submatrix (WA [Z] [B, B']) (WA [B, B'] [Z]) := by
  rw [wordCross_pair_reindex, juxtWordMapAdj_kron_reindex, juxtBesideAdj_reindex, wordCross_juxt_reindex,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  have hn := bundleCross_juxt M xfer roots conj keep positive d B B' Z lxfer hU
  have hb := bundleCross_juxt_balance M xfer roots conj keep positive d B B' Z lxfer hU
  have hUU : Uᴴ * U = 1 := hU.1
  set R := bundleCross M xfer roots conj keep positive d (B.juxt B') Z
  set S := successivePass (bundleCross M xfer roots conj keep positive d B Z)
    (bundleCross M xfer roots conj keep positive d B' Z)
  calc R * (Uᴴ ⊗ₖ (1 : Matrix Z.L Z.L ℂ))
      = ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ Uᴴ) * (((1 : Matrix Z.L Z.L ℂ) ⊗ₖ U) * R) * (Uᴴ ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUU, Matrix.one_kronecker_one,
          Matrix.one_mul]
    _ = ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ Uᴴ) * (S * ((U * Uᴴ) ⊗ₖ (1 : Matrix Z.L Z.L ℂ))) := by
        rw [hn, Matrix.mul_assoc, Matrix.mul_assoc S, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ (Uᴴ * (U * Uᴴ))) * S := by
        rw [hb, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ Uᴴ) * S := by
        rw [← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul]

include lxfer in
/-- **The adjoint of the identification, read through the realisations, is realisable** (rule (L2), Lemma 15.58):
`ν_{X⊗Y}^{-1} ρ_{X⊗Y} U^* (ρ_X ⊗ ρ_Y)^*` is the range projection of `X ⊗ Y` after the concatenation of the strings after
the range projections of `X` and `Y`. -/
theorem juxtU_adj_realised_realisable
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    ((((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow (wordLen B.X.word)))).tensor
      (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow (wordLen B'.X.word))))).Realisable
      (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow (wordLen (B.juxt B').X.word))))
      ((((placeScale pair (B.juxt B').X.word : ℝ) : ℂ)⁻¹) •
        (bundleRho M (B.juxt B') * Uᴴ * (bundleRho M B ⊗ₖ bundleRho M B')ᴴ)) := by
  have hjux := bundleReal_juxt M xfer roots conj keep positive d B B' hU
  have hgram := bundleReal_juxt_gram M xfer roots conj keep positive d B B' hU
  have hEB := rangeProj_place_realisable M xfer roots conj keep d positive bundleSort hpc B.X B.base
  have hEB' := rangeProj_place_realisable M xfer roots conj keep d positive bundleSort hpc B'.X B'.base
  have hEJ := rangeProj_place_realisable M xfer roots conj keep d positive bundleSort hpc (B.juxt B').X (B.juxt B').base
  have hε := strConcatTo_realisable M conj keep bundleSort
    (concatsRealisable_kinds M xfer roots conj keep bundleSort positive) _ _ _
    (realPow_juxt_word M xfer roots conj keep positive d B B')
  have tot := ((hEB.tensor hEB').comp hε).comp hEJ
  refine tot.of_eq ?_
  have hνB : ((placeScale pair B.X.word : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii).1.1.ne'
  have hνB' : ((placeScale pair B'.X.word : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B'.X B'.i B'.hi B'.hii).1.1.ne'
  have hμ : (((placeScale pair B.X.word * placeScale pair B'.X.word : ℝ)) : ℂ) ≠ 0 := by
    push_cast; exact mul_ne_zero hνB hνB'
  have key := realised_juxtU_eq hjux hgram hU.1 rfl hμ
  rw [key]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]
  congr 1
  push_cast
  field_simp

include lxfer in
/-- **The adjoint of the identification is a member at the normalized charts** up to the factor
`√ν_X √ν_Y / √ν_{X⊗Y}`. -/
theorem juxtU_adj_mem
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    ((((Real.sqrt (bundleNu M B) : ℝ) : ℂ)) * (((Real.sqrt (bundleNu M B') : ℝ) : ℂ)) *
        (((Real.sqrt (bundleNu M (B.juxt B')) : ℝ) : ℂ))⁻¹) • Uᴴ ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (bundleAmb M (wordLen B.X.word))) (shores (bundleAmb M (wordLen B'.X.word))))
      (shores (bundleAmb M (wordLen (B.juxt B').X.word)))
      (Fin.append (currents (bundleAmb M (wordLen B.X.word))) (currents (bundleAmb M (wordLen B'.X.word))))
      (currents (bundleAmb M (wordLen (B.juxt B').X.word)))
      (orderedProductChart (bundleChartA M B) (bundleChartA M B')) (bundleChartA M (B.juxt B')) := by
  have hs := sqrtNu_ne M B
  have hs' := sqrtNu_ne M B'
  have hsJ := sqrtNu_ne M (B.juxt B')
  have h := juxtU_adj_realised_realisable M xfer roots conj keep positive d lxfer hpc B B' hU
  have hb := h.bank ((bundleAmb_fits M (wordLen B.X.word)).tensor (bundleAmb_fits M (wordLen B'.X.word)))
    (bundleAmb_fits M (wordLen (B.juxt B').X.word))
  rw [WordChart.chartOn_tensor (bundleAmb_fits M (wordLen B.X.word)) (bundleAmb_fits M (wordLen B'.X.word)),
    shores_tensor, currents_tensor] at hb
  rw [← orderedProductChart_mul_kronecker]
  apply bank_of_sandwich
  convert hb using 1
  unfold bundleNormReal
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_sqrtNu_inv,
    star_sqrtNu_inv, Matrix.smul_kronecker, Matrix.kronecker_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, Matrix.conjTranspose_kronecker]
  congr 1
  rw [← sqrtNu_sq M (B.juxt B')]
  field_simp

include lxfer in
/-- **The adjoint of the identification is realisable at the words** `[X, Y]` and `[X ⊗ Y]`, up to a nonzero factor. -/
theorem juxtWordMapAdj_realisable
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    ∃ c : ℂ, c ≠ 0 ∧ (WW [B, B']).Realisable (WW [B.juxt B'])
      (c • juxtWordMapAdj M xfer roots conj keep positive d hpc B B' U) := by
  set s : ℂ := (((Real.sqrt (bundleNu M B) : ℝ) : ℂ)) * (((Real.sqrt (bundleNu M B') : ℝ) : ℂ)) *
    (((Real.sqrt (bundleNu M (B.juxt B')) : ℝ) : ℂ))⁻¹ with hs
  have hs0 : s ≠ 0 := mul_ne_zero (mul_ne_zero (sqrtNu_ne M B) (sqrtNu_ne M B')) (inv_ne_zero (sqrtNu_ne M _))
  have hm : ((bundleWC M B).tensor (bundleWC M B')).Realisable (bundleWC M (B.juxt B')) (s • Uᴴ) := by
    kernel_exact juxtU_adj_mem M xfer roots conj keep positive d lxfer hpc B B' hU
  have hA := WordChart.Realisable.assoc_symm (bundleWC_wire M B) (bundleWC_wire M B')
    (wordWC_wire M xfer roots conj keep positive d hpc [])
  have t := hA.comp (hm.tensor (wordWC_wire M xfer roots conj keep positive d hpc []))
  refine ⟨s, hs0, t.of_eq ?_⟩
  ext ⟨j, ⟨⟩⟩ ⟨x, y, ⟨⟩⟩
  simp [juxtWordMapAdj, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [hb]) (by simp),
    Finset.sum_eq_single y (fun c _ hc => by simp [hc]) (by simp)]
  have hd : (default : WL []) = PUnit.unit := Subsingleton.elim _ _
  simp only [hd, and_self, ite_true]

include lxfer in
/-- **The identification is realisable at the words** `[X ⊗ Y]` and `[X, Y]`, up to a nonzero factor. -/
theorem juxtWordMap_realisable
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    ∃ c : ℂ, c ≠ 0 ∧ (WW [B.juxt B']).Realisable (WW [B, B'])
      (c • juxtWordMap M xfer roots conj keep positive d hpc B B' U) := by
  obtain ⟨c, hc, h⟩ := juxtWordMapAdj_realisable M xfer roots conj keep positive d lxfer hpc B B' hU
  refine ⟨star c, star_ne_zero.mpr hc, (h.adjoint C conj keep).of_eq ?_⟩
  rw [Matrix.conjTranspose_smul, ← juxtWordMap_conjTranspose, Matrix.conjTranspose_conjTranspose]

end SymPlGH.Paper.Section15Steps
