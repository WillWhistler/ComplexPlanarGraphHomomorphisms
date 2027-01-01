module

public import SymPlGH.Paper.Section15Lemma1575ReadingOne
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordCross
public import SymPlGH.Paper.Section15PiecesT2_1572T2cPass
public import SymPlGH.Paper.Section15PiecesLiftGenerators
public import SymPlGH.Paper.Section15PiecesChartRegularLetterUnitCol

/-!
# Lemma 15.75 (T2c): the lifted maps are passed by the pieces

A map `1_𝒩 ⊗ T` between the lifts of two words of bundles, with `T` a map of the carriers of the joint family that is
passed by the passages of the words through the doubled wire, `ρ_{U′}(T ⊗ 1) = (1 ⊗ T) ρ_U`, is passed by every piece,
`R_{U′,Y}((1 ⊗ T) ⊗ 1) = (1_Y ⊗_𝒩 (1 ⊗ T)) R_{U,Y}` (Lemma 15.73 (T0a), (L2)). This holds for the lifts of the maps of
`𝔉₀`:

* `passesPieces_one_kron`: **a map of the carriers passed by the doubled wire passes the pieces**;
* `PassesPieces.mul`, `PassesPieces.add`, `PassesPieces.smul`, `passesPieces_one`: the maps passed by the pieces are
  closed under composition and linear combinations;
* `singleCol_dwPassed`, `passesPieces_unitCol`: **the unit of a bundle, as a map from the empty word**, the lift of a
  map of `𝔉₀` from the unit object;
* `passesPieces_zeroUnitCol`, `passesPieces_chartUnitCol`: the unit of the lift of `𝔄₀`, `[] → [𝔄]`, and its column
  `[] → [Z₀]` at the numbering unit;
* `bundleLift_dwPassed`, `passesPieces_bundleLift`: **the lift of a map of `𝔉₀` between two bundles**.

Paper: Lemma 15.75 (T2c); Lemma 15.73 (T0a); Lemmas 15.57, 15.58 (L2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Paper.Section15Steps.StrandPass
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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "U0" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρD" Z:max => bundlePassB M xfer roots conj keep positive d Z [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρW" U:max => wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) (hpc := hpc) U

local notation "DW" => strType q [false, true]

/-! ### Maps passed by the doubled wire -/

section DWPassedMaps

include lxfer in
/-- **The unit of a bundle is passed by the doubled wire** as a map from the empty word (Lemma 15.58): for the lift
`f̲` of a map of `𝔉₀` from the unit object, `ρ_{[X]}(u̲ ⊗ 1) = (1 ⊗ u̲) ρ_∅`, `u̲ = f̲ u_∅(𝟙)`. -/
theorem singleCol_dwPassed (B : LO) {u : Matrix B.X.Xo (U0).X.Xo ℂ} (hu : F0Map (U0).X B.X u)
    (fl : Matrix B.L (U0).L ℂ) (hfl : IsLiftOf (U0).base B.base u fl) :
    Passed (ρW []) (ρW [B])
      (singleCol M xfer roots conj keep positive d hpc B (bundleUnitVecL M xfer roots conj keep positive d hpc B fl)) := by
  have hv := (bundleUnit_passes M xfer roots conj keep positive d hpc lxfer B B hu fl hfl).2.1 [false, true]
  obtain ⟨v, hvv⟩ : ∃ v, v = bundleUnitVecL M xfer roots conj keep positive d hpc B fl := ⟨_, rfl⟩
  have hv' : ∀ t : DW → ℂ, bundlePassB M xfer roots conj keep positive d B [false, true] *ᵥ
      (fun p => v p.1 * t p.2) = fun p => t p.1 * v p.2 := by
    subst hvv; exact hv
  rw [← hvv, wordDWPass_cons]
  rintro z ⟨b', ⟨⟩⟩ ⟨⟩ z'
  have hp : ∀ x : B.L, prodPass (bundlePassB M xfer roots conj keep positive d B [false, true]) (ρW [])
      (z, b', ()) ((x, ()), z') = bundlePassB M xfer roots conj keep positive d B [false, true] (z, b') (x, z') := by
    intro x
    rw [prodPass_apply]
    simp [wordDWPass, Matrix.of_apply]
  have e := congrFun (hv' (Pi.single z' 1)) (z, b')
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
  rw [sum_wordL_cons]
  simp only [sum_wordL_nil, singleCol, Matrix.of_apply]
  simp only [hp]
  simp only [wordDWPass, Matrix.of_apply]
  refine e.trans ?_
  by_cases hz : z' = z
  · subst hz; simp
  · simp [hz, Ne.symm hz]

include lxfer in
/-- **The lift of a map of `𝔉₀` between two bundles is passed by the doubled wire** (Lemma 15.57, by (L2)), as a map
of the one-letter words. -/
theorem bundleLift_dwPassed {B B' : LO} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f)
    (fl : Matrix B'.L B.L ℂ) (hfl : IsLiftOf B.base B'.base f fl) :
    Passed (ρW [B]) (ρW [B']) (fl ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) := by
  rw [wordDWPass_cons, wordDWPass_cons]
  exact Passed.kron_one_passed ((passed_iff _ _ _).2
    (bundlePassB_natural_F0 M xfer roots conj keep positive d lxfer hpc B B' hf fl hfl [false, true])) _

end DWPassedMaps

/-! ### Maps passed by the pieces -/

section Pieces

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **A map of the carriers passed by the doubled wire passes every piece** (Lemma 15.73 (T0a)): for `T` from the
word `U` to the word `U′`, a map of the carriers with `ρ_{U′}(T ⊗ 1) = (1 ⊗ T) ρ_U`, the map `1_𝒩 ⊗ T` of the lifts
satisfies `R_{U′,Y}((1 ⊗ T) ⊗ 1) = (1_Y ⊗_𝒩 (1 ⊗ T)) R_{U,Y}` for the piece `Y` of every label. -/
theorem passesPieces_one_kron {U U' : List LO} {T : Matrix (WL U') (WL U) ℂ} (hρ : Passed (ρW U) (ρW U') T)
    (hV : FrobCodeFamily.Carrier.Hom (WC U) (WC U') T) :
    PassesPieces M xfer roots conj keep positive d lxfer hpc R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T) := by
  intro x
  rw [carriedPast_one_kron M xfer roots conj keep positive d lxfer hpc R]
  exact datumPiecePass_physical (X := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U)
    (X' := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U') T ((passed_iff _ _ _).1 hρ) (carrierPass_mul_of_hom R hV) x

variable {M xfer roots conj keep positive d lxfer hpc R}

/-- **The maps passed by the pieces are closed under composition.** -/
theorem PassesPieces.mul {U U' U'' : List LO} {g : Matrix (Fin k × WL U') (Fin k × WL U) ℂ}
    {g' : Matrix (Fin k × WL U'') (Fin k × WL U') ℂ}
    (hg : PassesPieces M xfer roots conj keep positive d lxfer hpc R g)
    (hg' : PassesPieces M xfer roots conj keep positive d lxfer hpc R g') :
    PassesPieces M xfer roots conj keep positive d lxfer hpc R (g' * g) := by
  intro x
  rw [← kronOne_mul_kronOne, ← Matrix.mul_assoc, hg' x, Matrix.mul_assoc, hg x, ← Matrix.mul_assoc,
    carriedPast_mul]

/-- **The maps passed by the pieces are closed under sums.** -/
theorem PassesPieces.add {U U' : List LO} {g g' : Matrix (Fin k × WL U') (Fin k × WL U) ℂ}
    (hg : PassesPieces M xfer roots conj keep positive d lxfer hpc R g)
    (hg' : PassesPieces M xfer roots conj keep positive d lxfer hpc R g') :
    PassesPieces M xfer roots conj keep positive d lxfer hpc R (g + g') := by
  intro x
  rw [Matrix.add_kronecker, Matrix.mul_add, hg x, hg' x, carriedPast_add, Matrix.add_mul]

/-- **The maps passed by the pieces are closed under scalars.** -/
theorem PassesPieces.smul {U U' : List LO} {g : Matrix (Fin k × WL U') (Fin k × WL U) ℂ} (c : ℂ)
    (hg : PassesPieces M xfer roots conj keep positive d lxfer hpc R g) :
    PassesPieces M xfer roots conj keep positive d lxfer hpc R (c • g) := by
  intro x
  rw [Matrix.smul_kronecker, Matrix.mul_smul, hg x, carriedPast_smul, Matrix.smul_mul]

variable (M xfer roots conj keep positive d lxfer hpc R)

/-- The identity of the lift of a word is passed by the pieces. -/
theorem passesPieces_one (U : List LO) :
    PassesPieces M xfer roots conj keep positive d lxfer hpc R
      (1 : Matrix (Fin k × WL U) (Fin k × WL U) ℂ) := by
  have h := passesPieces_one_kron M xfer roots conj keep positive d lxfer hpc R (Passed.passed_one (ρW U))
    (frobHom_one (WC U))
  rwa [Matrix.one_kronecker_one] at h

/-- **The unit of a bundle, as a map of the lifts from the empty word, is passed by the pieces** (Lemma 15.75 (T2c),
Lemma 15.73 (T0a), Lemma 15.58): `1_𝒩 ⊗ u̲` with `u̲ = f̲ u_∅(𝟙)` for the lift `f̲` of a map of `𝔉₀` from the unit
object. -/
theorem passesPieces_unitCol (B : LO) {u : Matrix B.X.Xo (U0).X.Xo ℂ} (hu : F0Map (U0).X B.X u)
    (fl : Matrix B.L (U0).L ℂ) (hfl : IsLiftOf (U0).base B.base u fl) :
    PassesPieces M xfer roots conj keep positive d lxfer hpc R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
      singleCol M xfer roots conj keep positive d hpc B (bundleUnitVecL M xfer roots conj keep positive d hpc B fl)) :=
  passesPieces_one_kron M xfer roots conj keep positive d lxfer hpc R
    (singleCol_dwPassed M xfer roots conj keep positive d lxfer hpc B hu fl hfl)
    (carrierHom_nil_bundleUnitVecL M xfer roots conj keep positive d lxfer hpc B hu fl hfl)

/-- **The unit of the lift of `𝔄₀` is passed by the pieces**: `1_𝒩 ⊗ u̲ : [] → [𝔄]` (Lemma 15.75 (T2c)). -/
theorem passesPieces_zeroUnitCol :
    PassesPieces M xfer roots conj keep positive d lxfer hpc R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
      zeroUnitCol M xfer roots conj keep positive d hpc) := by
  obtain ⟨c, hc0, hc⟩ := zeroAlgBundle_unit_F0 M xfer roots conj keep positive d hpc
  have h := passesPieces_unitCol M xfer roots conj keep positive d lxfer hpc R
    (gradeZeroAlgBundle M xfer roots conj keep positive d hpc) hc
    (c • zeroAlgFl M xfer roots conj keep positive d hpc) ((zeroAlgFl_spec M xfer roots conj keep positive d hpc).smul' M c)
  have e : singleCol M xfer roots conj keep positive d hpc (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)
      (bundleUnitVecL M xfer roots conj keep positive d hpc (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)
        (c • zeroAlgFl M xfer roots conj keep positive d hpc)) = c • zeroUnitCol M xfer roots conj keep positive d hpc := by
    ext p r
    simp only [singleCol, bundleUnitVecL, Matrix.smul_apply, Matrix.of_apply, Matrix.smul_mul, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul]
  rw [e, Matrix.kronecker_smul] at h
  have h' := PassesPieces.smul c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h'

/-- **The column of the unit of `Z₀` at the numbering unit is passed by the pieces**: the map
`[] → [Z₀]` of the lifts given by the string unit of one letter (Lemma 15.75 (T2c)). -/
theorem passesPieces_chartUnitCol {fl : Matrix (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L
      (unitBundle M xfer roots conj keep positive d hpc).L ℂ}
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base
      (zeroAlgPairBundle M xfer roots conj keep positive d hpc).base
      (pairsUnit₀ d true (zeroAlgPairBundle M xfer roots conj keep positive d hpc).X.incl) fl) :
    PassesPieces M xfer roots conj keep positive d lxfer hpc R
      (vecCol M xfer roots conj keep positive d lxfer hpc R [zeroAlgPairBundle M xfer roots conj keep positive d hpc]
        (chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc
          (fun y => bundleUnitVec M xfer roots conj keep positive d hpc
            (zeroAlgPairBundle M xfer roots conj keep positive d hpc) fl y ()) 1))) := by
  rw [chart_regular_unit_col_eq]
  exact passesPieces_unitCol M xfer roots conj keep positive d lxfer hpc R
    (zeroAlgPairBundle M xfer roots conj keep positive d hpc) (chartUnit_F0 M xfer roots conj keep positive d hpc) fl hfl

/-- **The lift of a map of `𝔉₀` between two bundles is passed by the pieces** (Lemma 15.75 (T2c), Lemma 15.73 (T0a),
by (L2)), as a map of the lifts of the one-letter words. -/
theorem passesPieces_bundleLift {B B' : LO} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f)
    (fl : Matrix B'.L B.L ℂ) (hfl : IsLiftOf B.base B'.base f fl) :
    PassesPieces M xfer roots conj keep positive d lxfer hpc R (B := [B]) (B' := [B'])
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (fl ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ))) :=
  passesPieces_one_kron M xfer roots conj keep positive d lxfer hpc R
    (bundleLift_dwPassed M xfer roots conj keep positive d lxfer hpc hf fl hfl)
    (frobHom_tensor (bundleJointCarrier_hom lxfer (partCFamily M xfer roots conj keep positive d hpc) hf fl hfl)
      (frobHom_one _))

end Pieces

/-! ### The lifted maps between words -/

section Lifted

/-- **The lifted maps between words of bundles** (Lemma 15.75 (T2c); (L2)): generated by the lifts `f̲` of the maps
of `𝔉₀` between two bundles, the units `u̲ = f̲ u_∅(𝟙)` of the bundles (the lifts of the maps of `𝔉₀` from the unit
object), the identifications `U : [X ⊗ Y] → [X, Y]` of rule (L2), products over `𝒩`, composites, adjoints and linear
combinations. -/
inductive IsLiftedWordMap : {U U' : List LO} → Matrix (WL U') (WL U) ℂ → Prop
  | bundle {B B' : LO} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f) (fl : Matrix B'.L B.L ℂ)
      (hfl : IsLiftOf B.base B'.base f fl) :
      IsLiftedWordMap (U := [B]) (U' := [B']) (fl ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ))
  | unit (B : LO) {u : Matrix B.X.Xo (U0).X.Xo ℂ} (hu : F0Map (U0).X B.X u) (fl : Matrix B.L (U0).L ℂ)
      (hfl : IsLiftOf (U0).base B.base u fl) :
      IsLiftedWordMap (singleCol M xfer roots conj keep positive d hpc B (bundleUnitVecL M xfer roots conj keep positive d hpc B fl))
  | juxt (B B' : LO) {Uj : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
      (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) Uj) :
      IsLiftedWordMap (juxtWordMap M xfer roots conj keep positive d hpc B B' Uj)
  | tensor {U₁ U₁' U₂ U₂' : List LO} {T₁ : Matrix (WL U₁') (WL U₁) ℂ} {T₂ : Matrix (WL U₂') (WL U₂) ℂ} :
      IsLiftedWordMap T₁ → IsLiftedWordMap T₂ → IsLiftedWordMap (wordTensor M xfer roots conj keep positive d hpc T₁ T₂)
  | comp {U U' U'' : List LO} {T : Matrix (WL U') (WL U) ℂ} {T' : Matrix (WL U'') (WL U') ℂ} :
      IsLiftedWordMap T → IsLiftedWordMap T' → IsLiftedWordMap (T' * T)
  | adj {U U' : List LO} {T : Matrix (WL U') (WL U) ℂ} : IsLiftedWordMap T → IsLiftedWordMap Tᴴ
  | add {U U' : List LO} {T T' : Matrix (WL U') (WL U) ℂ} :
      IsLiftedWordMap T → IsLiftedWordMap T' → IsLiftedWordMap (T + T')
  | smul {U U' : List LO} {T : Matrix (WL U') (WL U) ℂ} (c : ℂ) : IsLiftedWordMap T → IsLiftedWordMap (c • T)

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- Sums of passed maps are passed. -/
theorem passed_add {Zt A A' : Type} [Fintype Zt] [DecidableEq Zt] [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] {p : Matrix (Zt × A) (A × Zt) ℂ} {p' : Matrix (Zt × A') (A' × Zt) ℂ} {f g : Matrix A' A ℂ}
    (hf : Passed p p' f) (hg : Passed p p' g) : Passed p p' (f + g) := by
  rw [passed_iff] at hf hg ⊢
  rw [Matrix.add_kronecker, Matrix.mul_add, hf, hg, Matrix.kronecker_add, Matrix.add_mul]

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- Multiples of passed maps are passed. -/
theorem passed_smul {Zt A A' : Type} [Fintype Zt] [DecidableEq Zt] [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] {p : Matrix (Zt × A) (A × Zt) ℂ} {p' : Matrix (Zt × A') (A' × Zt) ℂ} {f : Matrix A' A ℂ}
    (c : ℂ) (hf : Passed p p' f) : Passed p p' (c • f) := by
  rw [passed_iff] at hf ⊢
  rw [Matrix.smul_kronecker, Matrix.mul_smul, hf, Matrix.kronecker_smul, Matrix.smul_mul]

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- **The adjoint of a map passed by two unitary passages is passed by them, the other way.** -/
theorem passed_conjTranspose {Zt A A' : Type} [Fintype Zt] [DecidableEq Zt] [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] {p : Matrix (Zt × A) (A × Zt) ℂ} {p' : Matrix (Zt × A') (A' × Zt) ℂ} {f : Matrix A' A ℂ}
    (hp : p * pᴴ = 1) (hp' : p'ᴴ * p' = 1) (hf : Passed p p' f) : Passed p' p fᴴ := by
  rw [passed_iff] at hf ⊢
  have e := congrArg Matrix.conjTranspose hf
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at e
  calc p * (fᴴ ⊗ₖ (1 : Matrix Zt Zt ℂ)) = p * ((fᴴ ⊗ₖ (1 : Matrix Zt Zt ℂ)) * p'ᴴ) * p' := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hp', Matrix.mul_one]
    _ = (1 : Matrix Zt Zt ℂ) ⊗ₖ fᴴ * p' := by
        rw [e, ← Matrix.mul_assoc, hp, Matrix.one_mul]

/-- Sums of maps of the carriers are maps of the carriers. -/
theorem carrierHom_add {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {V : (Fp).Carrier X} {V' : (Fp).Carrier Y} {T T' : Matrix Y X ℂ} (h : FrobCodeFamily.Carrier.Hom V V' T)
    (h' : FrobCodeFamily.Carrier.Hom V V' T') : FrobCodeFamily.Carrier.Hom V V' (T + T') := by
  intro s a b
  rw [Matrix.mul_add, Matrix.add_mul, h s a b, h' s a b]

/-- **The identification of rule (L2) is passed by the doubled wire** (Lemma 15.58): the bundle of `X ⊗ Y` passes the
doubled wire letter by letter. -/
theorem juxtWordMap_dwPassed (B B' : LO) {Uj : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) Uj) :
    Passed (ρW [B.juxt B']) (ρW [B, B']) (juxtWordMap M xfer roots conj keep positive d hpc B B' Uj) := by
  have h := bundlePassB_juxt M xfer roots conj keep positive d B B' hU [false, true]
  have h0 : Passed (ρD (B.juxt B')) (prodPass (ρD B) (ρD B')) Uj := by
    rw [passed_iff, ← dwTensorPass_eq_prodPass]
    exact h.symm
  have h1 := (h0.kron_one_passed (ρW [])).reindex (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm
  rw [reindexPass_refl, prodPass_assoc_symm] at h1
  rw [wordDWPass_cons, wordDWPass_cons, wordDWPass_cons]
  exact h1

/-- **Products of maps passed by the doubled wire are passed by it**, read on the concatenations. -/
theorem wordTensor_dwPassed {U₁ U₁' U₂ U₂' : List LO} {T₁ : Matrix (WL U₁') (WL U₁) ℂ}
    {T₂ : Matrix (WL U₂') (WL U₂) ℂ} (h₁ : Passed (ρW U₁) (ρW U₁') T₁) (h₂ : Passed (ρW U₂) (ρW U₂') T₂) :
    Passed (ρW (U₁ ++ U₂)) (ρW (U₁' ++ U₂')) (wordTensor M xfer roots conj keep positive d hpc T₁ T₂) := by
  have h := (Passed.mul_passed (Passed.one_kron_passed (ρW U₁) h₂) (h₁.kron_one_passed (ρW U₂'))).reindex
    (wordAppend M xfer roots conj keep positive d hpc U₁ U₂) (wordAppend M xfer roots conj keep positive d hpc U₁' U₂')
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] at h
  rw [wordDWPass_append, wordDWPass_append]
  exact h

/-- Products of maps of the carriers are maps of the carriers, read on the concatenations. -/
theorem wordTensor_carrierHom {U₁ U₁' U₂ U₂' : List LO} {T₁ : Matrix (WL U₁') (WL U₁) ℂ}
    {T₂ : Matrix (WL U₂') (WL U₂) ℂ} (h₁ : FrobCodeFamily.Carrier.Hom (WC U₁) (WC U₁') T₁)
    (h₂ : FrobCodeFamily.Carrier.Hom (WC U₂) (WC U₂') T₂) :
    FrobCodeFamily.Carrier.Hom (WC (U₁ ++ U₂)) (WC (U₁' ++ U₂')) (wordTensor M xfer roots conj keep positive d hpc T₁ T₂) :=
  frobHom_submatrix (sameBlocks_wordAppend M xfer roots conj keep positive d lxfer hpc U₁ U₂)
    (sameBlocks_wordAppend M xfer roots conj keep positive d lxfer hpc U₁' U₂') (frobHom_tensor h₁ h₂)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

include R in
/-- **A lifted map between words is a map of the carriers passed by the doubled wire.** -/
theorem IsLiftedWordMap.dwPassed_carrierHom {U U' : List LO} {T : Matrix (WL U') (WL U) ℂ}
    (hT : IsLiftedWordMap M xfer roots conj keep positive d hpc T) :
    Passed (ρW U) (ρW U') T ∧ FrobCodeFamily.Carrier.Hom (WC U) (WC U') T := by
  induction hT with
  | bundle hf fl hfl =>
    exact ⟨bundleLift_dwPassed M xfer roots conj keep positive d lxfer hpc hf fl hfl,
      frobHom_tensor (bundleJointCarrier_hom lxfer (partCFamily M xfer roots conj keep positive d hpc) hf fl hfl)
        (frobHom_one _)⟩
  | unit B hu fl hfl =>
    exact ⟨singleCol_dwPassed M xfer roots conj keep positive d lxfer hpc B hu fl hfl,
      carrierHom_nil_bundleUnitVecL M xfer roots conj keep positive d lxfer hpc B hu fl hfl⟩
  | juxt B B' hU =>
    exact ⟨juxtWordMap_dwPassed M xfer roots conj keep positive d hpc B B' hU,
      juxtWordMap_carrierHom M xfer roots conj keep positive d lxfer hpc B B' hU⟩
  | tensor _ _ ih₁ ih₂ =>
    exact ⟨wordTensor_dwPassed M xfer roots conj keep positive d hpc ih₁.1 ih₂.1,
      wordTensor_carrierHom M xfer roots conj keep positive d lxfer hpc ih₁.2 ih₂.2⟩
  | comp _ _ ih ih' => exact ⟨Passed.mul_passed ih.1 ih'.1, frobHom_comp ih.2 ih'.2⟩
  | @adj U U' T _ ih =>
    exact ⟨passed_conjTranspose (wordDWPass_laws (R := R) U).2.1 (wordDWPass_laws (R := R) U').1 ih.1,
      frobCarrierHom_adjoint ih.2⟩
  | add _ _ ih ih' => exact ⟨passed_add ih.1 ih'.1, carrierHom_add M xfer roots conj keep positive d lxfer hpc ih.2 ih'.2⟩
  | smul c _ ih => exact ⟨passed_smul c ih.1, carrierHom_smul M xfer roots conj keep positive d lxfer hpc ih.2 c⟩

/-- **Every lifted map between words is passed by the pieces** (Lemma 15.75 (T2c), Lemma 15.73 (T0a), by (L2)):
for a lifted map `T` from the word `U` to the word `U′`, of any lengths, the map `1_𝒩 ⊗ T` of the lifts satisfies
`R_{U′,Y}((1 ⊗ T) ⊗ 1) = (1_Y ⊗_𝒩 (1 ⊗ T)) R_{U,Y}` for the piece `Y` of every label. -/
theorem passesPieces_of_lifted {U U' : List LO} {T : Matrix (WL U') (WL U) ℂ}
    (hT : IsLiftedWordMap M xfer roots conj keep positive d hpc T) :
    PassesPieces M xfer roots conj keep positive d lxfer hpc R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T) :=
  passesPieces_one_kron M xfer roots conj keep positive d lxfer hpc R
    (hT.dwPassed_carrierHom M xfer roots conj keep positive d lxfer hpc R).1
    (hT.dwPassed_carrierHom M xfer roots conj keep positive d lxfer hpc R).2

end Lifted

end SymPlGH.Paper.Section15Steps
