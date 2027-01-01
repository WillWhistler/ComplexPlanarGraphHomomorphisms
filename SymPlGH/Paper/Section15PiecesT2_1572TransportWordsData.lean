module

public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsString
public import SymPlGH.Paper.Section15PiecesLiftCrossWords
public import SymPlGH.Paper.Section15PiecesChartStringNatural

/-!
# Lemma 15.75 (T2): the lift of a word of bundles with its passages

The product over `𝒩` of the lifts of a word of bundles passes the doubled wire and the lifts letter by letter ((L1),
(L2)); its passages satisfy, letter by letter, what those of one bundle do.

* `readerNatural_dwTensorPass`: the action of the lift of `𝖠₀` is natural for the passages of a product when it is for
  the factors; `passed_dwTensorPass`: the passage of a product through the doubled wire is passed by a strand when those
  of the factors are; `yb_iff_passed`: the Yang–Baxter relation of a lift read as a passed map.
* `wordZCross U Z`: the passage of the bundles of a word through the bundle of `Z`; `wordZCross_cons`, `_unitary`,
  `_jointHom`; `wordDWPass_eq_liftWordPassDW`.
* `LiftDatum.ofWord U`: **the lift of a word with its passages, passed by the lifts**.

Paper: Lemma 15.75, the proof (products over `𝒩` of lifts; (L1), (L2)); Lemmas 15.57, 15.67, 15.71.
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

open SymPlGH.Paper.Section15Steps.StrandPass

/-! ### Passages of products -/

section Generic

variable {Zl Y₁ Y₂ Y : Type} [Fintype Zl] [DecidableEq Zl] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
  [Fintype Y] [DecidableEq Y]

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem passageBlock_dwTensorPass (ρ₁ : Matrix (DW × Y₁) (Y₁ × DW) ℂ) (ρ₂ : Matrix (DW × Y₂) (Y₂ × DW) ℂ)
    (a₁ : Y₁) (a₂ : Y₂) (c₁ : Y₁) (c₂ : Y₂) :
    passageBlock (dwTensorPass ρ₁ ρ₂) (a₁, a₂) (c₁, c₂) = passageBlock ρ₁ a₁ c₁ * passageBlock ρ₂ a₂ c₂ := by
  ext s s'
  simp [passageBlock, dwTensorPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem passageBlock_prodPass_apply (l₁ : Matrix (Zl × Y₁) (Y₁ × Zl) ℂ) (l₂ : Matrix (Zl × Y₂) (Y₂ × Zl) ℂ)
    (b₁ : Y₁) (b₂ : Y₂) (c₁ : Y₁) (c₂ : Y₂) (x' x : Zl) :
    passageBlock (prodPass l₁ l₂) (b₁, b₂) (c₁, c₂) x' x =
      ∑ z, passageBlock l₁ b₁ c₁ x' z * passageBlock l₂ b₂ c₂ z x := by
  show prodPass l₁ l₂ (x', b₁, b₂) ((c₁, c₂), x) = _
  rw [prodPass_apply]
  rfl

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- **The action is natural for the passages of a product** when it is natural for those of the factors. -/
theorem readerNatural_dwTensorPass {ρ₁ : Matrix (DW × Y₁) (Y₁ × DW) ℂ} {ρ₂ : Matrix (DW × Y₂) (Y₂ × DW) ℂ}
    {l₁ : Matrix (Zl × Y₁) (Y₁ × Zl) ℂ} {l₂ : Matrix (Zl × Y₂) (Y₂ × Zl) ℂ} {B : Zl → Matrix DW DW ℂ}
    (h₁ : PassReaderNatural ρ₁ l₁ B) (h₂ : PassReaderNatural ρ₂ l₂ B) :
    PassReaderNatural (dwTensorPass ρ₁ ρ₂) (prodPass l₁ l₂) B := by
  rintro ⟨a₁, a₂⟩ ⟨c₁, c₂⟩ x
  rw [passageBlock_dwTensorPass, Matrix.mul_assoc, h₂ a₂ c₂ x]
  simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, h₁ a₁ c₁]
  simp only [Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul, Matrix.mul_assoc]
  rw [Fintype.sum_prod_type]
  simp only [passageBlock_prodPass_apply, passageBlock_dwTensorPass, Finset.sum_smul]
  refine (Finset.sum_congr rfl fun b₂ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₁ _ => ?_
  rw [mul_comm]

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- **The passage of a product through the doubled wire is passed by a strand** when those of the factors are. -/
theorem passed_dwTensorPass {ρ₁ : Matrix (DW × Y₁) (Y₁ × DW) ℂ} {ρ₂ : Matrix (DW × Y₂) (Y₂ × DW) ℂ}
    {c₁ : Matrix (Zl × Y₁) (Y₁ × Zl) ℂ} {c₂ : Matrix (Zl × Y₂) (Y₂ × Zl) ℂ} {D : Matrix (Zl × DW) (DW × Zl) ℂ}
    (h₁ : Passed (prodPass c₁ D) (prodPass D c₁) ρ₁) (h₂ : Passed (prodPass c₂ D) (prodPass D c₂) ρ₂) :
    Passed (prodPass (prodPass c₁ c₂) D) (prodPass D (prodPass c₁ c₂)) (dwTensorPass ρ₁ ρ₂) := by
  have hA := (Passed.one_kron_passed c₁ h₂).reindex (Equiv.prodAssoc Y₁ Y₂ DW) (Equiv.refl _)
  rw [← prodPass_assoc, reindexPass_refl] at hA
  have hB := (Passed.kron_one_passed h₁ c₂).reindex (Equiv.prodAssoc Y₁ DW Y₂).symm (Equiv.prodAssoc DW Y₁ Y₂).symm
  rw [prodPass_assoc_symm, prodPass_assoc_symm] at hB
  exact Passed.mul_passed hA hB

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem successive_eq_prodPass {X : Type} [Fintype X] [DecidableEq X] (l : Matrix (X × Zl) (Zl × X) ℂ)
    (r : Matrix (Y × Zl) (Zl × Y) ℂ) :
    successiveCarrierPassage l r = (prodPass lᴴ rᴴ)ᴴ := by
  unfold successiveCarrierPassage
  congr 1
  ext ⟨u, x, y⟩ ⟨⟨x', y'⟩, u'⟩
  rw [prodPass_apply]
  simp [successiveCablePassage, passageBlock, Matrix.mul_apply]

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem prodPass_unitary {X : Type} [Fintype X] [DecidableEq X] {c : Matrix (Zl × X) (X × Zl) ℂ}
    {c' : Matrix (Zl × Y) (Y × Zl) ℂ} (hc : cᴴ * c = 1 ∧ c * cᴴ = 1) (hc' : c'ᴴ * c' = 1 ∧ c' * c'ᴴ = 1) :
    (prodPass c c')ᴴ * prodPass c c' = 1 ∧ prodPass c c' * (prodPass c c')ᴴ = 1 := by
  have h1 : cᴴᴴ * cᴴ = 1 ∧ cᴴ * cᴴᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact ⟨hc.2, hc.1⟩
  have h2 : c'ᴴᴴ * c'ᴴ = 1 ∧ c'ᴴ * c'ᴴᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact ⟨hc'.2, hc'.1⟩
  have hs := successiveCarrierPassage_unitary cᴴ c'ᴴ h1.1 h1.2 h2.1 h2.2
  have e : successiveCarrierPassage cᴴ c'ᴴ = (prodPass c c')ᴴ := by
    rw [successive_eq_prodPass, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  dsimp only at hs
  rw [e, Matrix.conjTranspose_conjTranspose] at hs
  exact ⟨hs.2, hs.1⟩

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- **The Yang–Baxter relation of a lift, read as a passed map**: for the passages `c` of `X̲` through `Z̲` and `ρ_Z`
of `Z̲` through `Vᵛ V`, both unitary, the relation `(ρ_Z ∘ c^*) (1 ⊗ ρ) = (ρ ⊗ 1) (c^* ∘ ρ_Z)` is the statement that
`ρ` is passed by the strand `Z̲`. -/
theorem yb_iff_passed {c : Matrix (Zl × Y) (Y × Zl) ℂ} {ρZ : Matrix (DW × Zl) (Zl × DW) ℂ}
    (ρ : Matrix (DW × Y) (Y × DW) ℂ) (hc : cᴴ * c = 1 ∧ c * cᴴ = 1) (hZ : ρZᴴ * ρZ = 1 ∧ ρZ * ρZᴴ = 1) :
    successiveCarrierPassage ρZ cᴴ * ((1 : Matrix Zl Zl ℂ) ⊗ₖ ρ) =
        (ρ ⊗ₖ (1 : Matrix Zl Zl ℂ)) * successiveCarrierPassage cᴴ ρZ ↔
      Passed (prodPass c ρZᴴ) (prodPass ρZᴴ c) ρ := by
  have hD : ρZᴴᴴ * ρZᴴ = 1 ∧ ρZᴴ * ρZᴴᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact ⟨hZ.2, hZ.1⟩
  have hp := prodPass_unitary hc hD
  have hp' := prodPass_unitary hD hc
  rw [passed_iff]
  have e1 : successiveCarrierPassage ρZ cᴴ = (prodPass ρZᴴ c)ᴴ := by
    rw [successive_eq_prodPass, Matrix.conjTranspose_conjTranspose]
  have e2 : successiveCarrierPassage cᴴ ρZ = (prodPass c ρZᴴ)ᴴ := by
    rw [successive_eq_prodPass, Matrix.conjTranspose_conjTranspose]
  rw [e1, e2]
  set p := prodPass c ρZᴴ
  set p' := prodPass ρZᴴ c
  constructor
  · intro h
    calc p' * (ρ ⊗ₖ (1 : Matrix Zl Zl ℂ)) = p' * ((ρ ⊗ₖ (1 : Matrix Zl Zl ℂ)) * pᴴ) * p := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hp.1, Matrix.mul_one]
      _ = ((1 : Matrix Zl Zl ℂ) ⊗ₖ ρ) * p := by
          rw [← h, ← Matrix.mul_assoc, hp'.2, Matrix.one_mul]
  · intro h
    calc p'ᴴ * ((1 : Matrix Zl Zl ℂ) ⊗ₖ ρ) = p'ᴴ * (((1 : Matrix Zl Zl ℂ) ⊗ₖ ρ) * p) * pᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hp.2, Matrix.mul_one]
      _ = (ρ ⊗ₖ (1 : Matrix Zl Zl ℂ)) * pᴴ := by
          rw [← h, ← Matrix.mul_assoc, hp'.1, Matrix.one_mul]

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem reindexZ_unitary {A A₁ : Type} [Fintype A] [DecidableEq A] [Fintype A₁] [DecidableEq A₁] (e : A₁ ≃ A)
    {p : Matrix (A × Y) (Y × A) ℂ} (hp : pᴴ * p = 1 ∧ p * pᴴ = 1) :
    (reindexZ e p)ᴴ * reindexZ e p = 1 ∧ reindexZ e p * (reindexZ e p)ᴴ = 1 := by
  unfold reindexZ
  rw [Matrix.conjTranspose_submatrix]
  refine ⟨?_, ?_⟩
  · rw [show (Prod.map e id : A₁ × Y → A × Y) = ⇑(Equiv.prodCongr e (Equiv.refl Y)) from rfl,
      show (Prod.map id e : Y × A₁ → Y × A) = ⇑(Equiv.prodCongr (Equiv.refl Y) e) from rfl,
      Matrix.submatrix_mul_equiv, hp.1, Matrix.submatrix_one_equiv]
  · rw [show (Prod.map e id : A₁ × Y → A × Y) = ⇑(Equiv.prodCongr e (Equiv.refl Y)) from rfl,
      show (Prod.map id e : Y × A₁ → Y × A) = ⇑(Equiv.prodCongr (Equiv.refl Y) e) from rfl,
      Matrix.submatrix_mul_equiv, hp.2, Matrix.submatrix_one_equiv]

end Generic

/-! ### The passages of a word -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρD" Z:max => bundlePassB M xfer roots conj keep positive d Z [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "wc" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

/-- The coordinates of a bundle as those of the one-letter word. -/
def singleWordEquiv (Z : LiftObj M xfer roots conj keep positive d hpc) :
    Z.L ≃ wordL M xfer roots conj keep positive d hpc [Z] :=
  (Equiv.prodPUnit Z.L).symm

/-- **The passage of the bundles of a word through the bundle of `Z`**, letter by letter. -/
def wordZCross (U : List (LiftObj M xfer roots conj keep positive d hpc)) (Z : LiftObj M xfer roots conj keep positive d hpc) :
    Matrix (Z.L × wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U × Z.L) ℂ :=
  reindexZ (singleWordEquiv M xfer roots conj keep positive d hpc Z) (wordCross M xfer roots conj keep positive d hpc U [Z])

theorem wordZCross_cons (B : LiftObj M xfer roots conj keep positive d hpc) (U : List (LiftObj M xfer roots conj keep positive d hpc))
    (Z : LiftObj M xfer roots conj keep positive d hpc) :
    wordZCross M xfer roots conj keep positive d hpc (B :: U) Z =
      prodPass (bundleCross M xfer roots conj keep positive d B Z) (wordZCross M xfer roots conj keep positive d hpc U Z) := by
  unfold wordZCross
  rw [wordCross_cons_prodPass, ← prodPass_reindexZ]
  congr 1
  ext ⟨z, x⟩ ⟨x', z'⟩
  rw [reindexZ_apply]
  change bundleWordCross M xfer roots conj keep positive d hpc B [Z] ((z, ()), x) (x', (z', ())) = _
  simp [bundleWordCross, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

include lxfer in
theorem wordZCross_unitary (U : List (LiftObj M xfer roots conj keep positive d hpc)) (Z : LiftObj M xfer roots conj keep positive d hpc) :
    (wordZCross M xfer roots conj keep positive d hpc U Z)ᴴ * wordZCross M xfer roots conj keep positive d hpc U Z = 1 ∧
      wordZCross M xfer roots conj keep positive d hpc U Z * (wordZCross M xfer roots conj keep positive d hpc U Z)ᴴ = 1 :=
  reindexZ_unitary _ (wordCross_unitary M xfer roots conj keep positive d lxfer hpc U [Z])

/-- **The passage of a word through a bundle is a map of carriers.** -/
theorem wordZCross_jointHom (U : List (LiftObj M xfer roots conj keep positive d hpc)) (Z : LiftObj M xfer roots conj keep positive d hpc) :
    SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom ((wc U).tensor (bc Z)) ((bc Z).tensor (wc U))
      (wordZCross M xfer roots conj keep positive d hpc U Z) := by
  have hnil := liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc
  have hZ : SameBlocks (bc Z) (wc [Z]) (singleWordEquiv M xfer roots conj keep positive d hpc Z) :=
    (sameBlocks_tensor_unit (A := wc []) hnil (bc Z)).symm
  have hV := sameBlocks_tensor_right M xfer roots conj keep positive d lxfer hpc (wc U) hZ
  have hW : SameBlocks ((bc Z).tensor (wc U)) ((wc [Z]).tensor (wc U))
      ((Equiv.prodCongr (Equiv.refl Z.L) (Equiv.punitProd _).symm).trans (Equiv.prodAssoc _ _ _).symm) :=
    (sameBlocks_tensor_right M xfer roots conj keep positive d lxfer hpc (bc Z)
      (sameBlocks_unit_tensor (A := wc []) hnil (wc U)).symm).trans (sameBlocks_assoc (bc Z) (wc []) (wc U)).symm
  have h := frobHom_submatrix hV hW (wordCross_jointHom M xfer roots conj keep positive d lxfer hpc U [Z])
  convert h using 1
  ext ⟨z, u⟩ ⟨u', z'⟩
  rfl

theorem wordDWPass_eq_liftWordPassDW : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
      (hpc := hpc) U = liftWordPassDW M xfer roots conj keep positive d hpc U
  | [] => rfl
  | B :: U => by
    show dwTensorPass (ρD B) (wordDWPass U) = _
    rw [wordDWPass_eq_liftWordPassDW U]
    ext ⟨s, b, u⟩ ⟨⟨b', u'⟩, s'⟩
    simp [dwTensorPass, liftWordPassDW, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

include lxfer in
/-- **The action of the lift of `𝖠₀` is natural for the passages of a word**, letter by letter. -/
theorem word_chartNatural : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    PassReaderNatural (wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) (hpc := hpc) U)
      (wordZCross M xfer roots conj keep positive d hpc U (ZA)) (chartSlices M xfer roots conj keep positive d hpc)
  | [] => by
    have hU : Fintype.card (wordL M xfer roots conj keep positive d hpc []) = 1 := rfl
    intro a c x
    ext s s'
    simp [hU, passageBlock, wordDWPass, wordZCross, reindexZ, wordCross, singleWordEquiv, Matrix.mul_apply,
      Matrix.sum_apply, Matrix.one_apply, Fintype.sum_unique, ite_smul]
  | B :: U => by
    rw [wordZCross_cons]
    exact readerNatural_dwTensorPass (chartAction_natural M xfer roots conj keep positive d hpc lxfer B)
      (word_chartNatural U)

include lxfer in
/-- **The passage of a word through the doubled wire is passed by every bundle** (the Yang–Baxter relation, letter by
letter). -/
theorem word_dwPassed (Z : LiftObj M xfer roots conj keep positive d hpc) :
    ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    Passed (prodPass (wordZCross M xfer roots conj keep positive d hpc U Z) (ρD Z)ᴴ)
      (prodPass (ρD Z)ᴴ (wordZCross M xfer roots conj keep positive d hpc U Z))
      (wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
        (hpc := hpc) U)
  | [] => by
    intro z a' a z'
    obtain ⟨s', ⟨⟩⟩ := a'
    obtain ⟨⟨⟩, s⟩ := a
    simp [prodPass_apply, wordDWPass, wordZCross, reindexZ, wordCross, singleWordEquiv, Fintype.sum_prod_type,
      Fintype.sum_unique, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  | B :: U => by
    rw [wordZCross_cons]
    have hB := (yb_iff_passed (ρD B) (Corner.bundleCross_unitary M xfer roots conj keep positive d B Z lxfer)
      (bundlePassB_unitary M xfer roots conj keep positive d Z [false, true])).mp (by
        rw [← Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d Z B lxfer]
        exact strand_yb M xfer roots conj keep positive d lxfer hpc B Z)
    exact passed_dwTensorPass hB (word_dwPassed Z U)

end SymPlGH.Paper.Section15Steps
