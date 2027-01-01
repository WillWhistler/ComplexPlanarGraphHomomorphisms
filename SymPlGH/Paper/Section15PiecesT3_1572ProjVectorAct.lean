module

public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsData
public import SymPlGH.Paper.Section15PiecesChartBlockAction
public import SymPlGH.Paper.Section15PiecesT3_1572ProjVector
public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsExists
public import SymPlGH.Paper.Section15PiecesChartActReal

/-!
# Lemma 15.76 (T3): the action of the word on the string of doubled wires is passed by the lifts

For the action `B : 𝖠₀^n ⊗ (Vᵛ V)^n → (Vᵛ V)^n` of the word of `n` bundles of `𝖠₀ = 𝔄 ⊗ 𝔄` on the string of `n`
doubled wires (`stringActArray`):

* `passed_conjTranspose_of_commutesPass`: a map natural for two unitary passages of a strand is passed by their
  adjoints;
* `chartAction_passed`: the action of `𝖠₀` on one doubled wire is passed by every bundle (Lemma 15.71);
* `stringActArray_passed`: **the action of the word on the string is passed by every bundle**, the passage through
  `𝖠₀^n ⊗ (Vᵛ V)^n` being that through the word followed by that through the string (Lemma 15.75, *the algebra of a
  string*; Lemmas 15.57, 15.71).

Paper: Lemma 15.76 (T3); Lemma 15.75 (T2e), the proof, *the algebra of a string*; Lemmas 15.57, 15.71.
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

open SymPlGH.Paper.Section15Steps.StrandPass
open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily)
open SymPlGH.Even.Record (PassReaderNatural)

section Generic

variable {Zt X X' : Type} [Fintype Zt] [DecidableEq Zt] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-- **A map natural for two unitary passages is passed by their adjoints**: `ρ′ (1 ⊗ f) = (f ⊗ 1) ρ` gives
`ρ′^* (f ⊗ 1) = (1 ⊗ f) ρ^*`. -/
theorem passed_conjTranspose_of_commutesPass {ρ : Matrix (X × Zt) (Zt × X) ℂ} {ρ' : Matrix (X' × Zt) (Zt × X') ℂ}
    {f : Matrix X' X ℂ} (hρ : ρᴴ * ρ = 1 ∧ ρ * ρᴴ = 1) (hρ' : ρ'ᴴ * ρ' = 1 ∧ ρ' * ρ'ᴴ = 1)
    (h : ρ' * ((1 : Matrix Zt Zt ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Zt Zt ℂ)) * ρ) : Passed ρᴴ ρ'ᴴ f := by
  rw [passed_iff]
  calc ρ'ᴴ * (f ⊗ₖ (1 : Matrix Zt Zt ℂ)) = ρ'ᴴ * ((f ⊗ₖ (1 : Matrix Zt Zt ℂ)) * ρ) * ρᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hρ.2, Matrix.mul_one]
    _ = ((1 : Matrix Zt Zt ℂ) ⊗ₖ f) * ρᴴ := by
        rw [← h, ← Matrix.mul_assoc, hρ'.1, Matrix.one_mul]

end Generic

set_option quotPrecheck false in
set_option hygiene false in
local notation "σD" Z:max => (bundlePassB M xfer roots conj keep positive d Z [false, true])ᴴ

include lxfer in
/-- **The action of `𝖠₀` on one doubled wire is passed by every bundle** (Lemma 15.71): `𝖠₀ ⊗ Vᵛ V` passes the bundle
`Z̲` through `𝖠₀`, then through `Vᵛ V`. -/
theorem chartAction_passed (Z : LiftObj M xfer roots conj keep positive d hpc) :
    Passed (prodPass (bundleCross M xfer roots conj keep positive d (ZA) Z) (σD Z)) (σD Z)
      (chartAction M xfer roots conj keep positive d hpc) := by
  let K := bundleCross M xfer roots conj keep positive d Z (ZA)
  let V := bundlePassB M xfer roots conj keep positive d Z [false, true]
  have hn := chartAction_natural M xfer roots conj keep positive d hpc lxfer Z
  have hb := chart_block_action_raw K V (chartAction M xfer roots conj keep positive d hpc) hn
  have hc := (commutesPass_iff_block _ _ _).mpr hb
  have hK := Corner.bundleCross_unitary M xfer roots conj keep positive d Z (ZA) lxfer
  have hV := bundlePassB_unitary M xfer roots conj keep positive d Z [false, true]
  have hKs : Kᴴᴴ * Kᴴ = 1 ∧ Kᴴ * Kᴴᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact ⟨hK.2, hK.1⟩
  have hVs : Vᴴᴴ * Vᴴ = 1 ∧ Vᴴ * Vᴴᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact ⟨hV.2, hV.1⟩
  have hp := prodPass_unitary hKs hVs
  have es : successiveCarrierPassage K V = (prodPass Kᴴ Vᴴ)ᴴ := successive_eq_prodPass K V
  rw [CommutesPass, es] at hc
  have hpu : (prodPass Kᴴ Vᴴ)ᴴᴴ * (prodPass Kᴴ Vᴴ)ᴴ = 1 ∧ (prodPass Kᴴ Vᴴ)ᴴ * (prodPass Kᴴ Vᴴ)ᴴᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact ⟨hp.2, hp.1⟩
  have h := passed_conjTranspose_of_commutesPass hpu hV hc
  rw [Matrix.conjTranspose_conjTranspose] at h
  have eK : Kᴴ = bundleCross M xfer roots conj keep positive d (ZA) Z :=
    (Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d (ZA) Z lxfer).symm
  rw [eK] at h
  exact h

section Regroup

variable {Zt A B Cc Dd : Type} [Fintype Zt] [DecidableEq Zt] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype Cc] [DecidableEq Cc] [Fintype Dd] [DecidableEq Dd]

/-- The regrouping `(A B)(C D) = A ((B C) D)` of four strands. -/
def regroupFour (A B Cc Dd : Type) : (A × B) × (Cc × Dd) ≃ A × ((B × Cc) × Dd) :=
  (Equiv.prodAssoc A B (Cc × Dd)).trans (Equiv.prodCongr (Equiv.refl A) (Equiv.prodAssoc B Cc Dd).symm)

/-- **The passage through four strands, regrouped.** -/
theorem prodPass_regroupFour (p : Matrix (Zt × A) (A × Zt) ℂ) (q : Matrix (Zt × B) (B × Zt) ℂ)
    (r : Matrix (Zt × Cc) (Cc × Zt) ℂ) (s : Matrix (Zt × Dd) (Dd × Zt) ℂ) :
    reindexPass (regroupFour A B Cc Dd) (prodPass p (prodPass (prodPass q r) s)) =
      prodPass (prodPass p q) (prodPass r s) := by
  ext ⟨z, ⟨a, b⟩, ⟨c, e⟩⟩ ⟨⟨⟨a', b'⟩, ⟨c', e'⟩⟩, z'⟩
  simp only [reindexPass_apply, regroupFour, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map_apply, id, Equiv.prodAssoc_symm_apply, prodPass_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  conv_rhs => enter [2, x]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- **The entries of one step of the action**: the second strand passes the first doubled wire, then the first letter
acts on it and the rest on the rest of the string. -/
theorem actStep_apply (B₀ : Matrix B (A × B) ℂ) (Bn : Matrix Dd (Cc × Dd) ℂ) (Pw : Matrix (B × Cc) (Cc × B) ℂ)
    (x : B × Dd) (c : (A × Cc) × (B × Dd)) :
    ((B₀ ⊗ₖ Bn) * ((1 : Matrix A A ℂ) ⊗ₖ (Pw ⊗ₖ (1 : Matrix Dd Dd ℂ))).submatrix (regroupFour A B Cc Dd)
        (regroupFour A Cc B Dd)) x c =
      ∑ w', ∑ s, B₀ x.1 (c.1.1, s) * Pw (s, w') (c.1.2, c.2.1) * Bn x.2 (w', c.2.2) := by
  obtain ⟨⟨a, w⟩, ⟨s', r'⟩⟩ := c
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, regroupFour,
    Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id,
    Equiv.prodAssoc_symm_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end Regroup

section RegroupWire

variable {l r : ℕ} {Pp : Presentation l r} {Rp : ResiduePalette Pp}
  {A B Cc Dd : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Cc] [DecidableEq Cc]
  [Fintype Dd] [DecidableEq Dd]
  {wA : WordChart Rp A} {wB : WordChart Rp B} {wC : WordChart Rp Cc} {wD : WordChart Rp Dd}

/-- **The regrouping `(A B)(C D) → A ((B C) D)` of four wires is realisable.** -/
theorem realisable_regroupFour_symm (hA : wA.Realisable wA 1) (hB : wB.Realisable wB 1) (hC : wC.Realisable wC 1)
    (hD : wD.Realisable wD 1) :
    ((wA.tensor wB).tensor (wC.tensor wD)).Realisable (wA.tensor ((wB.tensor wC).tensor wD))
      (coordRelabel (regroupFour A B Cc Dd).symm) := by
  have h1 := WordChart.Realisable.assocR hA hB (hC.tensor_one hD)
  have h2 := hA.tensor (WordChart.Realisable.assocL hB hC hD)
  refine (h1.comp h2).of_eq ?_
  rw [one_kron_coordRelabel, coordRelabel_mul_coordRelabel]
  exact coordRelabel_congr fun _ => rfl

/-- **The regrouping `A ((B C) D) → (A B)(C D)` of four wires is realisable.** -/
theorem realisable_regroupFour (hA : wA.Realisable wA 1) (hB : wB.Realisable wB 1) (hC : wC.Realisable wC 1)
    (hD : wD.Realisable wD 1) :
    (wA.tensor ((wB.tensor wC).tensor wD)).Realisable ((wA.tensor wB).tensor (wC.tensor wD))
      (coordRelabel (regroupFour A B Cc Dd)) := by
  have h1 := hA.tensor (WordChart.Realisable.assocR hB hC hD)
  have h2 := WordChart.Realisable.assocL hA hB (hC.tensor_one hD)
  refine (h1.comp h2).of_eq ?_
  rw [one_kron_coordRelabel, coordRelabel_mul_coordRelabel]
  exact coordRelabel_congr fun _ => rfl

end RegroupWire

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

local notation "Yn" => fun n => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => stringActArray M xfer roots conj keep positive d hpc

/-- The coordinates of the word of `n + 1` bundles: the first letter and the rest. -/
abbrev wordSuccEquiv (n : ℕ) : (Wd) (n + 1) ≃ (ZA).L × (Wd) n := Equiv.refl _

/-- The tail of the word passes the first doubled wire, beside the first letter and the rest of the string. -/
def stringActMid (n : ℕ) : Matrix (((ZA).L × DW) × ((Wd) n × (Yn) n)) (((ZA).L × (Wd) n) × (DW × (Yn) n)) ℂ :=
  ((1 : Matrix (ZA).L (ZA).L ℂ) ⊗ₖ (liftWordPassDW M xfer roots conj keep positive d hpc (zw n) ⊗ₖ
    (1 : Matrix ((Yn) n) ((Yn) n) ℂ))).submatrix (regroupFour (ZA).L DW ((Wd) n) ((Yn) n))
    (regroupFour (ZA).L ((Wd) n) DW ((Yn) n))

/-- The first letter acts on the first doubled wire, the rest of the word on the rest of the string. -/
def stringActPair (n : ℕ) : Matrix (DW × (Yn) n) (((ZA).L × DW) × ((Wd) n × (Yn) n)) ℂ :=
  chartAction M xfer roots conj keep positive d hpc ⊗ₖ BA n

/-- The product of the two steps of the action on one more doubled wire. -/
def stringActStep (n : ℕ) : Matrix (DW × (Yn) n) (((ZA).L × (Wd) n) × (DW × (Yn) n)) ℂ :=
  stringActPair M xfer roots conj keep positive d hpc n * stringActMid M xfer roots conj keep positive d hpc n

/-- The action on one more doubled wire, read on the coordinates of the longer string. -/
def stringActSucc (n : ℕ) : Matrix ((Yn) (n + 1)) ((Wd) (n + 1) × (Yn) (n + 1)) ℂ :=
  Matrix.of fun y p => stringActStep M xfer roots conj keep positive d hpc n (dwCons (q := q) n y)
    (wordSuccEquiv M xfer roots conj keep positive d hpc n p.1, dwCons (q := q) n p.2)

/-- **The action of the word on one more doubled wire** (Lemma 15.75, *the algebra of a string*): the rest of the
word passes the first doubled wire, the first letter acts on it, and the rest acts on the rest of the string. -/
theorem stringActArray_succ (n : ℕ) : BA (n + 1) = stringActSucc M xfer roots conj keep positive d hpc n := by
  refine Matrix.ext fun y p => ?_
  rw [stringActSucc, Matrix.of_apply, stringActStep, stringActPair, stringActMid, actStep_apply]
  unfold stringActArray chartSliceArray
  rw [Matrix.of_apply, stringSlices, Matrix.submatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul]
  rfl

set_option quotPrecheck false in
set_option hygiene false in
local notation "σY" Z:max n:max => (bundlePassB M xfer roots conj keep positive d Z (doubledWord n))ᴴ

set_option quotPrecheck false in
set_option hygiene false in
local notation "σW" Z:max n:max => wordZCross M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n) Z

/-- The passage of a bundle through one more doubled wire, the adjoint read as the passage through the product. -/
theorem bundlePassB_succ_conjTranspose (Z : LiftObj M xfer roots conj keep positive d hpc) (n : ℕ) :
    σY Z (n + 1) = reindexPass (dwCons (q := q) n) (prodPass (σD Z) (σY Z n)) := by
  rw [bundlePassB_succ, Matrix.conjTranspose_submatrix, successive_eq_prodPass, Matrix.conjTranspose_conjTranspose]
  rfl

include lxfer in
/-- **The action of the word on the string is passed by every bundle** (Lemma 15.75, *the algebra of a string*;
Lemmas 15.57, 15.71): the bundle `Z̲` passes `𝖠₀^n ⊗ (Vᵛ V)^n` (through the word, then through the string) before the
action as it passes `(Vᵛ V)^n` after it, letter by letter. -/
theorem stringActArray_passed (Z : LiftObj M xfer roots conj keep positive d hpc) :
    ∀ n : ℕ, Passed (prodPass (σW Z n) (σY Z n)) (σY Z n) (BA n)
  | 0 => by
    obtain ⟨hL1, -⟩ := Corner.bothSides_rules M lxfer xfer roots conj keep positive d hpc Z.base Z.base
    have hnil : bundlePassB M xfer roots conj keep positive d Z (doubledWord 0) = coordinateCodeExchange :=
      bundlePass_nil (shoreFamily_mixedLiteral (M := M)) Z.base hL1
    rw [hnil]
    rintro z ⟨⟩ ⟨⟨⟩, ⟨⟩⟩ z'
    simp [prodPass_apply, wordZCross, reindexZ, wordCross, singleWordEquiv, coordinateCodeExchange, stringActArray,
      chartSliceArray, stringSlices, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.one_apply, ite_mul, mul_ite,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Matrix.conjTranspose_apply]
    rw [show Fintype.card (wordL M xfer roots conj keep positive d hpc []) = 1 from rfl]
    by_cases h : z = z'
    · subst h; simp
    · simp [h, Ne.symm h]
  | n + 1 => by
    have ih := stringActArray_passed Z n
    have hP : Passed (prodPass (σW Z n) (σD Z)) (prodPass (σD Z) (σW Z n))
        (liftWordPassDW M xfer roots conj keep positive d hpc (zw n)) := by
      have h := word_dwPassed M xfer roots conj keep positive d lxfer hpc Z (zw n)
      rwa [wordDWPass_eq_liftWordPassDW] at h
    have h3 := (Passed.one_kron_passed (bundleCross M xfer roots conj keep positive d (ZA) Z)
      (Passed.kron_one_passed hP (σY Z n))).reindex (regroupFour (ZA).L ((Wd) n) DW ((Yn) n))
        (regroupFour (ZA).L DW ((Wd) n) ((Yn) n))
    rw [prodPass_regroupFour, prodPass_regroupFour] at h3
    have h4 := (Passed.one_kron_passed (prodPass (bundleCross M xfer roots conj keep positive d (ZA) Z) (σD Z)) ih).mul_passed
      (Passed.kron_one_passed (chartAction_passed M xfer roots conj keep positive d lxfer hpc Z) (σY Z n))
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] at h4
    have h5 := (h3.mul_passed h4).reindex (Equiv.prodCongr (wordSuccEquiv M xfer roots conj keep positive d hpc n)
      (dwCons (q := q) n)) (dwCons (q := q) n)
    rw [← prodPass_reindex_right, ← bundlePassB_succ_conjTranspose] at h5
    rw [stringActArray_succ]
    rw [← wordZCross_cons] at h5
    exact h5

set_option quotPrecheck false in
set_option hygiene false in
local notation "JL" => jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => stringCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wc" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

/-- **The string of doubled wires as legs and as doubled wires one after the other** have the same passages (L1). -/
theorem jointLeg_sameBlocks_string : ∀ n : ℕ, SameBlocks (JL (doubledWord n)) (Sc n) (Equiv.refl _)
  | 0 => SameBlocks.refl _
  | n + 1 => by
    intro s a b y y'
    have ih := jointLeg_sameBlocks_string n
    show passageBlock ((JL ([false, true] ++ doubledWord n)).pass s) a b y y' =
      passageBlock (((V₀).tensor (Sc n)).pass s) a b (strAppendEquiv [false, true] (doubledWord n) y)
        (strAppendEquiv [false, true] (doubledWord n) y')
    rw [jointLeg_append_block M xfer roots conj keep positive d lxfer hpc, FrobCodeFamily.Carrier.tensor_pass,
      passageBlock_successiveCarrierPassage, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.kroneckerMap_apply, ih s a h]
    rfl

/-- **The action of the word on the string is a map of carriers of the joint family** (Lemma 15.75, *the algebra of
a string*). -/
theorem stringActArray_jointHom (n : ℕ) :
    FrobCodeFamily.Carrier.Hom ((wc (zw n)).tensor (JL (doubledWord n))) (JL (doubledWord n)) (BA n) := by
  have h := carrierHom_of_passReaderNatural (wc (zw n)) (Sc n) (BA n)
    (fun s => chart_string_slices_natural M xfer roots conj keep positive d lxfer hpc n s)
  have hS := jointLeg_sameBlocks_string M xfer roots conj keep positive d lxfer hpc n
  exact frobHom_submatrix (sameBlocks_tensor_right M xfer roots conj keep positive d lxfer hpc (wc (zw n)) hS) hS h

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WW" => wordWC M xfer roots conj keep positive d hpc

include conj keep positive lxfer in
/-- **The middle step of the action on one more doubled wire is realisable**: the rest of the word passes the first
doubled wire. -/
theorem stringActMid_realisable (n : ℕ) :
    (((bundleWC M (ZA)).tensor (WW (zw n))).tensor ((Ls [false, true]).tensor (Ls (doubledWord n)))).Realisable
      (((bundleWC M (ZA)).tensor (Ls [false, true])).tensor ((WW (zw n)).tensor (Ls (doubledWord n))))
      (stringActMid M xfer roots conj keep positive d hpc n) := by
  have wZ := bundleWC_wire M (ZA)
  have wW := wordWC_wire M xfer roots conj keep positive d hpc (zw n)
  have wD := legString_wire (M := M) C positive [false, true]
  have wY := legString_wire (M := M) C positive (doubledWord n)
  have hP : ((WW (zw n)).tensor (Ls [false, true])).Realisable ((Ls [false, true]).tensor (WW (zw n)))
      (liftWordPassDW M xfer roots conj keep positive d hpc (zw n)) := by
    have h := wordDWPass_realisable M xfer roots conj keep positive d lxfer hpc (zw n)
    rwa [wordDWPass_eq_liftWordPassDW] at h
  have hK := wZ.tensor (hP.tensor wY)
  have h := ((realisable_regroupFour_symm wZ wW wD wY).comp hK).comp (realisable_regroupFour wZ wD wW wY)
  refine h.of_eq ?_
  unfold stringActMid
  rw [submatrix_eq_coordRelabel, Matrix.mul_assoc]

include conj keep positive lxfer in
/-- **The action of the word on the string is realisable**, up to a nonzero factor (Lemma 15.75, *the algebra of a
string*; Lemma 15.71). -/
theorem stringActArray_realisable : ∀ n : ℕ, ∃ c : ℂ, c ≠ 0 ∧
    ((WW (zw n)).tensor (Ls (doubledWord n))).Realisable (Ls (doubledWord n)) (c • BA n)
  | 0 => by
    refine ⟨1, one_ne_zero, ?_⟩
    have h := (legString_wire (M := M) C positive []).unitLeft_symm
    refine h.of_eq ?_
    ext ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
    simp [coordRelabel_apply, stringActArray, chartSliceArray, stringSlices]
  | n + 1 => by
    obtain ⟨c₀, hc₀, h₀⟩ := chartAction_word_realisable M xfer roots conj keep positive d hpc
    obtain ⟨c, hc, hn⟩ := stringActArray_realisable n
    have hPair := h₀.tensor hn
    have hStep := (stringActMid_realisable M xfer roots conj keep positive d lxfer hpc n).comp hPair
    have hStep' : (((bundleWC M (ZA)).tensor (WW (zw n))).tensor ((Ls [false, true]).tensor (Ls (doubledWord n)))).Realisable
        ((Ls [false, true]).tensor (Ls (doubledWord n))) ((c₀ * c) • stringActStep M xfer roots conj keep positive d hpc n) := by
      refine hStep.of_eq ?_
      unfold stringActStep stringActPair
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.smul_mul]
    have hrow := legString_join_realisable (M := M) positive [false, true] (doubledWord n)
    have e2 : (1 : Matrix ((Wd) (n + 1)) ((Wd) (n + 1)) ℂ) ⊗ₖ coordRelabel (dwCons (q := q) n).symm =
        coordRelabel (Equiv.prodCongr (wordSuccEquiv M xfer roots conj keep positive d hpc n) (dwCons (q := q) n)).symm := by
      rw [one_kron_coordRelabel]
      exact coordRelabel_congr fun _ => rfl
    have hcol := ((wordWC_wire M xfer roots conj keep positive d hpc (zw (n + 1))).tensor
      (legString_split_realisable (M := M) positive [false, true] (doubledWord n))).of_eq e2
    have h := (hcol.comp hStep').comp hrow
    refine ⟨c₀ * c, mul_ne_zero hc₀ hc, h.of_eq ?_⟩
    have e1 : stringActSucc M xfer roots conj keep positive d hpc n =
        (stringActStep M xfer roots conj keep positive d hpc n).submatrix (dwCons (q := q) n)
          (Equiv.prodCongr (wordSuccEquiv M xfer roots conj keep positive d hpc n) (dwCons (q := q) n)) := by
      ext; rfl
    rw [stringActArray_succ, e1, submatrix_eq_coordRelabel, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rfl

end SymPlGH.Paper.Section15Steps
