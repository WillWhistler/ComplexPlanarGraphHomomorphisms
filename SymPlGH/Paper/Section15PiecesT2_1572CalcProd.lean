module

public import SymPlGH.Paper.Section15PiecesT2_1572Calc
public import SymPlGH.Paper.Section15PiecesT3_1572
public import SymPlGH.Paper.Section15BundlesPaidCharts
public import SymPlGH.Paper.Section15StepsStringPassagesProofRealisable
public import SymPlGH.Paper.Section15StepsLiftsSandwichRealisable

/-!
# The product over `𝒩` of maps of the lifts, at the family of Lemma 15.67(a)

Paper: Lemmas 15.67, 15.71 and 15.75.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-! ### Maps of carriers: composites, juxtapositions and regroupings -/

section CarrierMaps

open SymPlGH.Evaluation.Odd.Codes

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
  {X Y Z X' Y' X₀ Y₀ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [Fintype X₀] [DecidableEq X₀] [Fintype Y₀]
  [DecidableEq Y₀]

/-- **Two carriers with the same blocks**, read through an identification `e` of their strands. -/
def SameBlocks (V₀ : F.Carrier X₀) (V : F.Carrier X) (e : X₀ ≃ X) : Prop :=
  ∀ s a b x x', passageBlock (V₀.pass s) a b x x' = passageBlock (V.pass s) a b (e x) (e x')

theorem SameBlocks.refl (V : F.Carrier X) : SameBlocks V V (Equiv.refl X) := fun _ _ _ _ _ => rfl

theorem SameBlocks.trans {V₀ : F.Carrier X₀} {V' : F.Carrier X'} {V : F.Carrier X} {e : X₀ ≃ X'} {e' : X' ≃ X}
    (h : SameBlocks V₀ V' e) (h' : SameBlocks V' V e') : SameBlocks V₀ V (e.trans e') :=
  fun s a b x x' => (h s a b x x').trans (h' s a b (e x) (e x'))

theorem SameBlocks.symm {V₀ : F.Carrier X₀} {V : F.Carrier X} {e : X₀ ≃ X} (h : SameBlocks V₀ V e) :
    SameBlocks V V₀ e.symm := fun s a b x x' => by
  rw [h s a b (e.symm x) (e.symm x'), Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem frobHom_comp {V : F.Carrier X} {V' : F.Carrier Y} {V'' : F.Carrier Z} {Mf : Matrix Y X ℂ}
    {N : Matrix Z Y ℂ} (h : FrobCodeFamily.Carrier.Hom V V' Mf) (h' : FrobCodeFamily.Carrier.Hom V' V'' N) :
    FrobCodeFamily.Carrier.Hom V V'' (N * Mf) := by
  intro s a b
  rw [← Matrix.mul_assoc, h' s a b, Matrix.mul_assoc, h s a b, Matrix.mul_assoc]

theorem frobHom_one (V : F.Carrier X) : FrobCodeFamily.Carrier.Hom V V (1 : Matrix X X ℂ) := by
  intro s a b
  rw [Matrix.mul_one, Matrix.one_mul]

theorem frobHom_tensor {V₁ : F.Carrier X} {V₁' : F.Carrier X'} {V₂ : F.Carrier Y} {V₂' : F.Carrier Y'}
    {M₁ : Matrix X' X ℂ} {M₂ : Matrix Y' Y ℂ} (h₁ : FrobCodeFamily.Carrier.Hom V₁ V₁' M₁)
    (h₂ : FrobCodeFamily.Carrier.Hom V₂ V₂' M₂) :
    FrobCodeFamily.Carrier.Hom (V₁.tensor V₂) (V₁'.tensor V₂') (M₁ ⊗ₖ M₂) := by
  intro s a b
  rw [FrobCodeFamily.Carrier.tensor_pass, FrobCodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage,
    passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h₁ s h b, h₂ s a h]

/-- **A map of carriers read through identifications of the strands with the same blocks.** -/
theorem frobHom_submatrix {V : F.Carrier X} {W : F.Carrier Y} {V₀ : F.Carrier X₀} {W₀ : F.Carrier Y₀}
    {eX : X₀ ≃ X} {eY : Y₀ ≃ Y} (hV : SameBlocks V₀ V eX) (hW : SameBlocks W₀ W eY) {Mf : Matrix Y X ℂ}
    (h : FrobCodeFamily.Carrier.Hom V W Mf) : FrobCodeFamily.Carrier.Hom V₀ W₀ (Mf.submatrix eY eX) := by
  intro s a b
  ext y₀ x₀
  have e := congrFun (congrFun (h s a b) (eY y₀)) (eX x₀)
  simp only [Matrix.mul_apply, Matrix.submatrix_apply] at e ⊢
  simp only [hV s a b, hW s a b]
  rw [show (∑ j, passageBlock (W.pass s) a b (eY y₀) (eY j) * Mf (eY j) (eX x₀)) =
      ∑ j, passageBlock (W.pass s) a b (eY y₀) j * Mf j (eX x₀) from
    Fintype.sum_equiv eY _ _ fun _ => rfl, e]
  exact (Fintype.sum_equiv eX _ _ fun _ => rfl).symm

/-- The regrouping `(A B) C = A (B C)` of carriers. -/
theorem sameBlocks_assoc (A : F.Carrier X) (B : F.Carrier Y) (Cc : F.Carrier Z) :
    SameBlocks ((A.tensor B).tensor Cc) (A.tensor (B.tensor Cc)) (Equiv.prodAssoc X Y Z) := by
  intro s a b x x'
  simp only [FrobCodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Equiv.prodAssoc_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A carrier passed trivially beside another. -/
theorem sameBlocks_unit_tensor {A : F.Carrier Unit}
    (hA : ∀ s a b, passageBlock (A.pass s) a b = if a = b then 1 else 0) (B : F.Carrier Y) :
    SameBlocks (A.tensor B) B (Equiv.punitProd Y) := by
  intro s a b x x'
  have e : passageBlock ((A.tensor B).pass s) a b = (1 : Matrix Unit Unit ℂ) ⊗ₖ passageBlock (B.pass s) a b := by
    rw [FrobCodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
    rw [Finset.sum_eq_single b (fun h _ hb => by rw [hA, if_neg hb, Matrix.zero_kronecker]) (by simp), hA,
      if_pos rfl]
  rw [e]
  obtain ⟨⟨⟩, y⟩ := x
  obtain ⟨⟨⟩, y'⟩ := x'
  simp [Matrix.kroneckerMap_apply]

/-- The adjoint of a unitary map of carriers is a map of carriers. -/
theorem frobHom_conjTranspose_of_unitary {V : F.Carrier X} {V' : F.Carrier Y} {Mf : Matrix Y X ℂ}
    (hu : Mfᴴ * Mf = 1 ∧ Mf * Mfᴴ = 1) (h : FrobCodeFamily.Carrier.Hom V V' Mf) :
    FrobCodeFamily.Carrier.Hom V' V Mfᴴ := by
  intro s a b
  calc passageBlock (V.pass s) a b * Mfᴴ = Mfᴴ * Mf * passageBlock (V.pass s) a b * Mfᴴ := by
        rw [hu.1, Matrix.one_mul]
    _ = Mfᴴ * (passageBlock (V'.pass s) a b * Mf) * Mfᴴ := by rw [h s a b]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hu.2, Matrix.mul_one]

/-- A carrier passed trivially beside another, on the right. -/
theorem sameBlocks_tensor_unit {A : F.Carrier Unit}
    (hA : ∀ s a b, passageBlock (A.pass s) a b = if a = b then 1 else 0) (B : F.Carrier Y) :
    SameBlocks (B.tensor A) B (Equiv.prodPUnit Y) := by
  intro s a b x x'
  have e : passageBlock ((B.tensor A).pass s) a b = passageBlock (B.pass s) a b ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [FrobCodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
    rw [Finset.sum_eq_single a (fun h _ hb => by rw [hA, if_neg (Ne.symm hb), Matrix.kronecker_zero]) (by simp), hA,
      if_pos rfl]
  rw [e]
  obtain ⟨y, ⟨⟩⟩ := x
  obtain ⟨y', ⟨⟩⟩ := x'
  simp [Matrix.kroneckerMap_apply]

end CarrierMaps

/-! ### The passages of words of bundles are maps of carriers -/

section WordHom

open SymPlGH.Evaluation.Odd.Codes

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wp" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "wc" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

theorem sameBlocks_tensor_right {X X₀ Y : Type} [Fintype X] [DecidableEq X] [Fintype X₀] [DecidableEq X₀]
    [Fintype Y] [DecidableEq Y] (A : (Fp).Carrier Y) {V₀ : (Fp).Carrier X₀} {V : (Fp).Carrier X} {e : X₀ ≃ X}
    (h : SameBlocks V₀ V e) : SameBlocks (A.tensor V₀) (A.tensor V) (Equiv.prodCongr (Equiv.refl Y) e) := by
  intro s a b x x'
  simp only [FrobCodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Equiv.prodCongr_apply, Equiv.coe_refl, h s]
  rfl

theorem liftWordCarrier_nil_block (s : Bool ⊕ PartCIndex) (a b : ((Fp).code s).H) :
    passageBlock ((wc []).pass s) a b = if a = b then 1 else 0 :=
  jointLeg_nil_block M xfer roots conj keep positive d lxfer hpc Wp s a b

/-- **The carrier of a concatenation is the tensor of the carriers of the two words.** -/
theorem sameBlocks_wordAppend : ∀ U V : List (LiftObj M xfer roots conj keep positive d hpc),
    SameBlocks (wc (U ++ V)) ((wc U).tensor (wc V)) (wordAppend M xfer roots conj keep positive d hpc U V)
  | [], V => (sameBlocks_unit_tensor (A := wc []) (liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc)
      (wc V)).symm
  | B :: U, V => (sameBlocks_tensor_right M xfer roots conj keep positive d lxfer hpc (bc B)
      (sameBlocks_wordAppend U V)).trans (sameBlocks_assoc (bc B) (wc U) (wc V)).symm

/-- **The passage of two bundles is a map of the carriers of the joint family** (Lemma 15.57): for the coarse label
wires by `bundleCross_hom`, for the bundles of the family by the Yang–Baxter relation of three bundles. -/
theorem bundleCross_jointHom (B B' : LiftObj M xfer roots conj keep positive d hpc) :
    FrobCodeFamily.Carrier.Hom ((bc B).tensor (bc B')) ((bc B').tensor (bc B))
      (bundleCross M xfer roots conj keep positive d B B') := by
  intro s a c
  rcases s with b | t
  · exact bundleCross_hom M xfer roots conj keep positive d B B' lxfer b a c
  · exact blocks_of_probeHalfBraid _ _ _ ((probeHalfBraid_iff_matrices _ _ _).2
      (bundle_yb_three M xfer roots conj keep positive d ((Wp) t).B B B' lxfer).symm) a c

/-- **The passage of a bundle through a word of bundles is a map of carriers.** -/
theorem bundleWordCross_jointHom (B : LiftObj M xfer roots conj keep positive d hpc) :
    ∀ V : List (LiftObj M xfer roots conj keep positive d hpc),
      FrobCodeFamily.Carrier.Hom ((bc B).tensor (wc V)) ((wc V).tensor (bc B))
        (bundleWordCross M xfer roots conj keep positive d hpc B V)
  | [] => by
    have h := frobHom_submatrix
      (sameBlocks_tensor_unit (A := wc []) (liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc) (bc B))
      (sameBlocks_unit_tensor (A := wc []) (liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc) (bc B))
      (frobHom_one (bc B))
    have e : bundleWordCross M xfer roots conj keep positive d hpc B [] =
        (1 : Matrix B.L B.L ℂ).submatrix (Equiv.punitProd B.L) (Equiv.prodPUnit B.L) := by
      ext ⟨⟨⟩, x⟩ ⟨y, ⟨⟩⟩
      simp [bundleWordCross, Matrix.one_apply]
    rw [e]
    exact h
  | C :: V => by
    have h2 := frobHom_submatrix (sameBlocks_assoc (bc B) (bc C) (wc V)).symm
      (sameBlocks_assoc (bc C) (bc B) (wc V)).symm
      (frobHom_tensor (bundleCross_jointHom M xfer roots conj keep positive d lxfer hpc B C) (frobHom_one (wc V)))
    have h1 := frobHom_submatrix (SameBlocks.refl ((bc C).tensor ((bc B).tensor (wc V))))
      (sameBlocks_assoc (bc C) (wc V) (bc B))
      (frobHom_tensor (frobHom_one (bc C)) (bundleWordCross_jointHom B V))
    exact frobHom_comp h2 h1

/-- **The passage of a word of bundles through another is a map of carriers.** -/
theorem wordCross_jointHom : ∀ U V : List (LiftObj M xfer roots conj keep positive d hpc),
    FrobCodeFamily.Carrier.Hom ((wc U).tensor (wc V)) ((wc V).tensor (wc U))
      (wordCross M xfer roots conj keep positive d hpc U V)
  | [], V => by
    have h := frobHom_submatrix
      (sameBlocks_unit_tensor (A := wc []) (liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc) (wc V))
      (sameBlocks_tensor_unit (A := wc []) (liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc) (wc V))
      (frobHom_one (wc V))
    have e : wordCross M xfer roots conj keep positive d hpc [] V =
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc V) (wordL M xfer roots conj keep positive d hpc V) ℂ).submatrix
          (Equiv.prodPUnit _) (Equiv.punitProd _) := by
      ext ⟨x, ⟨⟩⟩ ⟨⟨⟩, y⟩
      simp [wordCross, Matrix.one_apply]
    rw [e]
    exact h
  | B :: U, V => by
    have h2 := frobHom_submatrix (sameBlocks_assoc (bc B) (wc U) (wc V)) (sameBlocks_assoc (bc B) (wc V) (wc U))
      (frobHom_tensor (frobHom_one (bc B)) (wordCross_jointHom U V))
    have h1 := frobHom_submatrix (SameBlocks.refl (((bc B).tensor (wc V)).tensor (wc U)))
      (sameBlocks_assoc (wc V) (bc B) (wc U)).symm
      (frobHom_tensor (bundleWordCross_jointHom M xfer roots conj keep positive d lxfer hpc B V) (frobHom_one (wc U)))
    exact frobHom_comp h2 h1

/-- **The passage of a word of bundles through another, on the concatenations, is a map of carriers.** -/
theorem wordCross_append_jointHom (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    FrobCodeFamily.Carrier.Hom (wc (U ++ V)) (wc (V ++ U))
      ((wordCross M xfer roots conj keep positive d hpc U V).submatrix
        (wordAppend M xfer roots conj keep positive d hpc V U) (wordAppend M xfer roots conj keep positive d hpc U V)) :=
  frobHom_submatrix (sameBlocks_wordAppend M xfer roots conj keep positive d lxfer hpc U V)
    (sameBlocks_wordAppend M xfer roots conj keep positive d lxfer hpc V U)
    (wordCross_jointHom M xfer roots conj keep positive d lxfer hpc U V)

end WordHom

/-! ### Maps of carriers commute with the right action of `𝒩` -/

section RightAct

/-- The right action of `𝒩` beside a carrier, through its passage: `ρ_V(w) = c^* (1 ⊗ R_w) c`. -/
theorem numberedRightAct_eq_conj {Y : Type} [Fintype Y] [DecidableEq Y] (V : (Fp).Carrier Y) (w : Fin k → ℂ) :
    SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) w =
      (R.carrierPass V)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * R.carrierPass V := by
  have hP := frobRefPass_productLaw R V
  have hU := frobRefPass_unit R V
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  rw [← SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ hL hU w]
  rfl

/-- **A map of carriers beside `𝒩` commutes with the right actions** (Lemma 13.19). -/
theorem one_kron_hom_numberedRightAct {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    {V : (Fp).Carrier Y} {V' : (Fp).Carrier Y'} {f : Matrix Y' Y ℂ}
    (h : SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom V V' f) (w : Fin k → ℂ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) w =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V') w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) := by
  have hc := carrierPass_mul_of_hom R h
  have u := R.carrierPass_unitary V
  have u' := R.carrierPass_unitary V'
  have hc' : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * (R.carrierPass V)ᴴ =
      (R.carrierPass V')ᴴ * (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
    calc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * (R.carrierPass V)ᴴ
        = (R.carrierPass V')ᴴ * (R.carrierPass V' * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f)) * (R.carrierPass V)ᴴ := by
          rw [← Matrix.mul_assoc (R.carrierPass V')ᴴ, u'.1, Matrix.one_mul]
      _ = _ := by rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, u.2, Matrix.mul_one]
  have hk : (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) =
      ((1 : Matrix Y' Y' ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  rw [numberedRightAct_eq_conj, numberedRightAct_eq_conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc',
    Matrix.mul_assoc _ (f ⊗ₖ _), hk, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← hc]
  simp only [Matrix.mul_assoc]

/-- **A map beside `𝒩` commutes with the left multiplications.** -/
theorem one_kron_leftMulR_comm {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (f : Matrix Y' Y ℂ) (z : Fin k → ℂ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- The passage of two words of lifts is the passage of their bundles beside the identity of `𝒩`. -/
theorem liftWordCross_eq (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) U V =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (wordCross M xfer roots conj keep positive d hpc U V).submatrix
        (wordAppend M xfer roots conj keep positive d hpc V U) (wordAppend M xfer roots conj keep positive d hpc U V) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp [liftWordCross, Matrix.kroneckerMap_apply]

/-- **The passage of two words of lifts commutes with the left actions of `𝒩`.** -/
theorem liftWordCross_wordLeft (U V : List (LiftObj M xfer roots conj keep positive d hpc)) (z : Fin k → ℂ) :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) U V *
        wordLeft M xfer roots conj keep positive d lxfer hpc R (U ++ V) z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R (V ++ U) z *
        liftWordCross M xfer roots conj keep positive d hpc (k := k) U V := by
  rw [liftWordCross_eq]
  exact one_kron_leftMulR_comm M xfer roots conj keep positive d lxfer hpc R _ z

/-- **The passage of two words of lifts commutes with the right actions of `𝒩`** (Lemma 15.67: the passages of the
bundles are maps of carriers). -/
theorem liftWordCross_wordRight (U V : List (LiftObj M xfer roots conj keep positive d hpc)) (w : Fin k → ℂ) :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) U V *
        wordRight M xfer roots conj keep positive d lxfer hpc R (U ++ V) w =
      wordRight M xfer roots conj keep positive d lxfer hpc R (V ++ U) w *
        liftWordCross M xfer roots conj keep positive d hpc (k := k) U V := by
  rw [liftWordCross_eq]
  exact one_kron_hom_numberedRightAct M xfer roots conj keep positive d lxfer hpc R
    (wordCross_append_jointHom M xfer roots conj keep positive d lxfer hpc U V) w

end RightAct

/-- Carrying past a carrier is `passOver` of its passage. -/
theorem carriedPast_eq_passOver {Y T T' : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
    [Fintype T'] [DecidableEq T'] (V : (Fp).Carrier Y) (f : Matrix (Fin k × T') (Fin k × T) ℂ) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V f = passOver (R.carrierPass V) f := rfl

theorem liftWordCarrier_nil_pass :
    R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc []) = passNil (k := k) :=
  carrierPass_jointLeg_nil M xfer roots conj keep positive d lxfer hpc _ R

/-! ### Carrying past a word of bundles, letter by letter -/

/-- The passage of `𝒩` through a word of bundles. -/
abbrev wordPass (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    Matrix (wordL M xfer roots conj keep positive d hpc U × Fin k) (Fin k × wordL M xfer roots conj keep positive d hpc U) ℂ :=
  R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)

theorem wordPass_cons (B : LiftObj M xfer roots conj keep positive d hpc)
    (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    wordPass M xfer roots conj keep positive d lxfer hpc R (B :: U) =
      passComp (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
        (wordPass M xfer roots conj keep positive d lxfer hpc R U) := by
  rw [passComp_eq_successive]
  exact carrierPass_tensor R _ _

theorem wordPass_unitary (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    (wordPass M xfer roots conj keep positive d lxfer hpc R U)ᴴ * wordPass M xfer roots conj keep positive d lxfer hpc R U = 1 ∧
      wordPass M xfer roots conj keep positive d lxfer hpc R U * (wordPass M xfer roots conj keep positive d lxfer hpc R U)ᴴ = 1 :=
  R.carrierPass_unitary _

/-- **The entries of `1_U ⊗_𝒩 g`.** -/
theorem liftWordProd_one_left_apply {U V V' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ)
    (a b : Fin k) (w' : wordL M xfer roots conj keep positive d hpc (U ++ V'))
    (w : wordL M xfer roots conj keep positive d hpc (U ++ V)) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ) g
        (a, w') (b, w) =
      ∑ y, ∑ b₁, ∑ b₂, star (wordPass M xfer roots conj keep positive d lxfer hpc R U (y, b₁)
          (a, (wordAppend M xfer roots conj keep positive d hpc U V' w').1)) *
        g (b₁, (wordAppend M xfer roots conj keep positive d hpc U V' w').2)
          (b₂, (wordAppend M xfer roots conj keep positive d hpc U V w).2) *
        wordPass M xfer roots conj keep positive d lxfer hpc R U (y, b₂) (b, (wordAppend M xfer roots conj keep positive d hpc U V w).1) := by
  unfold liftWordProd
  rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.submatrix_apply]
  simp only [liftAppend, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id,
    Equiv.prodAssoc_symm_apply]
  exact passOver_apply _ _ _ _ _ _ _ _

/-- **The entries of `f ⊗_𝒩 1_V`.** -/
theorem liftWordProd_one_right_apply {U U' V : List (LiftObj M xfer roots conj keep positive d hpc)}
    (f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ)
    (a b : Fin k) (w' : wordL M xfer roots conj keep positive d hpc (U' ++ V))
    (w : wordL M xfer roots conj keep positive d hpc (U ++ V)) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R f
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k V) (liftL M xfer roots conj keep positive d hpc k V) ℂ)
        (a, w') (b, w) =
      f (a, (wordAppend M xfer roots conj keep positive d hpc U' V w').1) (b, (wordAppend M xfer roots conj keep positive d hpc U V w).1) *
        if (wordAppend M xfer roots conj keep positive d hpc U' V w').2 = (wordAppend M xfer roots conj keep positive d hpc U V w).2
        then 1 else 0 := by
  unfold liftWordProd
  rw [carriedPast_one, Matrix.mul_one, Matrix.submatrix_apply]
  simp only [liftAppend, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id,
    Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem wordPass_nil : wordPass M xfer roots conj keep positive d lxfer hpc R [] = passNil (k := k) :=
  carrierPass_jointLeg_nil M xfer roots conj keep positive d lxfer hpc _ R

/-- **`1 ⊗_𝒩 g` beside the empty word is `g`.** -/
theorem liftWordProd_nil_left {V V' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k []) (liftL M xfer roots conj keep positive d hpc k []) ℂ) g = g := by
  have hc : Fintype.card (wordL M xfer roots conj keep positive d hpc []) = 1 := rfl
  ext ⟨a, w'⟩ ⟨b, w⟩
  rw [liftWordProd_one_left_apply, wordPass_nil]
  simp [passNil, wordAppend, hc]
  rfl

theorem wordAppend_cons_apply (B : LiftObj M xfer roots conj keep positive d hpc)
    (U V : List (LiftObj M xfer roots conj keep positive d hpc)) (z : B.L)
    (w : wordL M xfer roots conj keep positive d hpc (U ++ V)) :
    wordAppend M xfer roots conj keep positive d hpc (B :: U) V (z, w) =
      ((z, (wordAppend M xfer roots conj keep positive d hpc U V w).1),
        (wordAppend M xfer roots conj keep positive d hpc U V w).2) := rfl

theorem wordAppend_single_apply (B : LiftObj M xfer roots conj keep positive d hpc)
    (V : List (LiftObj M xfer roots conj keep positive d hpc)) (z : B.L)
    (w : wordL M xfer roots conj keep positive d hpc V) :
    wordAppend M xfer roots conj keep positive d hpc [B] V (z, w) = ((z, ()), w) := rfl

theorem wordAppend_cons_apply' (B : LiftObj M xfer roots conj keep positive d hpc)
    (U V : List (LiftObj M xfer roots conj keep positive d hpc))
    (x : wordL M xfer roots conj keep positive d hpc ((B :: U) ++ V)) :
    wordAppend M xfer roots conj keep positive d hpc (B :: U) V x =
      ((x.1, (wordAppend M xfer roots conj keep positive d hpc U V x.2).1),
        (wordAppend M xfer roots conj keep positive d hpc U V x.2).2) := rfl

theorem wordAppend_nil_apply (V : List (LiftObj M xfer roots conj keep positive d hpc))
    (w : wordL M xfer roots conj keep positive d hpc V) :
    wordAppend M xfer roots conj keep positive d hpc [] V w = ((), w) := rfl

theorem sum_wordL_cons {β : Type} [AddCommMonoid β] (B : LiftObj M xfer roots conj keep positive d hpc)
    (U : List (LiftObj M xfer roots conj keep positive d hpc))
    (f : wordL M xfer roots conj keep positive d hpc (B :: U) → β) :
    ∑ x, f x = ∑ z : B.L, ∑ u : wordL M xfer roots conj keep positive d hpc U, f (z, u) :=
  Fintype.sum_prod_type f

theorem sum_wordL_nil {β : Type} [AddCommMonoid β] (f : wordL M xfer roots conj keep positive d hpc [] → β) :
    ∑ x, f x = f () :=
  Fintype.sum_unique (ι := Unit) f

/-- **`1 ⊗_𝒩 g` beside a word is made letter by letter**: `1_{B U} ⊗_𝒩 g = 1_B ⊗_𝒩 (1_U ⊗_𝒩 g)`. -/
theorem liftWordProd_cons_left (B : LiftObj M xfer roots conj keep positive d hpc)
    {U V V' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k (B :: U)) (liftL M xfer roots conj keep positive d hpc k (B :: U)) ℂ) g =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [B]) (liftL M xfer roots conj keep positive d hpc k [B]) ℂ)
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ) g) := by
  ext ⟨a, z', w'⟩ ⟨b, z, w⟩
  rw [liftWordProd_one_left_apply, liftWordProd_one_left_apply, wordAppend_cons_apply, wordAppend_cons_apply,
    wordAppend_single_apply, wordAppend_single_apply, wordPass_cons, wordPass_cons, wordPass_nil, sum_wordL_cons,
    sum_wordL_cons]
  simp only [liftWordProd_one_left_apply, sum_wordL_nil, passComp, passNil, Matrix.of_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, star_one, star_zero,
    apply_ite star, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => enter [2, yU, 2, d1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, yU]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, j', 2, yU, 2, d1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, j', 2, yU]; rw [Finset.sum_comm]
  conv_lhs => enter [2, j']; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- **`1_B ⊗_𝒩 h` for one bundle** is `h` carried past the bundle. -/
theorem liftWordProd_single_left (B : LiftObj M xfer roots conj keep positive d hpc)
    {W W' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (h : Matrix (liftL M xfer roots conj keep positive d hpc k W') (liftL M xfer roots conj keep positive d hpc k W) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [B]) (liftL M xfer roots conj keep positive d hpc k [B]) ℂ) h =
      (passOver (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) h).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  ext ⟨a, z', w'⟩ ⟨b, z, w⟩
  rw [liftWordProd_one_left_apply, wordAppend_single_apply, wordAppend_single_apply, wordPass_cons, wordPass_nil,
    sum_wordL_cons, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_symm_apply, passOver_apply]
  simp only [sum_wordL_nil, passComp, passNil, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The right action of `𝒩` on the lifts of a word with a first letter** is the right action on the rest carried past
the first letter. -/
theorem wordRight_cons (B : LiftObj M xfer roots conj keep positive d hpc)
    (W : List (LiftObj M xfer roots conj keep positive d hpc)) (w : Fin k → ℂ) :
    wordRight M xfer roots conj keep positive d lxfer hpc R (B :: W) w =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [B]) (liftL M xfer roots conj keep positive d hpc k [B]) ℂ)
        (wordRight M xfer roots conj keep positive d lxfer hpc R W w) := by
  rw [liftWordProd_single_left]
  unfold wordRight
  rw [numberedRightAct_eq_conj, numberedRightAct_eq_conj]
  change (wordPass M xfer roots conj keep positive d lxfer hpc R (B :: W))ᴴ * _ *
    wordPass M xfer roots conj keep positive d lxfer hpc R (B :: W) = _
  rw [wordPass_cons, passComp_conj_one_kron]

/-- **The right action of `𝒩` on the lifts of a concatenation** is `1_U ⊗_𝒩 ρ_V(w)`. -/
theorem wordRight_append : ∀ (U V : List (LiftObj M xfer roots conj keep positive d hpc)) (w : Fin k → ℂ),
    wordRight M xfer roots conj keep positive d lxfer hpc R (U ++ V) w =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ)
        (wordRight M xfer roots conj keep positive d lxfer hpc R V w)
  | [], V, w => (liftWordProd_nil_left M xfer roots conj keep positive d lxfer hpc R _).symm
  | B :: U, V, w => by
    rw [liftWordProd_cons_left, ← wordRight_append U V w]
    exact wordRight_cons M xfer roots conj keep positive d lxfer hpc R B (U ++ V) w

/-- **The left action of `𝒩` on the lifts of a concatenation** is `L_z ⊗ 1` on the first word, beside the second. -/
theorem wordLeft_append (U V : List (LiftObj M xfer roots conj keep positive d hpc)) (z : Fin k → ℂ) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R (U ++ V) z =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R (wordLeft M xfer roots conj keep positive d lxfer hpc R U z)
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k V) (liftL M xfer roots conj keep positive d hpc k V) ℂ) := by
  ext ⟨a, w'⟩ ⟨b, w⟩
  rw [liftWordProd_one_right_apply]
  simp only [wordLeft, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hw : w' = w
  · subst hw; simp
  · have hne := (wordAppend M xfer roots conj keep positive d hpc U V).injective.ne hw
    rw [if_neg hw]
    by_cases h1 : (wordAppend M xfer roots conj keep positive d hpc U V w').1 =
        (wordAppend M xfer roots conj keep positive d hpc U V w).1
    · have h2 : (wordAppend M xfer roots conj keep positive d hpc U V w').2 ≠
          (wordAppend M xfer roots conj keep positive d hpc U V w).2 := fun h2 => hne (Prod.ext h1 h2)
      simp [h2]
    · simp [h1]

/-- **The two actions of `𝒩` on the lifts of a word commute.** -/
theorem wordLeft_wordRight_comm (U : List (LiftObj M xfer roots conj keep positive d hpc)) (z w : Fin k → ℂ) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R U z * wordRight M xfer roots conj keep positive d lxfer hpc R U w =
      wordRight M xfer roots conj keep positive d lxfer hpc R U w * wordLeft M xfer roots conj keep positive d lxfer hpc R U z := by
  have hP := frobRefPass_productLaw R (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)
  have hU := frobRefPass_unit R (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  have e := SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    _ hL hU w
  unfold wordLeft wordRight
  rw [← e]
  exact leftMul_comm_rightAct (frobRegAlg R) (frobRegAlg_assoc R) _ hL z w

/-! ### The product over `𝒩` of maps commuting with the two actions -/

section Actions

variable {U U' V V' : List (LiftObj M xfer roots conj keep positive d hpc)}
  {f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
  {g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ}

/-- **The product over `𝒩` of two maps of bimodules commutes with the left actions.** -/
theorem liftWordProd_wordLeft
    (hfl : ∀ z, f * wordLeft M xfer roots conj keep positive d lxfer hpc R U z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R U' z * f)
    (hfr : ∀ w, f * wordRight M xfer roots conj keep positive d lxfer hpc R U w =
      wordRight M xfer roots conj keep positive d lxfer hpc R U' w * f)
    (hgl : ∀ z, g * wordLeft M xfer roots conj keep positive d lxfer hpc R V z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R V' z * g) (z : Fin k → ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R f g *
        wordLeft M xfer roots conj keep positive d lxfer hpc R (U ++ V) z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R (U' ++ V') z *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R f g := by
  rw [wordLeft_append, wordLeft_append, ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R f _ g 1
    (fun w => (wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R U z w)) hgl,
    ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R _ f 1 g hfr
    (fun z => by rw [Matrix.one_mul, Matrix.mul_one]), hfl z, Matrix.mul_one, Matrix.one_mul]

/-- **The product over `𝒩` of two maps of bimodules commutes with the right actions.** -/
theorem liftWordProd_wordRight
    (hfr : ∀ w, f * wordRight M xfer roots conj keep positive d lxfer hpc R U w =
      wordRight M xfer roots conj keep positive d lxfer hpc R U' w * f)
    (hgl : ∀ z, g * wordLeft M xfer roots conj keep positive d lxfer hpc R V z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R V' z * g)
    (hgr : ∀ w, g * wordRight M xfer roots conj keep positive d lxfer hpc R V w =
      wordRight M xfer roots conj keep positive d lxfer hpc R V' w * g) (w : Fin k → ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R f g *
        wordRight M xfer roots conj keep positive d lxfer hpc R (U ++ V) w =
      wordRight M xfer roots conj keep positive d lxfer hpc R (U' ++ V') w *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R f g := by
  rw [wordRight_append, wordRight_append, ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R f 1 g _
    (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) hgl,
    ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R 1 f _ g hfr
    (fun z => (wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R V' z w).symm), hgr w,
    Matrix.mul_one, Matrix.one_mul]

end Actions

/-! ### The product over `𝒩` is associative -/

section Assoc

/-- **The regrouping of the coordinates of a triple concatenation**: `wordL ((U V) W) ≃ wordL (U (V W))`. -/
def wordAssoc : ∀ U V W : List (LiftObj M xfer roots conj keep positive d hpc),
    wordL M xfer roots conj keep positive d hpc ((U ++ V) ++ W) ≃ wordL M xfer roots conj keep positive d hpc (U ++ (V ++ W))
  | [], _, _ => Equiv.refl _
  | B :: U, V, W => Equiv.prodCongr (Equiv.refl B.L) (wordAssoc U V W)

/-- The regrouping read through the splittings of the concatenations. -/
theorem wordAppend_wordAssoc : ∀ (U V W : List (LiftObj M xfer roots conj keep positive d hpc))
    (x : wordL M xfer roots conj keep positive d hpc ((U ++ V) ++ W)),
    wordAppend M xfer roots conj keep positive d hpc U (V ++ W) (wordAssoc M xfer roots conj keep positive d hpc U V W x) =
      ((wordAppend M xfer roots conj keep positive d hpc U V (wordAppend M xfer roots conj keep positive d hpc (U ++ V) W x).1).1,
        (wordAppend M xfer roots conj keep positive d hpc V W).symm
          ((wordAppend M xfer roots conj keep positive d hpc U V (wordAppend M xfer roots conj keep positive d hpc (U ++ V) W x).1).2,
            (wordAppend M xfer roots conj keep positive d hpc (U ++ V) W x).2))
  | [], V, W, x => by
    simp only [wordAssoc, Equiv.refl_apply, wordAppend, Equiv.punitProd_symm_apply]
    exact congrArg (Prod.mk ()) ((wordAppend M xfer roots conj keep positive d hpc V W).symm_apply_apply x).symm
  | B :: U, V, W, ⟨z, x⟩ => by
    rw [show wordAssoc M xfer roots conj keep positive d hpc (B :: U) V W (z, x) =
      (z, wordAssoc M xfer roots conj keep positive d hpc U V W x) from rfl, wordAppend_cons_apply,
      wordAppend_wordAssoc U V W x]
    rfl

variable {U U' V V' W W' : List (LiftObj M xfer roots conj keep positive d hpc)}

/-- `(f ⊗ 1_V) ⊗ 1_W = f ⊗ 1_{V W}`, regrouped. -/
theorem liftWordProd_one_right_assoc
    (f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R f
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k V) (liftL M xfer roots conj keep positive d hpc k V) ℂ))
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k W) (liftL M xfer roots conj keep positive d hpc k W) ℂ) =
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R f
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k (V ++ W)) (liftL M xfer roots conj keep positive d hpc k (V ++ W)) ℂ)).submatrix
        (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc U' V W))
        (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc U V W)) := by
  ext ⟨a, x'⟩ ⟨b, x⟩
  rw [Matrix.submatrix_apply, Prod.map_apply, Prod.map_apply, id, id, liftWordProd_one_right_apply,
    liftWordProd_one_right_apply, liftWordProd_one_right_apply, wordAppend_wordAssoc, wordAppend_wordAssoc]
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- `(1_U ⊗ g) ⊗ 1_W = 1_U ⊗ (g ⊗ 1_W)`, regrouped. -/
theorem liftWordProd_one_mid_assoc
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ) g)
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k W) (liftL M xfer roots conj keep positive d hpc k W) ℂ) =
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ)
          (liftWordProd M xfer roots conj keep positive d lxfer hpc R g
            (1 : Matrix (liftL M xfer roots conj keep positive d hpc k W) (liftL M xfer roots conj keep positive d hpc k W) ℂ))).submatrix
        (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc U V' W))
        (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc U V W)) := by
  ext ⟨a, x'⟩ ⟨b, x⟩
  rw [Matrix.submatrix_apply, Prod.map_apply, Prod.map_apply, id, id, liftWordProd_one_right_apply,
    liftWordProd_one_left_apply, liftWordProd_one_left_apply, wordAppend_wordAssoc, wordAppend_wordAssoc]
  simp only [liftWordProd_one_right_apply, Equiv.apply_symm_apply, Finset.sum_mul, Finset.mul_sum, mul_ite,
    ite_mul, mul_one, mul_zero, zero_mul, one_mul]
  split_ifs <;> simp

/-- `1_B ⊗_𝒩` read in other coordinates of the second factor. -/
theorem liftWordProd_single_left_submatrix (B : LiftObj M xfer roots conj keep positive d hpc)
    {W₁ W₁' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (X : Matrix (liftL M xfer roots conj keep positive d hpc k W') (liftL M xfer roots conj keep positive d hpc k W) ℂ)
    (e' : wordL M xfer roots conj keep positive d hpc W₁' ≃ wordL M xfer roots conj keep positive d hpc W')
    (e : wordL M xfer roots conj keep positive d hpc W₁ ≃ wordL M xfer roots conj keep positive d hpc W) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [B]) (liftL M xfer roots conj keep positive d hpc k [B]) ℂ)
        (X.submatrix (Prod.map id e') (Prod.map id e)) =
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [B]) (liftL M xfer roots conj keep positive d hpc k [B]) ℂ) X).submatrix
        (Prod.map id (Prod.map id e')) (Prod.map id (Prod.map id e)) := by
  rw [liftWordProd_single_left, liftWordProd_single_left, passOver_submatrix, Matrix.submatrix_submatrix,
    Matrix.submatrix_submatrix]
  rfl

/-- **`1_{U V} ⊗_𝒩 h = 1_U ⊗_𝒩 (1_V ⊗_𝒩 h)`**, regrouped. -/
theorem liftWordProd_one_append_left :
    ∀ (U : List (LiftObj M xfer roots conj keep positive d hpc))
      (h : Matrix (liftL M xfer roots conj keep positive d hpc k W') (liftL M xfer roots conj keep positive d hpc k W) ℂ),
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k (U ++ V)) (liftL M xfer roots conj keep positive d hpc k (U ++ V)) ℂ) h =
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ)
          (liftWordProd M xfer roots conj keep positive d lxfer hpc R
            (1 : Matrix (liftL M xfer roots conj keep positive d hpc k V) (liftL M xfer roots conj keep positive d hpc k V) ℂ) h)).submatrix
        (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc U V W'))
        (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc U V W))
  | [], h => by
    rw [liftWordProd_nil_left]
    rfl
  | B :: U, h => by
    rw [liftWordProd_cons_left, liftWordProd_one_append_left U h,
      liftWordProd_single_left_submatrix M xfer roots conj keep positive d lxfer hpc R B _
        (wordAssoc M xfer roots conj keep positive d hpc U V W') (wordAssoc M xfer roots conj keep positive d hpc U V W),
      ← liftWordProd_cons_left]
    rfl

theorem liftWordProd_mul_one {U'' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (X : Matrix (liftL M xfer roots conj keep positive d hpc k U'') (liftL M xfer roots conj keep positive d hpc k U') ℂ)
    (Y : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (X * Y)
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k V) (liftL M xfer roots conj keep positive d hpc k V) ℂ) =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R X
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k V) (liftL M xfer roots conj keep positive d hpc k V) ℂ) *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R Y
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k V) (liftL M xfer roots conj keep positive d hpc k V) ℂ) := by
  unfold liftWordProd
  simp only [carriedPast_one, Matrix.mul_one]
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem liftWordProd_one_mul {V'' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (X : Matrix (liftL M xfer roots conj keep positive d hpc k V'') (liftL M xfer roots conj keep positive d hpc k V') ℂ)
    (Y : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ) (X * Y) =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ) X *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ) Y := by
  unfold liftWordProd
  simp only [Matrix.one_kronecker_one, Matrix.one_mul]
  rw [carriedPast_mul, Matrix.submatrix_mul_equiv]

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem submatrix_prodMap_mul {A₁ B₁ C₁ A₀ B₀ C₀ : Type} [Fintype B₁] [Fintype B₀]
    (X : Matrix (Fin k × A₀) (Fin k × B₀) ℂ) (Y : Matrix (Fin k × B₀) (Fin k × C₀) ℂ)
    (e₁ : A₁ ≃ A₀) (e₂ : B₁ ≃ B₀) (e₃ : C₁ ≃ C₀) :
    X.submatrix (Prod.map id e₁) (Prod.map id e₂) * Y.submatrix (Prod.map id e₂) (Prod.map id e₃) =
      (X * Y).submatrix (Prod.map id e₁) (Prod.map id e₃) :=
  (Matrix.submatrix_mul X Y _ _ _ (Equiv.prodCongr (Equiv.refl (Fin k)) e₂).bijective).symm

/-- `f ⊗_𝒩 g = (f ⊗ 1)(1 ⊗_𝒩 g)`. -/
theorem liftWordProd_split
    (f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ)
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R f g =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R f
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V') ℂ) *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ) g := by
  have h := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R f 1 1 g
    (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) (fun z => by rw [Matrix.one_mul, Matrix.mul_one])
  rwa [Matrix.mul_one, Matrix.one_mul] at h

/-- **The product over `𝒩` is associative**: `(f ⊗_𝒩 g) ⊗_𝒩 h = f ⊗_𝒩 (g ⊗_𝒩 h)`, regrouped. -/
theorem liftWordProd_assoc
    (f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ)
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ)
    (h : Matrix (liftL M xfer roots conj keep positive d hpc k W') (liftL M xfer roots conj keep positive d hpc k W) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (liftWordProd M xfer roots conj keep positive d lxfer hpc R f g) h =
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R f
          (liftWordProd M xfer roots conj keep positive d lxfer hpc R g h)).submatrix
        (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc U' V' W'))
        (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc U V W)) := by
  rw [liftWordProd_split M xfer roots conj keep positive d lxfer hpc R (liftWordProd M xfer roots conj keep positive d lxfer hpc R f g) h,
    liftWordProd_split M xfer roots conj keep positive d lxfer hpc R f g, liftWordProd_mul_one,
    liftWordProd_one_right_assoc, liftWordProd_one_mid_assoc, liftWordProd_one_append_left,
    submatrix_prodMap_mul, submatrix_prodMap_mul,
    liftWordProd_split M xfer roots conj keep positive d lxfer hpc R f (liftWordProd M xfer roots conj keep positive d lxfer hpc R g h),
    liftWordProd_split M xfer roots conj keep positive d lxfer hpc R g h, liftWordProd_one_mul, Matrix.mul_assoc]

end Assoc

/-! ### The hexagon: the passage of a concatenation is made factor by factor -/

section Hexagon

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- A physical operator beside the identity of `𝒩` is carried past a wire unchanged. -/
theorem passOver_one_kron_of {Y T T' : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
    [Fintype T'] [DecidableEq T'] {c : Matrix (Y × Fin k) (Fin k × Y) ℂ} (hc : cᴴ * c = 1) (g : Matrix T' T ℂ) :
    passOver c ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g) = (1 : Matrix (Fin k × Y) (Fin k × Y) ℂ) ⊗ₖ g := by
  have h1 : ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g)).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _) = (1 : Matrix (Y × Fin k) (Y × Fin k) ℂ) ⊗ₖ g := by
    ext ⟨⟨a, b⟩, t⟩ ⟨⟨a', b'⟩, t'⟩
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
  unfold passOver
  rw [h1, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hc]

/-- A lift beside the identity of `𝒩` carried past a bundle. -/
theorem liftWordProd_single_left_one_kron (B : LiftObj M xfer roots conj keep positive d hpc)
    {W W' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (X : Matrix (wordL M xfer roots conj keep positive d hpc W') (wordL M xfer roots conj keep positive d hpc W) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [B]) (liftL M xfer roots conj keep positive d hpc k [B]) ℂ)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ((1 : Matrix B.L B.L ℂ) ⊗ₖ X) := by
  rw [liftWordProd_single_left, passOver_one_kron_of (R.carrierPass_unitary _).1]
  ext ⟨a, z, w⟩ ⟨b, z', w'⟩
  by_cases hz : z = z' <;> by_cases ha : a = b <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hz]

theorem liftWordProd_one_kron_one {U U' V : List (LiftObj M xfer roots conj keep positive d hpc)}
    (X : Matrix (wordL M xfer roots conj keep positive d hpc U') (wordL M xfer roots conj keep positive d hpc U) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X)
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k V) (liftL M xfer roots conj keep positive d hpc k V) ℂ) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (X ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc V)
        (wordL M xfer roots conj keep positive d hpc V) ℂ)).submatrix (wordAppend M xfer roots conj keep positive d hpc U' V)
          (wordAppend M xfer roots conj keep positive d hpc U V) := by
  ext ⟨a, x'⟩ ⟨b, x⟩
  rw [liftWordProd_one_right_apply]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_assoc]

theorem wordAppend_pair_apply (B Z : LiftObj M xfer roots conj keep positive d hpc)
    (W : List (LiftObj M xfer roots conj keep positive d hpc))
    (x : wordL M xfer roots conj keep positive d hpc (([B] ++ [Z]) ++ W)) :
    wordAppend M xfer roots conj keep positive d hpc ([B] ++ [Z]) W x = ((x.1, x.2.1, ()), x.2.2) := rfl

theorem sum_wordL_pair {β : Type} [AddCommMonoid β] (B Z : LiftObj M xfer roots conj keep positive d hpc)
    (W : List (LiftObj M xfer roots conj keep positive d hpc))
    (f : wordL M xfer roots conj keep positive d hpc (([B] ++ [Z]) ++ W) → β) :
    ∑ x, f x = ∑ b : B.L, ∑ z : Z.L, ∑ w : wordL M xfer roots conj keep positive d hpc W, f (b, z, w) := by
  change ∑ x : B.L × (Z.L × wordL M xfer roots conj keep positive d hpc W), f x = _
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

/-- **The hexagon for one letter**: `c_{B W, Z} = (c_{B,Z} ⊗ 1_W)(1_B ⊗_𝒩 c_{W,Z})`. -/
theorem liftWordCross_cons (B Z : LiftObj M xfer roots conj keep positive d hpc)
    (W : List (LiftObj M xfer roots conj keep positive d hpc)) :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) (B :: W) [Z] =
      @id (Matrix (liftL M xfer roots conj keep positive d hpc k (Z :: B :: W))
          (liftL M xfer roots conj keep positive d hpc k (B :: Z :: W)) ℂ)
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (liftWordCross M xfer roots conj keep positive d hpc (k := k) [B] [Z])
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k W) (liftL M xfer roots conj keep positive d hpc k W) ℂ)) *
        @id (Matrix (liftL M xfer roots conj keep positive d hpc k (B :: Z :: W))
          (liftL M xfer roots conj keep positive d hpc k (B :: (W ++ [Z]))) ℂ)
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [B]) (liftL M xfer roots conj keep positive d hpc k [B]) ℂ)
          (liftWordCross M xfer roots conj keep positive d hpc (k := k) W [Z])) := by
  simp only [id]
  rw [liftWordCross_eq, liftWordCross_eq, liftWordCross_eq, liftWordProd_one_kron_one,
    liftWordProd_single_left_one_kron, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  congr 1
  ext ⟨z', b', w'⟩ ⟨b, w⟩
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, wordCross,
    bundleWordCross, Matrix.of_apply, wordAppend_cons_apply', wordAppend_nil_apply, Fintype.sum_prod_type,
    sum_wordL_cons, sum_wordL_nil, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  repeat rw [wordAppend_cons_apply']
  repeat rw [wordAppend_nil_apply]
  simp only [wordAppend_pair_apply, sum_wordL_pair]
  simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

/-- The passage of the empty word through a bundle is the identity. -/
theorem liftWordCross_nil_left (Z : LiftObj M xfer roots conj keep positive d hpc) :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) [] [Z] =
      (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) := by
  have e : (wordCross M xfer roots conj keep positive d hpc [] [Z]).submatrix
      (wordAppend M xfer roots conj keep positive d hpc [Z] []) (wordAppend M xfer roots conj keep positive d hpc [] [Z]) =
      (1 : Matrix (wordL M xfer roots conj keep positive d hpc [Z]) (wordL M xfer roots conj keep positive d hpc [Z]) ℂ) := by
    ext ⟨z, ⟨⟩⟩ ⟨z', ⟨⟩⟩
    simp only [Matrix.submatrix_apply, wordCross, Matrix.of_apply, Matrix.one_apply]
    rw [wordAppend_cons_apply', wordAppend_nil_apply, wordAppend_nil_apply]
  rw [liftWordCross_eq, e, Matrix.one_kronecker_one]

theorem submatrix_wordAssoc_single (B : LiftObj M xfer roots conj keep positive d hpc)
    (V W V' W' : List (LiftObj M xfer roots conj keep positive d hpc))
    (Y : Matrix (liftL M xfer roots conj keep positive d hpc k ([B] ++ (V' ++ W')))
      (liftL M xfer roots conj keep positive d hpc k ([B] ++ (V ++ W))) ℂ) :
    Y.submatrix (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc [B] V' W'))
      (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc [B] V W)) = Y := by
  ext ⟨a, b, x⟩ ⟨a', b', x'⟩
  rfl

theorem submatrix_wordAssoc_pair (B Z : LiftObj M xfer roots conj keep positive d hpc)
    (V W : List (LiftObj M xfer roots conj keep positive d hpc))
    (Y : Matrix (liftL M xfer roots conj keep positive d hpc k (([Z] ++ [B]) ++ (V ++ W)))
      (liftL M xfer roots conj keep positive d hpc k (([B] ++ [Z]) ++ (V ++ W))) ℂ) :
    Y.submatrix (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc ([Z] ++ [B]) V W))
      (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc ([B] ++ [Z]) V W)) = Y := by
  ext ⟨a, z, b, x⟩ ⟨a', b', z', x'⟩
  rfl

/-- **The hexagon**: the passage of a concatenation through a bundle is made factor by factor,
`c_{U V, Z} = (c_{U,Z} ⊗ 1_V)(1_U ⊗_𝒩 c_{V,Z})`, regrouped. -/
theorem liftWordCross_append (Z : LiftObj M xfer roots conj keep positive d hpc) :
    ∀ U V : List (LiftObj M xfer roots conj keep positive d hpc),
    liftWordCross M xfer roots conj keep positive d hpc (k := k) (U ++ V) [Z] =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (liftWordCross M xfer roots conj keep positive d hpc (k := k) U [Z])
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k V) (liftL M xfer roots conj keep positive d hpc k V) ℂ) *
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ)
          (liftWordCross M xfer roots conj keep positive d hpc (k := k) V [Z])).submatrix
          (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc U [Z] V))
          (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc U V [Z]))
  | [], V => by
    rw [liftWordCross_nil_left, liftWordProd_one, Matrix.one_mul, liftWordProd_nil_left]
    rfl
  | B :: U, V => by
    change liftWordCross M xfer roots conj keep positive d hpc (k := k) (B :: (U ++ V)) [Z] = _
    rw [liftWordCross_cons M xfer roots conj keep positive d lxfer hpc R B Z (U ++ V),
      liftWordCross_cons M xfer roots conj keep positive d lxfer hpc R B Z U]
    simp only [id]
    rw [liftWordCross_append Z U V,
      liftWordProd_one_mul, liftWordProd_single_left_submatrix M xfer roots conj keep positive d lxfer hpc R B _
        (wordAssoc M xfer roots conj keep positive d hpc U [Z] V) (wordAssoc M xfer roots conj keep positive d hpc U V [Z]),
      ← liftWordProd_cons_left, liftWordProd_mul_one, liftWordProd_one_right_assoc, liftWordProd_one_mid_assoc,
      submatrix_wordAssoc_pair, submatrix_wordAssoc_single]
    simp only [Matrix.mul_assoc]
    rfl

end Hexagon

/-! ### The product over `𝒩` of two maps passed by a lift is passed by it -/

section Passed

variable {U U' V V' : List (LiftObj M xfer roots conj keep positive d hpc)}
  {f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
  {g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ}

/-- **The product over `𝒩` of two maps passed by the lift of `Z` is passed by it** (Lemma 15.75, (ii); the hexagon
and the interchange law). -/
theorem liftWordProd_passed (Z : LiftObj M xfer roots conj keep positive d hpc)
    (hfr : ∀ w, f * wordRight M xfer roots conj keep positive d lxfer hpc R U w =
      wordRight M xfer roots conj keep positive d lxfer hpc R U' w * f)
    (hgl : ∀ z, g * wordLeft M xfer roots conj keep positive d lxfer hpc R V z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R V' z * g)
    (hfZ : liftWordCross M xfer roots conj keep positive d hpc U' [Z] *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R f
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) f *
        liftWordCross M xfer roots conj keep positive d hpc U [Z])
    (hgZ : liftWordCross M xfer roots conj keep positive d hpc V' [Z] *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R g
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) g *
        liftWordCross M xfer roots conj keep positive d hpc V [Z]) :
    liftWordCross M xfer roots conj keep positive d hpc (U' ++ V') [Z] *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R (liftWordProd M xfer roots conj keep positive d lxfer hpc R f g)
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ)
          (liftWordProd M xfer roots conj keep positive d lxfer hpc R f g) *
        liftWordCross M xfer roots conj keep positive d hpc (U ++ V) [Z] := by
  have one_l : ∀ (X : List (LiftObj M xfer roots conj keep positive d hpc)) z,
      (1 : Matrix (liftL M xfer roots conj keep positive d hpc k X) (liftL M xfer roots conj keep positive d hpc k X) ℂ) *
        wordLeft M xfer roots conj keep positive d lxfer hpc R X z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R X z * 1 := fun X z => by rw [Matrix.one_mul, Matrix.mul_one]
  have one_r : ∀ (X : List (LiftObj M xfer roots conj keep positive d hpc)) w,
      (1 : Matrix (liftL M xfer roots conj keep positive d hpc k X) (liftL M xfer roots conj keep positive d hpc k X) ℂ) *
        wordRight M xfer roots conj keep positive d lxfer hpc R X w =
      wordRight M xfer roots conj keep positive d lxfer hpc R X w * 1 := fun X w => by rw [Matrix.one_mul, Matrix.mul_one]
  -- the passages are maps of bimodules
  have cl := fun X z => liftWordCross_wordLeft M xfer roots conj keep positive d lxfer hpc R X [Z] z
  have cr := fun X w => liftWordCross_wordRight M xfer roots conj keep positive d lxfer hpc R X [Z] w
  -- `1_Z ⊗_𝒩 g` is left-linear and `f ⊗ 1_Z` right-linear
  have hZg : ∀ z, liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) g *
        wordLeft M xfer roots conj keep positive d lxfer hpc R ([Z] ++ V) z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R ([Z] ++ V') z *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) g :=
    liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R (one_l [Z]) (one_r [Z]) hgl
  have hfZr : ∀ w, liftWordProd M xfer roots conj keep positive d lxfer hpc R f
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) *
        wordRight M xfer roots conj keep positive d lxfer hpc R (U ++ [Z]) w =
      wordRight M xfer roots conj keep positive d lxfer hpc R (U' ++ [Z]) w *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R f
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) :=
    liftWordProd_wordRight M xfer roots conj keep positive d lxfer hpc R hfr (one_l [Z]) (one_r [Z])
  have e1 := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R f
    (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ)
    (liftWordProd M xfer roots conj keep positive d lxfer hpc R
      (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) g)
    (liftWordCross M xfer roots conj keep positive d hpc V [Z]) (one_r U) hZg
  rw [Matrix.mul_one] at e1
  have e2 := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
    (liftWordCross M xfer roots conj keep positive d hpc U' [Z])
    (liftWordProd M xfer roots conj keep positive d lxfer hpc R f
      (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ))
    (1 : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V') ℂ) g hfZr (one_l V')
  rw [Matrix.one_mul] at e2
  have e3 := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
    (liftWordProd M xfer roots conj keep positive d lxfer hpc R
      (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) f)
    (liftWordCross M xfer roots conj keep positive d hpc U [Z]) g
    (1 : Matrix (liftL M xfer roots conj keep positive d hpc k V) (liftL M xfer roots conj keep positive d hpc k V) ℂ) (cr U) hgl
  rw [Matrix.mul_one] at e3
  rw [liftWordCross_append M xfer roots conj keep positive d lxfer hpc R Z U' V', liftWordProd_assoc,
    Matrix.mul_assoc, submatrix_prodMap_mul, ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R 1 f _ _ hfr (cl V'),
    Matrix.one_mul, hgZ, e1, ← submatrix_prodMap_mul (e₂ := wordAssoc M xfer roots conj keep positive d hpc U [Z] V),
    ← liftWordProd_assoc, ← Matrix.mul_assoc, ← e2, hfZ, e3, liftWordCross_append M xfer roots conj keep positive d lxfer hpc R Z U V,
    liftWordProd_assoc M xfer roots conj keep positive d lxfer hpc R 1 f g, submatrix_wordAssoc_single, Matrix.mul_assoc]

end Passed

/-! ### The passages of words of bundles are unitary -/

section Unitary

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem unitary_mul {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {X : Matrix A B ℂ} {Y : Matrix B C ℂ} (hX : Xᴴ * X = 1 ∧ X * Xᴴ = 1) (hY : Yᴴ * Y = 1 ∧ Y * Yᴴ = 1) :
    (X * Y)ᴴ * (X * Y) = 1 ∧ (X * Y) * (X * Y)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX.1, Matrix.one_mul, hY.1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, hY.2, Matrix.one_mul, hX.2]

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem unitary_kron {A B C E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] [Fintype E] [DecidableEq E] {X : Matrix A B ℂ} {Y : Matrix C E ℂ}
    (hX : Xᴴ * X = 1 ∧ X * Xᴴ = 1) (hY : Yᴴ * Y = 1 ∧ Y * Yᴴ = 1) :
    (X ⊗ₖ Y)ᴴ * (X ⊗ₖ Y) = 1 ∧ (X ⊗ₖ Y) * (X ⊗ₖ Y)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hX.1, hY.1, hX.2, hY.2,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  exact ⟨rfl, rfl⟩

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem unitary_one {A : Type} [Fintype A] [DecidableEq A] :
    (1 : Matrix A A ℂ)ᴴ * 1 = 1 ∧ (1 : Matrix A A ℂ) * (1 : Matrix A A ℂ)ᴴ = 1 := by
  simp

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem unitary_submatrix {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A']
    [DecidableEq A'] [Fintype B'] [DecidableEq B'] {X : Matrix A B ℂ} (hX : Xᴴ * X = 1 ∧ X * Xᴴ = 1) (e : A' ≃ A)
    (e' : B' ≃ B) : (X.submatrix e e')ᴴ * X.submatrix e e' = 1 ∧ X.submatrix e e' * (X.submatrix e e')ᴴ = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hX.1, hX.2,
    Matrix.submatrix_one_equiv, Matrix.submatrix_one_equiv]
  exact ⟨rfl, rfl⟩

include lxfer in
theorem bundleWordCross_unitary (B : LiftObj M xfer roots conj keep positive d hpc) :
    ∀ V : List (LiftObj M xfer roots conj keep positive d hpc),
      (bundleWordCross M xfer roots conj keep positive d hpc B V)ᴴ * bundleWordCross M xfer roots conj keep positive d hpc B V = 1 ∧
        bundleWordCross M xfer roots conj keep positive d hpc B V * (bundleWordCross M xfer roots conj keep positive d hpc B V)ᴴ = 1
  | [] => by
    have e : bundleWordCross M xfer roots conj keep positive d hpc B [] =
        (1 : Matrix B.L B.L ℂ).submatrix (Equiv.punitProd B.L) (Equiv.prodPUnit B.L) := by
      ext ⟨⟨⟩, x⟩ ⟨y, ⟨⟩⟩
      simp [bundleWordCross, Matrix.one_apply]
    rw [e]
    exact unitary_submatrix unitary_one _ _
  | C :: V => unitary_mul
      (unitary_submatrix (unitary_kron unitary_one (bundleWordCross_unitary B V)) (Equiv.prodAssoc _ _ _) (Equiv.refl _))
      (unitary_submatrix (unitary_kron (Corner.bundleCross_unitary M xfer roots conj keep positive d B C lxfer) unitary_one)
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)

include lxfer in
theorem wordCross_unitary : ∀ U V : List (LiftObj M xfer roots conj keep positive d hpc),
    (wordCross M xfer roots conj keep positive d hpc U V)ᴴ * wordCross M xfer roots conj keep positive d hpc U V = 1 ∧
      wordCross M xfer roots conj keep positive d hpc U V * (wordCross M xfer roots conj keep positive d hpc U V)ᴴ = 1
  | [], V => by
    have e : wordCross M xfer roots conj keep positive d hpc [] V =
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc V) (wordL M xfer roots conj keep positive d hpc V) ℂ).submatrix
          (Equiv.prodPUnit _) (Equiv.punitProd _) := by
      ext ⟨x, ⟨⟩⟩ ⟨⟨⟩, y⟩
      simp [wordCross, Matrix.one_apply]
    rw [e]
    exact unitary_submatrix unitary_one _ _
  | B :: U, V => unitary_mul
      (unitary_submatrix (unitary_kron (bundleWordCross_unitary M xfer roots conj keep positive d lxfer hpc B V) unitary_one)
        (Equiv.prodAssoc _ _ _).symm (Equiv.refl _))
      (unitary_submatrix (unitary_kron unitary_one (wordCross_unitary U V)) (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))

include lxfer in
/-- **The passage of two words of lifts is unitary.** -/
theorem liftWordCross_unitary (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    (liftWordCross M xfer roots conj keep positive d hpc (k := k) U V)ᴴ * liftWordCross M xfer roots conj keep positive d hpc U V = 1 ∧
      liftWordCross M xfer roots conj keep positive d hpc (k := k) U V * (liftWordCross M xfer roots conj keep positive d hpc U V)ᴴ = 1 := by
  rw [liftWordCross_eq]
  exact unitary_kron unitary_one (unitary_submatrix (wordCross_unitary M xfer roots conj keep positive d lxfer hpc U V) _ _)

end Unitary

/-! ### The passages of words of bundles are realisable -/

section Realisable

set_option quotPrecheck false in
set_option hygiene false in
local notation "wW" => wordWC M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bW" => bundleWC M

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem submatrix_eq_coordRelabel {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] (X : Matrix A B ℂ) (e₁ : A' ≃ A) (e₂ : B' ≃ B) :
    X.submatrix e₁ e₂ = coordRelabel e₁ * X * coordRelabel e₂.symm := by
  rw [coordRelabel_mul, mul_coordRelabel, Equiv.symm_symm, Matrix.submatrix_submatrix]
  rfl

/-- **The wire of a concatenation splits into the wires of the two words.** -/
theorem wordWC_split : ∀ U V : List (LiftObj M xfer roots conj keep positive d hpc),
    (wW (U ++ V)).Realisable ((wW U).tensor (wW V))
      (coordRelabel (wordAppend M xfer roots conj keep positive d hpc U V).symm)
  | [], V => (wordWC_wire M xfer roots conj keep positive d hpc V).unitLeft
  | B :: U, V => by
    have h := ((bundleWC_wire M B).tensor (wordWC_split U V)).comp
      (WordChart.Realisable.assocL (bundleWC_wire M B) (wordWC_wire M xfer roots conj keep positive d hpc U)
        (wordWC_wire M xfer roots conj keep positive d hpc V))
    refine h.of_eq ?_
    rw [one_kron_coordRelabel, coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl

/-- **The wires of two words join into the wire of the concatenation.** -/
theorem wordWC_join : ∀ U V : List (LiftObj M xfer roots conj keep positive d hpc),
    ((wW U).tensor (wW V)).Realisable (wW (U ++ V))
      (coordRelabel (wordAppend M xfer roots conj keep positive d hpc U V))
  | [], V => (wordWC_wire M xfer roots conj keep positive d hpc V).unitLeft_symm
  | B :: U, V => by
    have h := (WordChart.Realisable.assocR (bundleWC_wire M B) (wordWC_wire M xfer roots conj keep positive d hpc U)
        (wordWC_wire M xfer roots conj keep positive d hpc V)).comp
      ((bundleWC_wire M B).tensor (wordWC_join U V))
    refine h.of_eq ?_
    rw [one_kron_coordRelabel, coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl

include lxfer in
/-- **The passage of two bundles is realisable at their normalized charts** (Lemma 15.57). -/
theorem bundleCross_realisableWC (B B' : LiftObj M xfer roots conj keep positive d hpc) :
    ((bW B).tensor (bW B')).Realisable ((bW B').tensor (bW B)) (bundleCross M xfer roots conj keep positive d B B') :=
  bundleCross_mem M B B' lxfer

include lxfer in
/-- **The passage of a bundle through a word of bundles is realisable.** -/
theorem bundleWordCross_realisableWC (B : LiftObj M xfer roots conj keep positive d hpc) :
    ∀ V : List (LiftObj M xfer roots conj keep positive d hpc),
      ((bW B).tensor (wW V)).Realisable ((wW V).tensor (bW B)) (bundleWordCross M xfer roots conj keep positive d hpc B V)
  | [] => by
    have h := (bundleWC_wire M B).unitRight_symm.comp ((WordChart.Realisable.unitLeft (bundleWC_wire M B)))
    refine h.of_eq ?_
    rw [coordRelabel_mul_coordRelabel]
    ext ⟨⟨⟩, x⟩ ⟨y, ⟨⟩⟩
    simp [bundleWordCross, coordRelabel_apply]
  | C :: V => by
    have h2 := ((WordChart.Realisable.assocL (bundleWC_wire M B) (bundleWC_wire M C)
        (wordWC_wire M xfer roots conj keep positive d hpc V)).comp
      ((bundleCross_realisableWC M xfer roots conj keep positive d lxfer hpc B C).tensor
        (wordWC_wire M xfer roots conj keep positive d hpc V))).comp
      (WordChart.Realisable.assocR (bundleWC_wire M C) (bundleWC_wire M B) (wordWC_wire M xfer roots conj keep positive d hpc V))
    have h1 := ((bundleWC_wire M C).tensor (bundleWordCross_realisableWC B V)).comp
      (WordChart.Realisable.assocL (bundleWC_wire M C) (wordWC_wire M xfer roots conj keep positive d hpc V) (bundleWC_wire M B))
    refine (h2.comp h1).of_eq ?_
    rw [bundleWordCross, submatrix_eq_coordRelabel, ← coordRelabel_mul, Equiv.symm_symm]
    simp only [Matrix.mul_assoc]

include lxfer conj keep in
/-- **The passage of a word of bundles through another is realisable.** -/
theorem wordCross_realisableWC : ∀ U V : List (LiftObj M xfer roots conj keep positive d hpc),
    ((wW U).tensor (wW V)).Realisable ((wW V).tensor (wW U)) (wordCross M xfer roots conj keep positive d hpc U V)
  | [], V => by
    have h := (wordWC_wire M xfer roots conj keep positive d hpc V).unitLeft_symm.comp
      (WordChart.Realisable.unitRight C conj keep (wordWC_wire M xfer roots conj keep positive d hpc V))
    refine h.of_eq ?_
    rw [coordRelabel_mul_coordRelabel]
    ext ⟨x, ⟨⟩⟩ ⟨⟨⟩, y⟩
    simp [wordCross, coordRelabel_apply]
  | B :: U, V => by
    have h2 := ((WordChart.Realisable.assocR (bundleWC_wire M B) (wordWC_wire M xfer roots conj keep positive d hpc U)
        (wordWC_wire M xfer roots conj keep positive d hpc V)).comp
      ((bundleWC_wire M B).tensor (wordCross_realisableWC U V))).comp
      (WordChart.Realisable.assocL (bundleWC_wire M B) (wordWC_wire M xfer roots conj keep positive d hpc V)
        (wordWC_wire M xfer roots conj keep positive d hpc U))
    have h1 := ((bundleWordCross_realisableWC M xfer roots conj keep positive d lxfer hpc B V).tensor
        (wordWC_wire M xfer roots conj keep positive d hpc U)).comp
      (WordChart.Realisable.assocR (wordWC_wire M xfer roots conj keep positive d hpc V) (bundleWC_wire M B)
        (wordWC_wire M xfer roots conj keep positive d hpc U))
    refine (h2.comp h1).of_eq ?_
    rw [wordCross, submatrix_eq_coordRelabel, ← coordRelabel_mul]
    simp only [Matrix.mul_assoc]

include lxfer conj keep in
/-- **The passage of two words, on the concatenations, is realisable.** -/
theorem wordCross_append_realisableWC (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    (wW (U ++ V)).Realisable (wW (V ++ U))
      ((wordCross M xfer roots conj keep positive d hpc U V).submatrix
        (wordAppend M xfer roots conj keep positive d hpc V U) (wordAppend M xfer roots conj keep positive d hpc U V)) := by
  refine (((wordWC_split M xfer roots conj keep positive d hpc U V).comp
    (wordCross_realisableWC M xfer roots conj keep positive d lxfer hpc U V)).comp
    (wordWC_join M xfer roots conj keep positive d hpc V U)).of_eq ?_
  rw [submatrix_eq_coordRelabel, Matrix.mul_assoc]

end Realisable

/-! ### Maps of carriers beside `𝒩` are realisable maps of lifts -/

section OneKron

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **A map of carriers commutes with the right action of the list algebra through the passages.** -/
theorem listRightThrough_one_kron_hom {V : (Fp).Carrier Y} {V' : (Fp).Carrier Y'} {f : Matrix Y' Y ℂ}
    (h : SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom V V' f) (z : Cs.frameCode.H → ℂ) :
    ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ f) * listRightThrough M xfer roots conj keep positive d lxfer hpc V z =
      listRightThrough M xfer roots conj keep positive d lxfer hpc V' z *
        ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ f) := by
  have hc : Cs.framePass V' * ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ)) * Cs.framePass V :=
    SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom.cable h Cs.frameWord
  have u : (Cs.framePass V)ᴴ * Cs.framePass V = 1 ∧ Cs.framePass V * (Cs.framePass V)ᴴ = 1 :=
    V.cable_unitary Cs.frameWord
  have u' : (Cs.framePass V')ᴴ * Cs.framePass V' = 1 ∧ Cs.framePass V' * (Cs.framePass V')ᴴ = 1 :=
    V'.cable_unitary Cs.frameWord
  have hc' : ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ f) * (Cs.framePass V)ᴴ =
      (Cs.framePass V')ᴴ * (f ⊗ₖ (1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ)) := by
    calc ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ f) * (Cs.framePass V)ᴴ
        = (Cs.framePass V')ᴴ * (Cs.framePass V' * ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ f)) *
            (Cs.framePass V)ᴴ := by
          rw [← Matrix.mul_assoc (Cs.framePass V')ᴴ, u'.1, Matrix.one_mul]
      _ = _ := by rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, u.2, Matrix.mul_one]
  have hk : (f ⊗ₖ (1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM Cs.fullMul z) =
      ((1 : Matrix Y' Y' ℂ) ⊗ₖ rightMulM Cs.fullMul z) * (f ⊗ₖ (1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  unfold listRightThrough
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc', Matrix.mul_assoc _ (f ⊗ₖ _), hk, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc, ← hc]
  simp only [Matrix.mul_assoc]

/-- **A realisable map of carriers beside the identity of `𝒩` is a realisable map of lifts.** -/
theorem liftNumberingRealisable_one_kron_hom {V : (Fp).Carrier Y} {V' : (Fp).Carrier Y'}
    {W : WordChart (FramedCyclicPresentation.localPalette D period) Y}
    {W' : WordChart (FramedCyclicPresentation.localPalette D period) Y'} {f : Matrix Y' Y ℂ}
    (h : SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom V V' f) (hf : W.Realisable W' f) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R V V' W W'
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) := by
  refine ⟨(1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ f, ?_, ?_, ⟨1, one_ne_zero, ?_⟩, fun x => ?_,
    fun z => (listRightThrough_one_kron_hom M xfer roots conj keep positive d lxfer hpc h z).symm⟩
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one]
  · rw [one_smul]
    exact (frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs).tensor hf
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]

/-- **The passage of two words of lifts is realisable.** -/
theorem wordRealisable_liftWordCross (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    WordRealisable M xfer roots conj keep positive d lxfer hpc hper R (liftWordCross M xfer roots conj keep positive d hpc U V) := by
  rw [liftWordCross_eq]
  exact Or.inr (liftNumberingRealisable_one_kron_hom M xfer roots conj keep positive d lxfer hpc hper R
    (wordCross_append_jointHom M xfer roots conj keep positive d lxfer hpc U V)
    (wordCross_append_realisableWC M xfer roots conj keep positive d lxfer hpc U V))

/-- **The inverse passage of two words of lifts is realisable.** -/
theorem wordRealisable_liftWordCross_conjTranspose (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    WordRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (liftWordCross M xfer roots conj keep positive d hpc (k := k) U V)ᴴ := by
  have hu := unitary_submatrix (wordCross_unitary M xfer roots conj keep positive d lxfer hpc U V)
    (wordAppend M xfer roots conj keep positive d hpc V U) (wordAppend M xfer roots conj keep positive d hpc U V)
  rw [liftWordCross_eq, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact Or.inr (liftNumberingRealisable_one_kron_hom M xfer roots conj keep positive d lxfer hpc hper R
    (frobHom_conjTranspose_of_unitary hu (wordCross_append_jointHom M xfer roots conj keep positive d lxfer hpc U V))
    ((wordCross_append_realisableWC M xfer roots conj keep positive d lxfer hpc U V).adjoint C conj keep))

end OneKron

/-! ### The right action of the list algebra beside a concatenation -/

section FrameRight

variable {Y Z Y₀ : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype Y₀] [DecidableEq Y₀]

/-- The vector of the right action through the passage of the frame word past `B`, at the coordinates `x`, `x₀`. -/
def frameBlockVec (B : (Fp).Carrier Z) (z : Cs.frameCode.H → ℂ) (x x₀ : Z) : Cs.frameCode.H → ℂ :=
  fun s => ∑ b, star (Cs.framePass B (x₀, b) (s, x)) * z b

/-- **The blocks of the right action of the list algebra beside a carrier are right multiplications.** -/
theorem listRightThrough_block (B : (Fp).Carrier Z) (z : Cs.frameCode.H → ℂ) (h h' : Cs.frameCode.H) (x x₀ : Z) :
    listRightThrough M xfer roots conj keep positive d lxfer hpc B z (h, x) (h', x₀) =
      rightMulM Cs.fullMul (frameBlockVec M xfer roots conj keep positive d lxfer hpc B z x x₀) h h' := by
  have u : (Cs.framePass B)ᴴ * Cs.framePass B = 1 ∧ Cs.framePass B * (Cs.framePass B)ᴴ = 1 :=
    B.cable_unitary Cs.frameWord
  have pm := fun y' v x y'' y => SymPlGH.Evaluation.Odd.Codes.passNatural_successive_apply (Cs.framePass_fullMul B) y' v x y y''
  have e := SymPlGH.Evaluation.Odd.Structure.rightActM_eq_conj Cs.fullMul (Cs.framePass B) (Cs.framePass B)ᴴ u.1
    (SymPlGH.Evaluation.Odd.Structure.inverse_productLaw Cs.fullMul (Cs.framePass B) (Cs.framePass B)ᴴ u.1 u.2 pm) z
  unfold listRightThrough
  rw [← e]
  rfl

/-- The entries of the right action of the list algebra beside a carrier. -/
theorem listRightThrough_apply (V : (Fp).Carrier Y) (z : Cs.frameCode.H → ℂ) (i a : Cs.frameCode.H) (w w₀ : Y) :
    listRightThrough M xfer roots conj keep positive d lxfer hpc V z (i, w) (a, w₀) =
      ∑ y, ∑ g, ∑ g', star (Cs.framePass V (y, g) (i, w)) * rightMulM Cs.fullMul z g g' *
        Cs.framePass V (y, g') (a, w₀) := by
  unfold listRightThrough
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm, Fintype.sum_eq_single y (fun y₁ h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    if_neg h)]
  simp only [if_true]
  rw [Finset.sum_comm]

/-- **The right action beside a tensor of carriers** is the right action beside the first carrier, at the blocks
of the right action beside the second. -/
theorem listRightThrough_tensor_apply (A : (Fp).Carrier Y) (B : (Fp).Carrier Z) (z : Cs.frameCode.H → ℂ)
    (i a : Cs.frameCode.H) (u u₀ : Y) (x x₀ : Z) :
    listRightThrough M xfer roots conj keep positive d lxfer hpc (A.tensor B) z (i, (u, x)) (a, (u₀, x₀)) =
      listRightThrough M xfer roots conj keep positive d lxfer hpc A
        (frameBlockVec M xfer roots conj keep positive d lxfer hpc B z x x₀) (i, u) (a, u₀) := by
  have hB := fun h h' => listRightThrough_block M xfer roots conj keep positive d lxfer hpc B z h h' x x₀
  have hc : Cs.framePass (A.tensor B) = successiveCarrierPassage (Cs.framePass A) (Cs.framePass B) :=
    SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.cable_tensor A B Cs.frameWord
  rw [listRightThrough_apply, listRightThrough_apply]
  simp only [← hB, listRightThrough_apply, hc, successiveCarrierPassage_apply, Fintype.sum_prod_type, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  conv_lhs => enter [2, y₂, 2, g, 2, g']; rw [Finset.sum_comm]
  conv_lhs => enter [2, y₂, 2, g]; rw [Finset.sum_comm]
  conv_lhs => enter [2, y₂]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, h, 2, y₂, 2, g]; rw [Finset.sum_comm]
  conv_lhs => enter [2, h, 2, y₂]; rw [Finset.sum_comm]
  conv_lhs => enter [2, h]; rw [Finset.sum_comm]
  first
  | (refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
     ring)
  | (conv_lhs => rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
     ring)

/-- **Carriers with the same blocks have the same passage of the frame word**, read through the identification. -/
theorem framePass_of_sameBlocks {V₀ : (Fp).Carrier Y₀} {V : (Fp).Carrier Y} {e : Y₀ ≃ Y} (h : SameBlocks V₀ V e)
    (y₀ : Y₀) (g g' : Cs.frameCode.H) (y₀' : Y₀) :
    Cs.framePass V₀ (y₀, g) (g', y₀') = Cs.framePass V (e y₀, g) (g', e y₀') := by
  have hom := frobHom_submatrix h (SameBlocks.refl V) (frobHom_one V)
  have hc : Cs.framePass V * ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ
      (1 : Matrix Y Y ℂ).submatrix (Equiv.refl Y) e) =
      ((1 : Matrix Y Y ℂ).submatrix (Equiv.refl Y) e ⊗ₖ (1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ)) *
        Cs.framePass V₀ :=
    SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom.cable hom Cs.frameWord
  have e1 := congrFun (congrFun hc (e y₀, g)) (g', y₀')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Matrix.one_apply, Equiv.refl_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, e.apply_eq_iff_eq] at e1
  exact e1.symm

/-- The right action beside carriers with the same blocks. -/
theorem listRightThrough_of_sameBlocks {V₀ : (Fp).Carrier Y₀} {V : (Fp).Carrier Y} {e : Y₀ ≃ Y}
    (h : SameBlocks V₀ V e) (z : Cs.frameCode.H → ℂ) (i a : Cs.frameCode.H) (w w₀ : Y₀) :
    listRightThrough M xfer roots conj keep positive d lxfer hpc V₀ z (i, w) (a, w₀) =
      listRightThrough M xfer roots conj keep positive d lxfer hpc V z (i, e w) (a, e w₀) := by
  rw [listRightThrough_apply, listRightThrough_apply]
  simp only [framePass_of_sameBlocks M xfer roots conj keep positive d lxfer hpc h]
  exact Fintype.sum_equiv e _ _ fun y => rfl

end FrameRight

/-! ### The tensor case: `f ⊗ 1` is realisable when `f` is -/

section TensorCase

/-- The splitting of the coordinates `P ⊗ X̲₁ ⋯` of a concatenation beside a first factor `P`. -/
def splitBeside (P : Type) (U X : List (LiftObj M xfer roots conj keep positive d hpc)) :
    P × wordL M xfer roots conj keep positive d hpc (U ++ X) ≃
      (P × wordL M xfer roots conj keep positive d hpc U) × wordL M xfer roots conj keep positive d hpc X :=
  (Equiv.prodCongr (Equiv.refl P) (wordAppend M xfer roots conj keep positive d hpc U X)).trans (Equiv.prodAssoc _ _ _).symm

variable {U U' X : List (LiftObj M xfer roots conj keep positive d hpc)}

theorem kron_one_splitBeside {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (A : Matrix P Q ℂ) :
    A ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc (U ++ X)) (wordL M xfer roots conj keep positive d hpc (U ++ X)) ℂ) =
      ((A ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U) ℂ)) ⊗ₖ
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc X) (wordL M xfer roots conj keep positive d hpc X) ℂ)).submatrix
        (splitBeside M xfer roots conj keep positive d hpc P U X) (splitBeside M xfer roots conj keep positive d hpc Q U X) := by
  ext ⟨p, w⟩ ⟨r, w'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, splitBeside, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id, Equiv.prodAssoc_symm_apply, Matrix.one_apply]
  by_cases hw : w = w'
  · subst hw; simp
  · have hne := (wordAppend M xfer roots conj keep positive d hpc U X).injective.ne hw
    rw [if_neg hw]
    by_cases h1 : (wordAppend M xfer roots conj keep positive d hpc U X w).1 =
        (wordAppend M xfer roots conj keep positive d hpc U X w').1
    · have h2 : (wordAppend M xfer roots conj keep positive d hpc U X w).2 ≠
          (wordAppend M xfer roots conj keep positive d hpc U X w').2 := fun h2 => hne (Prod.ext h1 h2)
      simp [h2]
    · simp [h1]

theorem liftWordProd_one_eq_splitBeside
    (f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R f
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k X) (liftL M xfer roots conj keep positive d hpc k X) ℂ) =
      (f ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc X) (wordL M xfer roots conj keep positive d hpc X) ℂ)).submatrix
        (splitBeside M xfer roots conj keep positive d hpc (Fin k) U' X)
        (splitBeside M xfer roots conj keep positive d hpc (Fin k) U X) := by
  unfold liftWordProd
  rw [carriedPast_one, Matrix.mul_one]
  rfl

theorem kron_one_submatrix_mul {P Q T : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Fintype T] [DecidableEq T] {U₁ U₂ U₃ : List (LiftObj M xfer roots conj keep positive d hpc)}
    (A : Matrix (P × wordL M xfer roots conj keep positive d hpc U₁) (Q × wordL M xfer roots conj keep positive d hpc U₂) ℂ)
    (B : Matrix (Q × wordL M xfer roots conj keep positive d hpc U₂) (T × wordL M xfer roots conj keep positive d hpc U₃) ℂ) :
    (A ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc X) (wordL M xfer roots conj keep positive d hpc X) ℂ)).submatrix
        (splitBeside M xfer roots conj keep positive d hpc P U₁ X) (splitBeside M xfer roots conj keep positive d hpc Q U₂ X) *
      (B ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc X) (wordL M xfer roots conj keep positive d hpc X) ℂ)).submatrix
        (splitBeside M xfer roots conj keep positive d hpc Q U₂ X) (splitBeside M xfer roots conj keep positive d hpc T U₃ X) =
      ((A * B) ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc X) (wordL M xfer roots conj keep positive d hpc X) ℂ)).submatrix
        (splitBeside M xfer roots conj keep positive d hpc P U₁ X) (splitBeside M xfer roots conj keep positive d hpc T U₃ X) := by
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **The right action of the list algebra beside a concatenation**, in blocks of the second word. -/
theorem listRightThrough_append (U X : List (LiftObj M xfer roots conj keep positive d hpc)) (z : Cs.frameCode.H → ℂ) :
    listRightThrough M xfer roots conj keep positive d lxfer hpc (liftWordCarrier M xfer roots conj keep positive d lxfer hpc (U ++ X)) z =
      (∑ x, ∑ x₀, listRightThrough M xfer roots conj keep positive d lxfer hpc (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)
          (frameBlockVec M xfer roots conj keep positive d lxfer hpc (liftWordCarrier M xfer roots conj keep positive d lxfer hpc X) z x x₀) ⊗ₖ
        Matrix.single x x₀ (1 : ℂ)).submatrix (splitBeside M xfer roots conj keep positive d hpc Cs.frameCode.H U X)
        (splitBeside M xfer roots conj keep positive d hpc Cs.frameCode.H U X) := by
  ext ⟨i, w⟩ ⟨a, w₀⟩
  rw [listRightThrough_of_sameBlocks M xfer roots conj keep positive d lxfer hpc
    (sameBlocks_wordAppend M xfer roots conj keep positive d lxfer hpc U X)]
  rcases hw : wordAppend M xfer roots conj keep positive d hpc U X w with ⟨u, x⟩
  rcases hw₀ : wordAppend M xfer roots conj keep positive d hpc U X w₀ with ⟨u₀, x₀⟩
  rw [listRightThrough_tensor_apply]
  simp only [Matrix.submatrix_apply, splitBeside, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_refl, id, hw, hw₀, Equiv.prodAssoc_symm_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Fintype.sum_eq_single x (fun x₁ h => by simp [h]), Fintype.sum_eq_single x₀ (fun x₂ h => by simp [h])]
  simp

include conj keep in
/-- **The tensor case** (Lemma 13.restriction, juxtaposition): `f ⊗ 1_X` is a realisable map of lifts when `f` is. -/
theorem wordRealisable_liftWordProd_one
    {f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
    (hf : WordRealisable M xfer roots conj keep positive d lxfer hpc hper R f) :
    WordRealisable M xfer roots conj keep positive d lxfer hpc hper R (liftWordProd M xfer roots conj keep positive d lxfer hpc R f
      (1 : Matrix (liftL M xfer roots conj keep positive d hpc k X) (liftL M xfer roots conj keep positive d hpc k X) ℂ)) := by
  rcases hf with rfl | ⟨F, hFc, hF, ⟨c, hc, hFr⟩, hFl, hFrt⟩
  · left
    rw [liftWordProd_one_eq_splitBeside, Matrix.zero_kronecker]
    rfl
  right
  refine ⟨(F ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc X) (wordL M xfer roots conj keep positive d hpc X) ℂ)).submatrix
    (splitBeside M xfer roots conj keep positive d hpc Cs.frameCode.H U' X)
    (splitBeside M xfer roots conj keep positive d hpc Cs.frameCode.H U X), ?_, ?_, ⟨c, hc, ?_⟩, fun x => ?_, fun z => ?_⟩
  · rw [kron_one_splitBeside M xfer roots conj keep positive d hpc (R.ι * R.ιᴴ),
      kron_one_splitBeside M xfer roots conj keep positive d hpc (R.ι * R.ιᴴ), kron_one_submatrix_mul,
      kron_one_submatrix_mul, hFc]
  · rw [liftWordProd_one_eq_splitBeside, kron_one_splitBeside M xfer roots conj keep positive d hpc (R.ι * R.ιᴴ),
      kron_one_submatrix_mul, hF, kron_one_splitBeside M xfer roots conj keep positive d hpc R.ι,
      kron_one_splitBeside M xfer roots conj keep positive d hpc R.ι (U := U), Matrix.conjTranspose_submatrix]
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [kron_one_submatrix_mul, kron_one_submatrix_mul]
  · have hW := frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs
    have h := ((((hW.tensor (wordWC_split M xfer roots conj keep positive d hpc U X)).comp
      (WordChart.Realisable.assocL hW (wordWC_wire M xfer roots conj keep positive d hpc U)
        (wordWC_wire M xfer roots conj keep positive d hpc X))).comp
      (hFr.tensor (wordWC_wire M xfer roots conj keep positive d hpc X))).comp
      (WordChart.Realisable.assocR hW (wordWC_wire M xfer roots conj keep positive d hpc U')
        (wordWC_wire M xfer roots conj keep positive d hpc X))).comp
      (hW.tensor (wordWC_join M xfer roots conj keep positive d hpc U' X))
    refine h.of_eq ?_
    have key : coordRelabel (splitBeside M xfer roots conj keep positive d hpc Cs.frameCode.H U' X) *
        ((c • F) ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc X) (wordL M xfer roots conj keep positive d hpc X) ℂ)) *
        coordRelabel (splitBeside M xfer roots conj keep positive d hpc Cs.frameCode.H U X).symm =
        c • (F ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc X) (wordL M xfer roots conj keep positive d hpc X) ℂ)).submatrix
          (splitBeside M xfer roots conj keep positive d hpc Cs.frameCode.H U' X)
          (splitBeside M xfer roots conj keep positive d hpc Cs.frameCode.H U X) := by
      rw [← submatrix_eq_coordRelabel, Matrix.smul_kronecker]
      rfl
    rw [← key, one_kron_coordRelabel, one_kron_coordRelabel, coordRelabel_mul_coordRelabel, ← Matrix.mul_assoc,
      coordRelabel_mul_coordRelabel, Matrix.mul_assoc]
    rfl
  · rw [kron_one_splitBeside M xfer roots conj keep positive d hpc (leftMulM Cs.fullMul x),
      kron_one_splitBeside M xfer roots conj keep positive d hpc (leftMulM Cs.fullMul x) (U := U),
      kron_one_submatrix_mul, kron_one_submatrix_mul, hFl]
  · rw [listRightThrough_append, listRightThrough_append, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hFrt]

end TensorCase

/-! ### The product over `𝒩` of two maps of the lifts is a map of the lifts -/

section Product

include conj keep in
/-- **`1_B ⊗_𝒩 h` is a map of the lifts** for a map `h` of the lifts: it is `c_{W′,B} (h ⊗ 1_B) c_{W,B}^*`, `h` being
passed by the lift of `B`. -/
theorem isWordLiftMap_liftWordProd_single_left (B : LiftObj M xfer roots conj keep positive d hpc)
    {W W' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {h : Matrix (liftL M xfer roots conj keep positive d hpc k W') (liftL M xfer roots conj keep positive d hpc k W) ℂ}
    (hh : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R h) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (liftWordProd M xfer roots conj keep positive d lxfer hpc R
      (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [B]) (liftL M xfer roots conj keep positive d hpc k [B]) ℂ) h) := by
  obtain ⟨hR, hl, hr, hp⟩ := hh
  have one_l : ∀ z, (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [B]) (liftL M xfer roots conj keep positive d hpc k [B]) ℂ) *
      wordLeft M xfer roots conj keep positive d lxfer hpc R [B] z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R [B] z * 1 := fun z => by rw [Matrix.one_mul, Matrix.mul_one]
  have one_r : ∀ w, (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [B]) (liftL M xfer roots conj keep positive d hpc k [B]) ℂ) *
      wordRight M xfer roots conj keep positive d lxfer hpc R [B] w =
      wordRight M xfer roots conj keep positive d lxfer hpc R [B] w * 1 := fun w => by rw [Matrix.one_mul, Matrix.mul_one]
  refine ⟨?_, liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R one_l one_r hl,
    liftWordProd_wordRight M xfer roots conj keep positive d lxfer hpc R one_r hl hr, fun Z => ?_⟩
  · have hc := (liftWordCross_unitary M xfer roots conj keep positive d lxfer hpc (k := k) W [B]).2
    have e : liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [B]) (liftL M xfer roots conj keep positive d hpc k [B]) ℂ) h =
        liftWordCross M xfer roots conj keep positive d hpc W' [B] *
          liftWordProd M xfer roots conj keep positive d lxfer hpc R h
            (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [B]) (liftL M xfer roots conj keep positive d hpc k [B]) ℂ) *
          (liftWordCross M xfer roots conj keep positive d hpc W [B])ᴴ := by
      rw [hp B, Matrix.mul_assoc, hc, Matrix.mul_one]
    rw [e]
    exact wordRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
      (wordRealisable_liftWordCross_conjTranspose M xfer roots conj keep positive d lxfer hpc hper R W [B])
      (wordRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
        (wordRealisable_liftWordProd_one M xfer roots conj keep positive d lxfer hpc hper R hR)
        (wordRealisable_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R W' [B]))
  · refine liftWordProd_passed M xfer roots conj keep positive d lxfer hpc R Z one_r hl ?_ (hp Z)
    rw [liftWordProd_one, liftWordProd_one, Matrix.mul_one, Matrix.one_mul]

include conj keep in
/-- **`1_U ⊗_𝒩 g` is a map of the lifts** for a map `g` of the lifts, letter by letter. -/
theorem isWordLiftMap_liftWordProd_one_left : ∀ (U : List (LiftObj M xfer roots conj keep positive d hpc))
    {V V' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ},
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (liftWordProd M xfer roots conj keep positive d lxfer hpc R
      (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ) g)
  | [], _, _, g, hg => by rw [liftWordProd_nil_left]; exact hg
  | B :: U, V, V', g, hg => by
    have h := isWordLiftMap_liftWordProd_single_left M xfer roots conj keep positive d lxfer hpc hper R B
      (isWordLiftMap_liftWordProd_one_left U hg)
    rw [liftWordProd_cons_left]
    exact h

include conj keep in
/-- **The product over `𝒩` of two maps of the lifts is a map of the lifts** (Lemma 15.75, (ii); Lemma 15.71): it is
realisable, commutes with the two actions of `𝒩`, and is passed by the lift of every object of grade zero. -/
theorem isWordLiftMap_liftWordProd {U U' V V' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
    {g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ}
    (hf : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R f)
    (hg : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (liftWordProd M xfer roots conj keep positive d lxfer hpc R f g) := by
  obtain ⟨hfR, hfl, hfr, hfp⟩ := hf
  obtain ⟨hgR, hgl, hgr, hgp⟩ := hg
  refine ⟨?_, liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R hfl hfr hgl,
    liftWordProd_wordRight M xfer roots conj keep positive d lxfer hpc R hfr hgl hgr,
    fun Z => liftWordProd_passed M xfer roots conj keep positive d lxfer hpc R Z hfr hgl (hfp Z) (hgp Z)⟩
  rw [liftWordProd_split]
  exact wordRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
    (isWordLiftMap_liftWordProd_one_left M xfer roots conj keep positive d lxfer hpc hper R U ⟨hgR, hgl, hgr, hgp⟩).1
    (wordRealisable_liftWordProd_one M xfer roots conj keep positive d lxfer hpc hper R hfR)

end Product

/-! ### The calculus of the lifts at a cut is closed under the product over `𝒩` -/

section CutProduct

variable {U U' V V' : List (LiftObj M xfer roots conj keep positive d hpc)}

theorem liftWordProd_add_left
    (f f' : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ)
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (f + f') g =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R f g +
        liftWordProd M xfer roots conj keep positive d lxfer hpc R f' g := by
  unfold liftWordProd
  rw [Matrix.add_kronecker, Matrix.add_mul]
  rfl

theorem liftWordProd_add_right
    (f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ)
    (g g' : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R f (g + g') =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R f g +
        liftWordProd M xfer roots conj keep positive d lxfer hpc R f g' := by
  unfold liftWordProd
  rw [carriedPast_add, Matrix.mul_add]
  rfl

theorem liftWordProd_smul_left (c : ℂ)
    (f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ)
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (c • f) g =
      c • liftWordProd M xfer roots conj keep positive d lxfer hpc R f g := by
  unfold liftWordProd
  rw [Matrix.smul_kronecker, Matrix.smul_mul]
  rfl

theorem liftWordProd_smul_right (c : ℂ)
    (f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ)
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R f (c • g) =
      c • liftWordProd M xfer roots conj keep positive d lxfer hpc R f g := by
  unfold liftWordProd
  have e : carriedPast M xfer roots conj keep positive d lxfer hpc R
      (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U) (c • g) =
      c • carriedPast M xfer roots conj keep positive d lxfer hpc R
        (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U) g := by
    unfold carriedPast
    rw [Matrix.kronecker_smul]
    rw [show ∀ A : Matrix _ _ ℂ, (c • A).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      c • A.submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) from fun _ => rfl, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [e, Matrix.mul_smul]
  rfl

theorem liftWordProd_zero_left
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
      (0 : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ) g = 0 := by
  have h := liftWordProd_smul_left M xfer roots conj keep positive d lxfer hpc R 0
    (0 : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ) g
  rwa [zero_smul, zero_smul] at h

theorem liftWordProd_zero_right
    (f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R f
      (0 : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ) = 0 := by
  have h := liftWordProd_smul_right M xfer roots conj keep positive d lxfer hpc R 0 f
    (0 : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ)
  rwa [zero_smul, zero_smul] at h

/-- **The cut of a product over `𝒩`**: for a central idempotent `e` whose two actions agree on the lifts of every
word, `(L_e g) ⊗_𝒩 (L_e g′) = L_e (g ⊗_𝒩 g′)` for maps `g` commuting with the right action. -/
theorem liftWordProd_cut {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    {g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
    {g' : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ}
    (hgr : ∀ w, g * wordRight M xfer roots conj keep positive d lxfer hpc R U w =
      wordRight M xfer roots conj keep positive d lxfer hpc R U' w * g) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (wordLeft M xfer roots conj keep positive d lxfer hpc R U' e * g)
        (wordLeft M xfer roots conj keep positive d lxfer hpc R V' e * g') =
      wordLeft M xfer roots conj keep positive d lxfer hpc R (U' ++ V') e *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R g g' := by
  have hLl : ∀ z, wordLeft M xfer roots conj keep positive d lxfer hpc R V' e *
      wordLeft M xfer roots conj keep positive d lxfer hpc R V' z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R V' z * wordLeft M xfer roots conj keep positive d lxfer hpc R V' e := by
    intro z
    unfold wordLeft
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R),
      ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), regAlgProd_comm_of_central hc]
  rw [liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R _ g _ g' hgr hLl, liftWordProd_split,
    ← wordLeft_append, ← hC V', ← wordRight_append, hC (U' ++ V'),
    wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he]

include conj keep in
/-- **The maps of the calculus at a cut are closed under the product over `𝒩`** (Lemma 15.75, (ii)), for a central
idempotent `e` whose two actions agree on the lifts of every word (`e ∈ 𝒞`). -/
theorem cutLiftCalc_prod_mem {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e)
    (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    {h : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
    {h' : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ}
    (hh : h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U U')
    (hh' : h' ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps V V') :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R h h' ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (U ++ V) (U' ++ V') := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    induction hh' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g', hg', rfl⟩ := hy
      exact Submodule.subset_span ⟨_, isWordLiftMap_liftWordProd M xfer roots conj keep positive d lxfer hpc hper R hg hg',
        liftWordProd_cut M xfer roots conj keep positive d lxfer hpc R he hc hC hg.2.2.1⟩
    | zero => rw [liftWordProd_zero_right]; exact Submodule.zero_mem _
    | add y y' _ _ hy hy' => rw [liftWordProd_add_right]; exact Submodule.add_mem _ hy hy'
    | smul c y _ hy => rw [liftWordProd_smul_right]; exact Submodule.smul_mem _ c hy
  | zero => rw [liftWordProd_zero_left]; exact Submodule.zero_mem _
  | add x x' _ _ hx hx' => rw [liftWordProd_add_left]; exact Submodule.add_mem _ hx hx'
  | smul c x _ hx => rw [liftWordProd_smul_left]; exact Submodule.smul_mem _ c hx

end CutProduct

end SymPlGH.Paper.Section15Steps
