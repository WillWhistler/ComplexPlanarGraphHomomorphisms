module

public import SymPlGH.Paper.Section15PiecesT3_1572InsSlices

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the unit on the tail of a string

For a string `A B` of pieces and the unit `u` of `𝖠₀` on the letters of `B`:

* `stringSlices_tailUnit`: the slices of a word of `A` followed by the unit word of `B` are those of the word of `A`,
  beside the identity of the doubled wires of `B`;
* `passedSlice_tail`: an operator of the doubled wires of `A`, beside the identity of those of `B`, is passed by `𝒩`
  through the string `A B` as through `A`;
* `stringChartU_tailUnit`: the uncut action of `z ⊗ u` on `𝒩 ⊗ (Vᵛ V)^(A B)` is that of `z` beside the identity.

Paper: Lemma 15.76, the proof; Lemma 15.75, *the algebra of a string*.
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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SC" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PBw" => passBlockDW M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => stringNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "σw" => wsplit M xfer roots conj keep positive d hpc

/-! ### Operators beside the identity of a tail -/

/-- The block of an operator of `(Vᵛ V)^(n+1)` at a pair of coordinates of the first doubled wire. -/
def matrixBlock (n : ℕ) (S : Matrix ((Tn) (n + 1)) ((Tn) (n + 1)) ℂ) (p : DW × DW) : Matrix ((Tn) n) ((Tn) n) ℂ :=
  Matrix.of fun r s => S ((strAppendEquiv [false, true] (doubledWord n)).symm (p.1, r))
    ((strAppendEquiv [false, true] (doubledWord n)).symm (p.2, s))

/-- The matrix unit of a pair of coordinates of the doubled wire (the first argument is a dummy index). -/
def blockUnit (_ p : DW × DW) : Matrix DW DW ℂ := Matrix.single p.1 p.2 1

/-- An operator of `(Vᵛ V)^(n+1)` in blocks over the first doubled wire. -/
theorem matrix_blocks (n : ℕ) (h : DW × DW) (S : Matrix ((Tn) (n + 1)) ((Tn) (n + 1)) ℂ) :
    S = (∑ p : DW × DW, blockUnit h p ⊗ₖ matrixBlock n S p).submatrix
      (strAppendEquiv [false, true] (doubledWord n)) (strAppendEquiv [false, true] (doubledWord n)) := by
  ext a b
  rw [Matrix.submatrix_apply, Matrix.sum_apply,
    Finset.sum_eq_single ((strAppendEquiv [false, true] (doubledWord n) a).1,
      (strAppendEquiv [false, true] (doubledWord n) b).1)]
  · simp only [Matrix.kroneckerMap_apply, blockUnit, Matrix.single_apply, matrixBlock, Matrix.of_apply, and_self, ite_true, one_mul,
      Prod.mk.eta, Equiv.symm_apply_apply]
  · intro x _ hx
    simp only [Matrix.kroneckerMap_apply, blockUnit, Matrix.single_apply]
    rw [ite_eq_right_iff.mpr, zero_mul]
    rintro ⟨h1, h2⟩
    exact absurd (Prod.ext h1 h2) hx
  · simp

/-- An operator of the doubled wires of an empty string is a scalar. -/
theorem matrix_unit_eq (S : Matrix ((Tn) 0) ((Tn) 0) ℂ) : S = S () () • (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ) := by
  ext a b
  cases a; cases b
  simp

/-- `afterWord` of operators beside an identity. -/
theorem afterWord_kron_one {Y W T₀ T₀' Bt : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype T₀]
    [DecidableEq T₀] [Fintype T₀'] [DecidableEq T₀'] [Fintype Bt] [DecidableEq Bt]
    (c : Matrix (Y × Fin k) (Fin k × Y) ℂ) (PB : W → W → Matrix Y Y ℂ) (h : W)
    (K : W → Matrix (Fin k × T₀') (Fin k × T₀) ℂ) :
    afterWord c PB h (fun w => (K w ⊗ₖ (1 : Matrix Bt Bt ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm) =
      (afterWord c PB h K ⊗ₖ (1 : Matrix Bt Bt ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm := by
  ext ⟨⟨a, y⟩, t', b'⟩ ⟨⟨a', y'⟩, t, b⟩
  simp only [afterWord_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- An operator beside the identity of a tail, regrouped over the first doubled wire. -/
theorem kron_tail_cons {ι : Type} (y : ι) (A B : List ι) (P : Matrix DW DW ℂ)
    (S : Matrix ((Tn) A.length) ((Tn) A.length) ℂ) :
    ((P ⊗ₖ S).submatrix (strAppendEquiv [false, true] (doubledWord A.length))
        (strAppendEquiv [false, true] (doubledWord A.length)) ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix
        (dwSplit (y :: A) B) (dwSplit (y :: A) B) =
      (P ⊗ₖ (S ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix (dwSplit A B) (dwSplit A B)).submatrix
        (strAppendEquiv [false, true] (doubledWord (A ++ B).length))
        (strAppendEquiv [false, true] (doubledWord (A ++ B).length)) := by
  ext ⟨u, v, r⟩ ⟨u', v', r'⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  exact mul_assoc _ _ _

/-- **An operator of the doubled wires of `A` beside the identity of those of `B` is passed by `𝒩` through the
string `A B` as through `A`.** -/
theorem passedSlice_tail {ι : Type} (B : List ι) : ∀ (A : List ι) (S : Matrix ((Tn) A.length) ((Tn) A.length) ℂ),
    passedSlice (SP (A ++ B).length) ((S ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix
        (dwSplit A B) (dwSplit A B)) =
      (passedSlice (SP A.length) S ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix
        (numSplit A B) (numSplit A B)
  | [], S => by
    have h1 : (S ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix (dwSplit ([] : List ι) B)
        (dwSplit ([] : List ι) B) = S () () • (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ) := by
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      rfl
    have h2 : ((S () () • (1 : Matrix (Fin k × (Tn) 0) (Fin k × (Tn) 0) ℂ)) ⊗ₖ
        (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix (numSplit ([] : List ι) B)
        (numSplit ([] : List ι) B) = S () () • (1 : Matrix (Fin k × (Tn) B.length) (Fin k × (Tn) B.length) ℂ) := by
      rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
    change passedSlice (SP B.length) _ = _
    rw [h1, map_smul, passedSlice_one]
    conv_rhs => rw [matrix_unit_eq S, map_smul, passedSlice_one]
    exact h2.symm
  | y :: A, S => by
    have hS : S = (∑ p : DW × DW, blockUnit (((⟨0, positive⟩, (⟨0, positive⟩, ())) : DW), ((⟨0, positive⟩, (⟨0, positive⟩, ())) : DW)) p ⊗ₖ matrixBlock A.length S p).submatrix
        (strAppendEquiv [false, true] (doubledWord A.length)) (strAppendEquiv [false, true] (doubledWord A.length)) :=
      matrix_blocks A.length (((⟨0, positive⟩, (⟨0, positive⟩, ())) : DW), ((⟨0, positive⟩, (⟨0, positive⟩, ())) : DW)) S
    have hL : (S ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix (dwSplit (y :: A) B) (dwSplit (y :: A) B) =
        (∑ p : DW × DW, blockUnit (((⟨0, positive⟩, (⟨0, positive⟩, ())) : DW), ((⟨0, positive⟩, (⟨0, positive⟩, ())) : DW)) p ⊗ₖ
          (matrixBlock A.length S p ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix (dwSplit A B) (dwSplit A B)).submatrix
          (strAppendEquiv [false, true] (doubledWord (A ++ B).length))
          (strAppendEquiv [false, true] (doubledWord (A ++ B).length)) := by
      conv_lhs => rw [hS]
      rw [gap_submatrix_sum, gap_finsum_kron, gap_submatrix_sum, gap_submatrix_sum]
      exact Finset.sum_congr rfl fun p _ => kron_tail_cons y A B _ _
    have hR : passedSlice (SP (A.length + 1)) S =
        (afterWord (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
          blockUnit (((⟨0, positive⟩, (⟨0, positive⟩, ())) : DW), ((⟨0, positive⟩, (⟨0, positive⟩, ())) : DW)) (fun p => passedSlice (SP A.length) (matrixBlock A.length S p))).submatrix
          (doubledSplit A.length) (doubledSplit A.length) := by
      refine (congrArg (passedSlice (SP (A.length + 1))) hS).trans ?_
      exact passedSlice_succ_sum M xfer roots conj keep positive d lxfer hpc R A.length
        blockUnit (((⟨0, positive⟩, (⟨0, positive⟩, ())) : DW), ((⟨0, positive⟩, (⟨0, positive⟩, ())) : DW)) (matrixBlock A.length S)
    change passedSlice (SP ((A ++ B).length + 1)) _ = (passedSlice (SP (A.length + 1)) S ⊗ₖ _).submatrix _ _
    rw [hL]
    refine (passedSlice_succ_sum M xfer roots conj keep positive d lxfer hpc R (A ++ B).length
      blockUnit (((⟨0, positive⟩, (⟨0, positive⟩, ())) : DW), ((⟨0, positive⟩, (⟨0, positive⟩, ())) : DW))
      (fun p => (matrixBlock A.length S p ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix (dwSplit A B) (dwSplit A B))).trans ?_
    rw [hR]
    have e1 : (fun p => passedSlice (SP (A ++ B).length) ((matrixBlock A.length S p ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix
        (dwSplit A B) (dwSplit A B))) = fun p =>
        ((passedSlice (SP A.length) (matrixBlock A.length S p) ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix (Prod.map id (dwSplit A B))
          (Prod.map id (dwSplit A B)) := by
      funext p
      rw [passedSlice_tail B A (matrixBlock A.length S p)]
      rfl
    rw [e1, afterWord_submatrix, afterWord_kron_one]
    ext ⟨i, u, v, r⟩ ⟨i', u', v', r'⟩
    rfl


theorem wsplit_symm_zcons {ι : Type} (y : ι) (A B : List ι) (l : (Z₀).L) (a : WL (zw A.length))
    (b : WL (zw B.length)) :
    (σw (y :: A) B).symm (zcons M xfer roots conj keep positive d hpc A.length (l, a), b) =
      zcons M xfer roots conj keep positive d hpc (A ++ B).length (l, (σw A B).symm (a, b)) := rfl

theorem stringSlices_zero (w : WL (zw 0)) : Sl 0 w = 1 := rfl

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)

variable (hB : ∑ l, u l • B₀ l = 1)

include hu in
/-- The slices of a word with a first letter, the tail weighted by the unit. -/
theorem consSlice_tailUnit {ι : Type} (A B : List ι) (l : (Z₀).L) (a : WL (zw A.length)) :
    ∑ b, stringUnitVec M xfer roots conj keep positive d hpc u B.length b •
        consSlice M xfer roots conj keep positive d hpc (A ++ B).length l ((σw A B).symm (a, b)) =
      ∑ x, (B₀ l * PBw (zw A.length) a x) ⊗ₖ
        ∑ b, stringUnitVec M xfer roots conj keep positive d hpc u B.length b • Sl (A ++ B).length ((σw A B).symm (x, b)) := by
  have e1 : ∀ b, consSlice M xfer roots conj keep positive d hpc (A ++ B).length l ((σw A B).symm (a, b)) =
      ∑ x, ∑ y, (B₀ l * (PBw (zw A.length) a x * PBw (zw B.length) b y)) ⊗ₖ
        Sl (A ++ B).length ((σw A B).symm (x, y)) := by
    intro b
    unfold consSlice
    rw [← (σw A B).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [passBlockDW_wsplit]
  simp only [e1, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, gap_kron_finsum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.kronecker_smul]
  have e2 : ∑ b, stringUnitVec M xfer roots conj keep positive d hpc u B.length b •
      ((B₀ l * (PBw (zw A.length) a x * PBw (zw B.length) b y)) ⊗ₖ Sl (A ++ B).length ((σw A B).symm (x, y))) =
      (B₀ l * PBw (zw A.length) a x * ∑ b, stringUnitVec M xfer roots conj keep positive d hpc u B.length b •
        PBw (zw B.length) b y) ⊗ₖ Sl (A ++ B).length ((σw A B).symm (x, y)) := by
    rw [Finset.mul_sum, gap_finsum_kron]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_kronecker, Matrix.mul_assoc]
  rw [e2, passBlockDW_unitWord M xfer roots conj keep positive d hpc hu, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_kronecker]

include hu hB in
/-- **The slices of a word of `A` followed by the unit word of `B`** are those of the word of `A`, beside the
identity of the doubled wires of `B`. -/
theorem stringSlices_tailUnit {ι : Type} (B : List ι) : ∀ (A : List ι) (a : WL (zw A.length)),
    ∑ b, stringUnitVec M xfer roots conj keep positive d hpc u B.length b • Sl (A ++ B).length ((σw A B).symm (a, b)) =
      (Sl A.length a ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix (dwSplit A B) (dwSplit A B)
  | [], a => by
    change ∑ b, stringUnitVec M xfer roots conj keep positive d hpc u B.length b • Sl B.length b = _
    rw [stringSlices_unitWord M xfer roots conj keep positive d hpc hu hB,
      show Sl ([] : List ι).length a = 1 from rfl, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  | y :: A, a => by
    obtain ⟨⟨l, a'⟩, rfl⟩ := (zcons M xfer roots conj keep positive d hpc A.length).surjective a
    have e1 : ∀ b, stringUnitVec M xfer roots conj keep positive d hpc u B.length b •
        Sl ((y :: A) ++ B).length ((σw (y :: A) B).symm (zcons M xfer roots conj keep positive d hpc A.length (l, a'), b)) =
        (stringUnitVec M xfer roots conj keep positive d hpc u B.length b •
          consSlice M xfer roots conj keep positive d hpc (A ++ B).length l ((σw A B).symm (a', b))).submatrix
          (strAppendEquiv [false, true] (doubledWord (A ++ B).length))
          (strAppendEquiv [false, true] (doubledWord (A ++ B).length)) := by
      intro b
      rw [wsplit_symm_zcons]
      rfl
    rw [Finset.sum_congr rfl fun b _ => e1 b, ← gap_submatrix_sum,
      consSlice_tailUnit M xfer roots conj keep positive d hpc hu A B l a']
    simp only [stringSlices_tailUnit B A]
    change _ = ((consSlice M xfer roots conj keep positive d hpc A.length l a').submatrix
      (strAppendEquiv [false, true] (doubledWord A.length)) (strAppendEquiv [false, true] (doubledWord A.length)) ⊗ₖ
        (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix (dwSplit (y :: A) B) (dwSplit (y :: A) B)
    unfold consSlice
    rw [gap_submatrix_sum]
    conv_rhs => rw [gap_submatrix_sum, gap_finsum_kron, gap_submatrix_sum]
    exact Finset.sum_congr rfl fun x _ => (kron_tail_cons y A B _ _).symm


/-- **A vector of the lift of the word of `A` with the unit on the letters of `B`.** -/
def tailUnitVec {ι : Type} (u : (Z₀).L → ℂ) (A B : List ι) (z : LL k (zw A.length) → ℂ) : LL k (zw (A ++ B).length) → ℂ :=
  fun p => z (p.1, (σw A B p.2).1) * stringUnitVec M xfer roots conj keep positive d hpc u B.length (σw A B p.2).2

include hu hB in
/-- **The uncut action of `z ⊗ u` on `𝒩 ⊗ (Vᵛ V)^(A B)`**, the unit `u` of `𝖠₀` on the letters of `B`, is the uncut
action of `z` on `𝒩 ⊗ (Vᵛ V)^A` beside the identity of the doubled wires of `B`. -/
theorem stringChartU_tailUnit {ι : Type} (A B : List ι) (z : LL k (zw A.length) → ℂ) :
    UC (A ++ B).length (tailUnitVec M xfer roots conj keep positive d hpc u A B z) =
      (UC A.length z ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix (numSplit A B) (numSplit A B) := by
  rw [stringChartU_expand, stringChartU_expand]
  have e1 : ∀ i, ∑ h, tailUnitVec M xfer roots conj keep positive d hpc u A B z (i, h) •
      ((leftMulR (frobRegAlg R) (Pi.single i 1) ⊗ₖ (1 : Matrix ((Tn) (A ++ B).length) ((Tn) (A ++ B).length) ℂ)) *
        passedSlice (SP (A ++ B).length) (Sl (A ++ B).length h)) =
      ∑ a, z (i, a) • (((leftMulR (frobRegAlg R) (Pi.single i 1) ⊗ₖ (1 : Matrix ((Tn) A.length) ((Tn) A.length) ℂ)) *
        passedSlice (SP A.length) (Sl A.length a)) ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix
          (numSplit A B) (numSplit A B) := by
    intro i
    rw [← (σw A B).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e2 : ∀ b, tailUnitVec M xfer roots conj keep positive d hpc u A B z (i, (σw A B).symm (a, b)) =
        z (i, a) * stringUnitVec M xfer roots conj keep positive d hpc u B.length b := by
      intro b
      simp only [tailUnitVec, Equiv.apply_symm_apply]
    simp only [e2, mul_smul, ← Finset.smul_sum, ← Matrix.mul_smul, ← Finset.mul_sum, ← map_smul, ← map_sum]
    rw [stringSlices_tailUnit M xfer roots conj keep positive d hpc hu hB B A a, map_smul, Matrix.mul_smul,
      passedSlice_tail,
      kron_one_numSplit A B, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [e1]
  rw [gap_finsum_kron, gap_submatrix_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gap_finsum_kron, gap_submatrix_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_kronecker]
  rfl

end SymPlGH.Paper.Section15Steps
