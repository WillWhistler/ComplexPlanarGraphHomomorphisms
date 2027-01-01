module

public import SymPlGH.Paper.Section15PiecesT3_1572GapBase

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the slices of a word split in parts

* `wsplit`: the coordinates of the word of `A ++ B` as those of the words of `A` and `B`;
* `passBlockDW_wsplit`: the passage of the word of `A ++ B` through a doubled wire is the product of the passages;
* `stringSlices_unitWord`: the slices of the unit word sum to the identity.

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

/-! ### The coordinates of the word of a concatenation of strings -/

/-- **The coordinates of the word of `A ++ B`** as those of the words of `A` and of `B`. -/
def wsplit {ι : Type} : (A B : List ι) → WL (zw (A ++ B).length) ≃ WL (zw A.length) × WL (zw B.length)
  | [], _ => (Equiv.punitProd _).symm
  | _ :: A, B => (Equiv.prodCongr (Equiv.refl _) (wsplit A B)).trans (Equiv.prodAssoc _ _ _).symm

theorem wsplit_symm_cons {ι : Type} (y : ι) (A B : List ι) (l : (Z₀).L) (a : WL (zw A.length))
    (b : WL (zw B.length)) :
    ((wsplit M xfer roots conj keep positive d hpc (y :: A) B).symm ((l, a), b) : WL (zw ((y :: A) ++ B).length)) =
      ((l, (wsplit M xfer roots conj keep positive d hpc A B).symm (a, b)) : (Z₀).L × WL (zw (A ++ B).length)) := rfl

theorem wsplit_symm_nil {ι : Type} (B : List ι) (b : WL (zw B.length)) :
    (wsplit M xfer roots conj keep positive d hpc ([] : List ι) B).symm ((), b) = b := rfl

/-- **The unit of `𝖠₀` on the word of a concatenation** is the product of the units on the two words. -/
theorem stringUnitVec_wsplit {ι : Type} (u : (Z₀).L → ℂ) (B : List ι) : ∀ (A : List ι) (a : WL (zw A.length))
    (b : WL (zw B.length)),
    stringUnitVec M xfer roots conj keep positive d hpc u (A ++ B).length
        ((wsplit M xfer roots conj keep positive d hpc A B).symm (a, b)) =
      stringUnitVec M xfer roots conj keep positive d hpc u A.length a *
        stringUnitVec M xfer roots conj keep positive d hpc u B.length b
  | [], a, b => by
    change stringUnitVec M xfer roots conj keep positive d hpc u B.length b = 1 * _
    rw [one_mul]
  | y :: A, ⟨l, a⟩, b => by
    rw [wsplit_symm_cons]
    change u l * stringUnitVec M xfer roots conj keep positive d hpc u (A ++ B).length
        ((wsplit M xfer roots conj keep positive d hpc A B).symm (a, b)) =
      (u l * stringUnitVec M xfer roots conj keep positive d hpc u A.length a) * _
    rw [stringUnitVec_wsplit u B A a b, mul_assoc]

/-! ### The passage of the word of a concatenation through a doubled wire -/

/-- The coordinates of the word of `n + 1` bundles as those of the first letter and of the rest. -/
def zcons (n : ℕ) : (Z₀).L × WL (zw n) ≃ WL (zw (n + 1)) := Equiv.refl _

/-- The passage of the empty word through the doubled wire is the identity. -/
theorem passBlockDW_nil (w w' : WL (zw 0)) : PBw (zw 0) w w' = 1 := by
  ext y y'
  simp [passBlockDW, liftWordPassDW, Matrix.one_apply]

/-- The block of one bundle passing the doubled wire. -/
def bundleBlock (l l' : (Z₀).L) : Matrix DW DW ℂ :=
  PBw (zw 1) (zcons M xfer roots conj keep positive d hpc 0 (l, ())) (zcons M xfer roots conj keep positive d hpc 0 (l', ()))

theorem bundleBlock_eq (l l' : (Z₀).L) : bundleBlock M xfer roots conj keep positive d hpc l l' =
    PBw (zw 1) (zcons M xfer roots conj keep positive d hpc 0 (l, ())) (zcons M xfer roots conj keep positive d hpc 0 (l', ())) :=
  rfl

/-- The coordinates of the empty word are a point. -/
instance wordL_zw0_unique : Unique (WL (zw 0)) := inferInstanceAs (Unique Unit)

theorem passBlockDW_succ_apply (n : ℕ) (l l' : (Z₀).L) (w w' : WL (zw n)) (y y' : DW) :
    PBw (zw (n + 1)) (zcons M xfer roots conj keep positive d hpc n (l, w))
        (zcons M xfer roots conj keep positive d hpc n (l', w')) y y' =
      ∑ y'', bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l') (l, y'') *
        PBw (zw n) w w' y'' y' :=
  passBlockDW_cons M xfer roots conj keep positive d hpc (Z₀) (zw n) l l' w w' y y'

theorem bundleBlock_apply (l l' : (Z₀).L) (y y'' : DW) :
    bundleBlock M xfer roots conj keep positive d hpc l l' y y'' =
      bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l') (l, y'') := by
  rw [bundleBlock_eq, passBlockDW_succ_apply, passBlockDW_nil]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The blocks of the passage of a word with a first letter** are the product of the block of the letter and those
of the rest. -/
theorem passBlockDW_succ (n : ℕ) (l l' : (Z₀).L) (w w' : WL (zw n)) :
    PBw (zw (n + 1)) (zcons M xfer roots conj keep positive d hpc n (l, w))
        (zcons M xfer roots conj keep positive d hpc n (l', w')) =
      bundleBlock M xfer roots conj keep positive d hpc l l' * PBw (zw n) w w' := by
  ext y y'
  rw [Matrix.mul_apply, passBlockDW_succ_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [bundleBlock_apply]

/-- **The blocks of the passage of the word of `A ++ B`** are the products of the blocks of the two words. -/
theorem passBlockDW_wsplit {ι : Type} (B : List ι) : ∀ (A : List ι) (a a' : WL (zw A.length))
    (b b' : WL (zw B.length)),
    PBw (zw (A ++ B).length) ((wsplit M xfer roots conj keep positive d hpc A B).symm (a, b))
        ((wsplit M xfer roots conj keep positive d hpc A B).symm (a', b')) =
      PBw (zw A.length) a a' * PBw (zw B.length) b b'
  | [], a, a', b, b' => by
    change PBw (zw B.length) b b' = PBw (zw 0) a a' * PBw (zw B.length) b b'
    rw [passBlockDW_nil, Matrix.one_mul]
  | y :: A, ⟨l, a⟩, ⟨l', a'⟩, b, b' => by
    have h1 := passBlockDW_succ M xfer roots conj keep positive d hpc (A ++ B).length l l'
      ((wsplit M xfer roots conj keep positive d hpc A B).symm (a, b))
      ((wsplit M xfer roots conj keep positive d hpc A B).symm (a', b'))
    have h2 := passBlockDW_succ M xfer roots conj keep positive d hpc A.length l l' a a'
    rw [passBlockDW_wsplit B A a a' b b'] at h1
    exact h1.trans (by rw [← Matrix.mul_assoc, ← h2]; rfl)

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)

variable (hB : ∑ l, u l • B₀ l = 1)

include hu in
/-- **The unit of `𝖠₀` passes the doubled wire**, as matrices of blocks. -/
theorem bundleBlock_unit (l' : (Z₀).L) :
    ∑ l, u l • bundleBlock M xfer roots conj keep positive d hpc l l' = u l' • (1 : Matrix DW DW ℂ) := by
  ext y y''
  have e : ∀ l, (u l • bundleBlock M xfer roots conj keep positive d hpc l l') y y'' =
      u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l') (l, y'') := by
    intro l
    rw [Matrix.smul_apply, bundleBlock_apply, smul_eq_mul]
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun l _ => e l, hu y y'' l', Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp

theorem stringUnitVec_succ (n : ℕ) (l : (Z₀).L) (w : WL (zw n)) :
    stringUnitVec M xfer roots conj keep positive d hpc u (n + 1) (zcons M xfer roots conj keep positive d hpc n (l, w)) =
      u l * stringUnitVec M xfer roots conj keep positive d hpc u n w := rfl

theorem stringUnitVec_zero (w : WL (zw 0)) : stringUnitVec M xfer roots conj keep positive d hpc u 0 w = 1 := rfl

include hu in
/-- **The unit word passes the doubled wire**: the blocks of the passage, weighted by the unit, are the identity. -/
theorem passBlockDW_unitWord : ∀ (n : ℕ) (w' : WL (zw n)),
    ∑ w, stringUnitVec M xfer roots conj keep positive d hpc u n w • PBw (zw n) w w' =
      stringUnitVec M xfer roots conj keep positive d hpc u n w' • (1 : Matrix DW DW ℂ)
  | 0, w' => by
    rw [Fintype.sum_unique, stringUnitVec_zero, stringUnitVec_zero, passBlockDW_nil]
  | n + 1, W' => by
    obtain ⟨⟨l', w'⟩, rfl⟩ := (zcons M xfer roots conj keep positive d hpc n).surjective W'
    rw [← (zcons M xfer roots conj keep positive d hpc n).sum_comp, Fintype.sum_prod_type, stringUnitVec_succ]
    have e : ∀ l, ∑ w, stringUnitVec M xfer roots conj keep positive d hpc u (n + 1)
          (zcons M xfer roots conj keep positive d hpc n (l, w)) •
        PBw (zw (n + 1)) (zcons M xfer roots conj keep positive d hpc n (l, w))
          (zcons M xfer roots conj keep positive d hpc n (l', w')) =
        (u l • bundleBlock M xfer roots conj keep positive d hpc l l') *
          ∑ w, stringUnitVec M xfer roots conj keep positive d hpc u n w • PBw (zw n) w w' := by
      intro l
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [stringUnitVec_succ, passBlockDW_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_congr rfl fun l _ => e l, ← Finset.sum_mul, bundleBlock_unit M xfer roots conj keep positive d hpc hu,
      passBlockDW_unitWord n w', Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

/-! ### The slices of a word with a first letter -/

/-- The slices of a word with a first letter, before the regrouping of the string. -/
def consSlice (n : ℕ) (l : (Z₀).L) (w : WL (zw n)) : Matrix (DW × (Tn) n) (DW × (Tn) n) ℂ :=
  ∑ w', (B₀ l * PBw (zw n) w w') ⊗ₖ Sl n w'

theorem stringSlices_succ (n : ℕ) (l : (Z₀).L) (w : WL (zw n)) :
    Sl (n + 1) (zcons M xfer roots conj keep positive d hpc n (l, w)) =
      (consSlice M xfer roots conj keep positive d hpc n l w).submatrix (strAppendEquiv [false, true] (doubledWord n))
        (strAppendEquiv [false, true] (doubledWord n)) := rfl

include hu hB in
/-- The slices of a word with a first letter, weighted by the unit, before the regrouping of the string. -/
theorem consSlice_unitWord (n : ℕ) (hn : ∑ w, stringUnitVec M xfer roots conj keep positive d hpc u n w • Sl n w = 1) :
    ∑ l, ∑ w, (u l * stringUnitVec M xfer roots conj keep positive d hpc u n w) •
      consSlice M xfer roots conj keep positive d hpc n l w = 1 := by
  have e : ∀ w', ∑ l, ∑ w, (u l * stringUnitVec M xfer roots conj keep positive d hpc u n w) •
      (B₀ l * PBw (zw n) w w') = stringUnitVec M xfer roots conj keep positive d hpc u n w' • (1 : Matrix DW DW ℂ) := by
    intro w'
    have e1 : ∀ l, ∑ w, (u l * stringUnitVec M xfer roots conj keep positive d hpc u n w) • (B₀ l * PBw (zw n) w w') =
        (u l • B₀ l) * ∑ w, stringUnitVec M xfer roots conj keep positive d hpc u n w • PBw (zw n) w w' := by
      intro l
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_congr rfl fun l _ => e1 l, ← Finset.sum_mul, hB, Matrix.one_mul,
      passBlockDW_unitWord M xfer roots conj keep positive d hpc hu]
  calc ∑ l, ∑ w, (u l * stringUnitVec M xfer roots conj keep positive d hpc u n w) •
        consSlice M xfer roots conj keep positive d hpc n l w
      = ∑ w', (∑ l, ∑ w, (u l * stringUnitVec M xfer roots conj keep positive d hpc u n w) •
          (B₀ l * PBw (zw n) w w')) ⊗ₖ Sl n w' := by
        simp only [consSlice, Finset.smul_sum, gap_finsum_kron, Matrix.smul_kronecker]
        exact (Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ w', stringUnitVec M xfer roots conj keep positive d hpc u n w' • ((1 : Matrix DW DW ℂ) ⊗ₖ Sl n w') := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [e, Matrix.smul_kronecker]
    _ = 1 := by
        simp only [← Matrix.kronecker_smul]
        rw [← gap_kron_finsum, hn, Matrix.one_kronecker_one]

include hu hB in
/-- **The slices of the unit word sum to the identity.** -/
theorem stringSlices_unitWord : ∀ n : ℕ,
    ∑ w, stringUnitVec M xfer roots conj keep positive d hpc u n w • Sl n w = 1
  | 0 => by
    rw [Fintype.sum_unique, stringUnitVec_zero, one_smul]
    rfl
  | n + 1 => by
    rw [← (zcons M xfer roots conj keep positive d hpc n).sum_comp, Fintype.sum_prod_type]
    have e : ∀ l w, stringUnitVec M xfer roots conj keep positive d hpc u (n + 1)
          (zcons M xfer roots conj keep positive d hpc n (l, w)) •
        Sl (n + 1) (zcons M xfer roots conj keep positive d hpc n (l, w)) =
        ((u l * stringUnitVec M xfer roots conj keep positive d hpc u n w) •
          consSlice M xfer roots conj keep positive d hpc n l w).submatrix
          (strAppendEquiv [false, true] (doubledWord n)) (strAppendEquiv [false, true] (doubledWord n)) := by
      intro l w
      rw [stringUnitVec_succ, stringSlices_succ]; rfl
    rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun w _ => e l w]
    simp only [← gap_submatrix_sum]
    rw [consSlice_unitWord M xfer roots conj keep positive d hpc hu hB n (stringSlices_unitWord n),
      Matrix.submatrix_one_equiv]

end SymPlGH.Paper.Section15Steps
