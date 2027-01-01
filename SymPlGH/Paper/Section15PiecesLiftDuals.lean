module

public import SymPlGH.Paper.Section15PiecesLiftCross
public import SymPlGH.Paper.Section15PiecesLiftClosures
public import SymPlGH.Paper.Section15BundlesLabelsActCoarse

/-!
# Maps of the lifts beside the identity of `𝒩`, at the family of Lemma 15.67(a)

A map `f` from the coordinates of a word `U` of bundles to those of a word `U′`, placed beside the identity of `𝒩`,
is a map of the lifts as soon as it is realisable at the words as wires, is a map of the carriers of the joint
family, and is passed by every bundle `Z̲`, `c_{U′,Z} (f ⊗ 1) = (1 ⊗ f) c_{U,Z}`: the two actions of `𝒩` commute with
`1 ⊗ f`, the left one trivially and the right one through the passages of `𝒩`, and `1 ⊗ f` carried past `Z̲` is
`1 ⊗ (1 ⊗ f)`.

* `isWordLiftMap_one_kron`: **a map of carriers beside the identity of `𝒩` is a map of the lifts**.
* `besideCup_eq_one_kron`: the cup `1_𝒩 ⊗ u` of Lemma 15.75 is `1_𝒩 ⊗ f_u` for the column `f_u` of `u`.

Paper: Lemmas 15.67, 15.71 and 15.75; Theorem 13.32.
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-! ### Maps of carriers beside the identity of `𝒩` -/

section OneKron

open SymPlGH.Evaluation.Odd.Codes

/-- **The passage of the bundle `Z̲` past a map of words**: `c_{U′,Z} (f ⊗ 1) = (1 ⊗ f) c_{U,Z}`, read on the
coordinates of the concatenations. -/
def PassedBy {U U' : List LO} (f : Matrix (WL U') (WL U) ℂ) (Z : LO) : Prop :=
  (wordCross M xfer roots conj keep positive d hpc U' [Z]).submatrix
      (wordAppend M xfer roots conj keep positive d hpc [Z] U') (wordAppend M xfer roots conj keep positive d hpc U' [Z]) *
    (f ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix (wordAppend M xfer roots conj keep positive d hpc U' [Z])
      (wordAppend M xfer roots conj keep positive d hpc U [Z]) =
  @HMul.hMul (Matrix (WL ([Z] ++ U')) (WL ([Z] ++ U)) ℂ) (Matrix (WL ([Z] ++ U)) (WL (U ++ [Z])) ℂ)
    (Matrix (WL ([Z] ++ U')) (WL (U ++ [Z])) ℂ) _ ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ f)
    ((wordCross M xfer roots conj keep positive d hpc U [Z]).submatrix
      (wordAppend M xfer roots conj keep positive d hpc [Z] U) (wordAppend M xfer roots conj keep positive d hpc U [Z]))

/-- **A map of carriers beside the identity of `𝒩` is a map of the lifts**: realisable at the words as wires, a map
of the carriers of the joint family, and passed by every bundle. -/
theorem isWordLiftMap_one_kron {U U' : List LO} (f : Matrix (WL U') (WL U) ℂ)
    (hW : (wordWC M xfer roots conj keep positive d hpc U).Realisable (wordWC M xfer roots conj keep positive d hpc U') f)
    (hf : FrobCodeFamily.Carrier.Hom (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)
      (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U') f)
    (hpass : ∀ Z : LO, PassedBy M xfer roots conj keep positive d hpc f Z) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) := by
  refine ⟨Or.inr (liftNumberingRealisable_one_kron_hom M xfer roots conj keep positive d lxfer hpc hper R hf hW),
    fun z => one_kron_leftMulR_comm M xfer roots conj keep positive d lxfer hpc R f z,
    fun z => one_kron_hom_numberedRightAct M xfer roots conj keep positive d lxfer hpc R hf z, fun Z => ?_⟩
  show liftWordCross M xfer roots conj keep positive d hpc (k := k) U' [Z] *
      liftWordProd M xfer roots conj keep positive d lxfer hpc R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f)
        (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ) =
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) *
      liftWordCross M xfer roots conj keep positive d hpc (k := k) U [Z]
  rw [liftWordProd_one_kron_one, liftWordProd_single_left_one_kron, liftWordCross_eq, liftWordCross_eq,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have h := hpass Z
  unfold PassedBy at h
  rw [h]

end OneKron

/-! ### Cups beside the identity of `𝒩` -/

section Cups

/-- The column of a pairing `u` of the coordinates of two words, on the coordinates of their concatenation. -/
def pairCol {U U' : List LO} (u : WL U → WL U' → ℂ) : Matrix (WL (U ++ U')) (WL []) ℂ :=
  Matrix.of fun x _ => u (wordAppend M xfer roots conj keep positive d hpc U U' x).1
    (wordAppend M xfer roots conj keep positive d hpc U U' x).2

/-- **The cup `1_𝒩 ⊗ u` is the column of `u` beside the identity of `𝒩`.** -/
theorem besideCup_eq_one_kron {U U' : List LO} (u : WL U → WL U' → ℂ) :
    besideCup M xfer roots conj keep positive d hpc (k := k) u =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ pairCol M xfer roots conj keep positive d hpc u := by
  ext ⟨a, x⟩ ⟨b, r⟩
  simp only [besideCup, pairCol, liftAppend, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id, Equiv.prodAssoc_symm_apply]
  split_ifs <;> simp_all

end Cups

/-! ### A vector of two bundles passed by every bundle -/

section PairPass

variable (a b : LO)

/-- A vector of `a̲ ⊗ b̲` as a map from the empty word to the word `[a, b]`. -/
def pairVec (c : Matrix (a.L × b.L) Unit ℂ) : Matrix (WL [a, b]) (WL []) ℂ :=
  Matrix.of fun x _ => c (x.1, x.2.1) ()

/-- The entries of the passage of a two-letter word through a bundle: the successive passage of its two bundles. -/
theorem wordCross_pair_apply (Z : LO) (z : Z.L) (x : a.L) (y : b.L) (x' : a.L) (y' : b.L) (z' : Z.L) :
    wordCross M xfer roots conj keep positive d hpc [a, b] [Z] ((z, ()), (x, y, ())) ((x', y', ()), (z', ())) =
      successivePass (bundleCross M xfer roots conj keep positive d a Z)
        (bundleCross M xfer roots conj keep positive d b Z) (z, (x, y)) ((x', y'), z') := by
  simp only [wordCross, bundleWordCross, successivePass, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.submatrix_apply, Matrix.of_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    id, Fintype.sum_unique, Prod.mk.injEq, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Fintype.sum_equiv (Equiv.prodPUnit _) _ _ (fun _ => rfl)

theorem wordCross_nil_apply (Z : LO) (z : Z.L) (z' : Z.L) (u u' : WL []) :
    wordCross M xfer roots conj keep positive d hpc [] [Z] ((z, ()), u) (u', (z', ())) = if z = z' then 1 else 0 := by
  by_cases h : z = z'
  · simp [wordCross, h]
  · simp only [wordCross, Matrix.of_apply, h, if_false]
    exact if_neg fun e => h (congrArg Prod.fst e)

/-- **A vector of `a̲ ⊗ b̲` passed by `Z̲`**, `R̲_{a b, Z} (c ⊗ y) = y ⊗ c`, is passed by `Z̲` as a map of words. -/
theorem passedBy_pairVec (c : Matrix (a.L × b.L) Unit ℂ) (Z : LO)
    (hc : ∀ y : Z.L → ℂ, successivePass (bundleCross M xfer roots conj keep positive d a Z)
        (bundleCross M xfer roots conj keep positive d b Z) *ᵥ (fun p => c p.1 () * y p.2) =
      fun p => y p.1 * c p.2 ()) :
    PassedBy M xfer roots conj keep positive d hpc (pairVec M xfer roots conj keep positive d hpc a b c) Z := by
  unfold PassedBy
  ext ⟨z, x, y, ⟨⟩⟩ ⟨z', ⟨⟩⟩
  have e := congrFun (hc (Pi.single z' 1)) (z, (x, y))
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, pairVec,
    Matrix.of_apply, Fintype.sum_prod_type, wordAppend_cons_apply', wordAppend_nil_apply, sum_wordL_cons,
    sum_wordL_nil, Fintype.sum_unique]
  simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, wordCross_nil_apply, wordCross_pair_apply, ite_mul, one_mul, zero_mul]
  have hL : ∀ F : WL ([a, b] ++ [Z]) → ℂ, ∑ w, F w = ∑ x₁ : a.L, ∑ x₂ : b.L, ∑ z₁ : Z.L, F (x₁, x₂, z₁, ()) :=
    fun F => by
      change ∑ w : a.L × (b.L × (Z.L × Unit)), F w = _
      simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [hL]
  have l : ∀ x₁ : a.L, ∀ x₂ : b.L, (∑ z₁ : Z.L,
      if ((z₁, ()) : WL [Z]) = (z', ()) then
        wordCross M xfer roots conj keep positive d hpc [a, b] [Z] ((z, ()), x, y, ()) ((x₁, x₂, ()), z₁, ()) *
          c (x₁, x₂) () else 0) =
      successivePass (bundleCross M xfer roots conj keep positive d a Z)
        (bundleCross M xfer roots conj keep positive d b Z) (z, (x, y)) ((x₁, x₂), z') * c (x₁, x₂) () := by
    intro x₁ x₂
    rw [Finset.sum_eq_single z' (fun z₁ _ h => if_neg fun e => h (congrArg Prod.fst e)) (by simp), if_pos rfl,
      wordCross_pair_apply]
  have r : ∀ x₁ : Z.L, (∑ x₂ : WL [],
      if z = x₁ then c (x, y) () * wordCross M xfer roots conj keep positive d hpc [] [Z] ((x₁, ()), x₂) ((), z', ())
      else 0) = if z = x₁ then c (x, y) () * (if x₁ = z' then 1 else 0) else 0 := by
    intro x₁
    change (∑ x₂ : Unit, if z = x₁ then c (x, y) () *
      wordCross M xfer roots conj keep positive d hpc [] [Z] ((x₁, ()), x₂) ((), z', ()) else 0) = _
    rw [Fintype.sum_unique, wordCross_nil_apply]
  simp only [l, r]
  rw [e]
  by_cases hz : z = z'
  · subst hz; simp [wordCross]
  · rw [if_neg hz, zero_mul]
    refine (Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun u _ => ?_).symm
    by_cases h1 : z = x₁
    · subst h1; simp only [wordCross, Matrix.of_apply, if_true]
      rw [if_neg fun e => hz (congrArg Prod.fst e), mul_zero]
    · exact if_neg h1

end PairPass

/-! ### Vectors passed by a carrier -/

section Blocks

/-- **A vector passed by a passage, in block form**: if `P (y ⊗ v) = v ⊗ y` for every `y`, then every block
`P_{a b}` carries `v` to `δ_{a b} v`. -/
theorem passageBlock_mul_of_passes {Y L T : Type} [Fintype Y] [DecidableEq Y] [Fintype L] [DecidableEq L] [Fintype T]
    [DecidableEq T] (P : Matrix (Y × L) (L × Y) ℂ) (v : Matrix Y T ℂ)
    (h : ∀ (y : L → ℂ) (t : T), P *ᵥ (fun q => y q.1 * v q.2 t) = fun q => v q.1 t * y q.2) (a b : L) :
    passageBlock P a b * v = v * (if a = b then (1 : Matrix T T ℂ) else 0) := by
  ext i t
  have e := congrFun (h (Pi.single b 1) t) (i, a)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simp only [Matrix.mul_apply, passageBlock]
  have e' : ∑ x, P (i, a) (b, x) * v x t = v i t * if a = b then 1 else 0 := by
    rw [← e, Finset.sum_comm]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e']
  by_cases hab : a = b
  · subst hab; simp [Matrix.one_apply]
  · simp [hab]

end Blocks

/-! ### The lifted cup of two bundles -/

section LiftedCup

open SymPlGH.Evaluation.Odd.Codes

set_option quotPrecheck false in
set_option hygiene false in
local notation "U0" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wp" => partCFamily M xfer roots conj keep positive d hpc

/-- The column `𝟙` of the tuples of `𝒪`, from the empty word. -/
def tupOnesCol : Matrix ((shoreFamily M).Tup bundleSort) (WL []) ℂ := Matrix.of fun _ _ => 1

/-- **The unit of the unit object**, `e = u_∅(𝟙)`, as a map from the empty word to the bundle of the unit object. -/
def unitVecL : Matrix (U0).L (WL []) ℂ :=
  unitBundleLift M xfer roots conj keep positive d hpc * tupOnesCol M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bjc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

include lxfer in
/-- **The unit of the unit object is a map of carriers of the joint family** from the empty word: the coarse codes
pass it through the lift of the unit vector, and every bundle passes it (Lemma 15.58). -/
theorem unitVecL_hom :
    FrobCodeFamily.Carrier.Hom (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [])
      (bjc (U0)) (unitVecL M xfer roots conj keep positive d hpc) := by
  intro s x y
  rw [liftWordCarrier_nil_block]
  rcases s with c | t
  · change passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d (U0)).pass c) x y *
      (unitBundleLift M xfer roots conj keep positive d hpc * tupOnesCol M xfer roots conj keep positive d hpc) = _
    rw [← Matrix.mul_assoc, unitLift_hom M xfer roots conj keep positive d hpc lxfer c x y, Matrix.mul_assoc]
    unfold unitVecL
    rw [Matrix.mul_assoc]
    congr 1
    ext g u
    simp only [Matrix.mul_apply, tupOnesCol, Matrix.of_apply, mul_one]
    rw [tupCarrier_rowSum]
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨⟩ := u
      simp only [if_true, Matrix.one_apply]
      change (1 : ℂ) = ∑ x : Unit, _
      simp
    · simp [hxy]
  · refine passageBlock_mul_of_passes _ _ (fun v u => ?_) x y
    have hu := Corner.bundleCross_unitary M xfer roots conj keep positive d (U0) (Wp t).B lxfer
    have hc := unitBundle_cross_unit M xfer roots conj keep positive d hpc lxfer (Wp t).B v
    have hT := bundleCross_opposite M xfer roots conj keep positive d hpc lxfer (U0) (Wp t).B
    have hue : ∀ l, unitVecL M xfer roots conj keep positive d hpc l u =
        (unitBundleLift M xfer roots conj keep positive d hpc *ᵥ fun _ => 1) l := fun l => by
      simp [unitVecL, tupOnesCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have k : bundleCross M xfer roots conj keep positive d (Wp t).B (U0) *ᵥ
        (fun q => v q.1 * (unitBundleLift M xfer roots conj keep positive d hpc *ᵥ fun _ => 1) q.2) =
        fun q => (unitBundleLift M xfer roots conj keep positive d hpc *ᵥ fun _ => 1) q.1 * v q.2 := by
      rw [hT, ← hc, Matrix.mulVec_mulVec, hu.1, Matrix.one_mulVec]
    simp only [hue]
    exact k

variable (a b : LO) {U : Matrix (a.L × b.L) (a.juxt b).L ℂ} {w : Matrix (a.juxt b).X.Xo (U0).X.Xo ℂ}
  {fl : Matrix (a.juxt b).L (U0).L ℂ}

/-- **The lifted cup** `U f̲ e` of a map `w` of `𝔉₀` from the unit object into `X ⊗ Y`, with the lift `f̲` and the
identification `U` of rule (L2), as a vector of `a̲ ⊗ b̲`. -/
def liftedCupCol (U : Matrix (a.L × b.L) (a.juxt b).L ℂ) (fl : Matrix (a.juxt b).L (U0).L ℂ) :
    Matrix (a.L × b.L) Unit ℂ :=
  Matrix.of fun p _ => (U * (fl * unitVecL M xfer roots conj keep positive d hpc)) p ()

theorem liftedCupCol_eq (U : Matrix (a.L × b.L) (a.juxt b).L ℂ) (fl : Matrix (a.juxt b).L (U0).L ℂ) (p : a.L × b.L) :
    liftedCupCol M xfer roots conj keep positive d hpc a b U fl p () =
      (U *ᵥ ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1)) p := by
  simp only [liftedCupCol, unitVecL, tupOnesCol, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_one,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_comm

include lxfer in
/-- **Every bundle passes the lifted cup**: `R̲_{a b, Z} (c ⊗ y) = y ⊗ c`, by the passage of the bundle of `X ⊗ Y`
made factor by factor and the passage of the lifted unit vector (Lemma 15.58). -/
theorem liftedCup_passed
    (hU : IsProductLift a.base b.base (a.juxt b).base (1 : Matrix (a.X.Xo × b.X.Xo) (a.X.Xo × b.X.Xo) ℂ) U)
    (hw : F0Map (U0).X (a.juxt b).X w) (hfl : IsLiftOf (U0).base (a.juxt b).base w fl) (Z : LO) (y : Z.L → ℂ) :
    successivePass (bundleCross M xfer roots conj keep positive d a Z)
        (bundleCross M xfer roots conj keep positive d b Z) *ᵥ
        (fun p => liftedCupCol M xfer roots conj keep positive d hpc a b U fl p.1 () * y p.2) =
      fun p => y p.1 * liftedCupCol M xfer roots conj keep positive d hpc a b U fl p.2 () := by
  set ub := (fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ) with hub
  have hJ := bundleCross_juxt M xfer roots conj keep positive d a b Z lxfer hU
  have hP := (bundleUnit_passes M xfer roots conj keep positive d hpc lxfer (a.juxt b) Z hw fl hfl).2.2 y
  have e1 : (fun p : (a.L × b.L) × Z.L => liftedCupCol M xfer roots conj keep positive d hpc a b U fl p.1 () * y p.2) =
      (U ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) *ᵥ fun q => ub q.1 * y q.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
    funext p
    rw [liftedCupCol_eq]
  have e2 : (fun p : Z.L × (a.L × b.L) => y p.1 * liftedCupCol M xfer roots conj keep positive d hpc a b U fl p.2 ()) =
      ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ U) *ᵥ fun q => y q.1 * ub q.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
    funext p
    rw [liftedCupCol_eq]
  rw [e1, e2, Matrix.mulVec_mulVec, ← hJ, ← Matrix.mulVec_mulVec, hP]

include lxfer in
/-- **The lifted cup is a map of carriers of the joint family** from the empty word into the word `[a, b]`: the
unit of the unit object, the lift `f̲` (Lemma 15.57) and the identification `U` (Lemma 15.67) are. -/
theorem liftedCup_hom
    (hU : IsProductLift a.base b.base (a.juxt b).base (1 : Matrix (a.X.Xo × b.X.Xo) (a.X.Xo × b.X.Xo) ℂ) U)
    (hw : F0Map (U0).X (a.juxt b).X w) (hfl : IsLiftOf (U0).base (a.juxt b).base w fl) :
    FrobCodeFamily.Carrier.Hom (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [])
      (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [a, b])
      (pairVec M xfer roots conj keep positive d hpc a b (liftedCupCol M xfer roots conj keep positive d hpc a b U fl)) := by
  have H1 := unitVecL_hom M xfer roots conj keep positive d lxfer hpc
  have H2 := bundleJointCarrier_hom lxfer (partCFamily M xfer roots conj keep positive d hpc) hw fl hfl
  have H3 := bundleJuxt_carrierHom M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) a b hU
  have H := frobHom_comp (frobHom_comp H1 H2) H3
  have hW : SameBlocks (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [a, b]) ((bjc a).tensor (bjc b))
      (Equiv.prodCongr (Equiv.refl a.L) (Equiv.prodPUnit b.L)) :=
    sameBlocks_tensor_right M xfer roots conj keep positive d lxfer hpc (bjc a)
      (sameBlocks_tensor_unit (A := liftWordCarrier M xfer roots conj keep positive d lxfer hpc [])
        (liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc) (bjc b))
  have H' := frobHom_submatrix (SameBlocks.refl _) hW H
  convert H' using 1
  ext ⟨x, y, ⟨⟩⟩ u
  simp only [pairVec, liftedCupCol, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map, id, Equiv.prodPUnit_apply, Equiv.refl_apply, Matrix.mul_assoc]
  obtain ⟨⟩ := u
  rfl

end LiftedCup

/-! ### The snake equations on the words of lifts -/

section WordSnakes

variable (a b : LO)

/-- **The lifted cup as a map of the lifts**: `1_𝒩 ⊗ c` from the empty word to the word `[a, b]`. -/
def liftCoev (c : Matrix (a.L × b.L) Unit ℂ) : Matrix (LL k [a, b]) (LL k []) ℂ :=
  (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ pairVec M xfer roots conj keep positive d hpc a b c

/-- **The lifted cap**, the adjoint of the lifted cup `1_𝒩 ⊗ c'` of `[b, a]`. -/
def liftEv (c' : Matrix (b.L × a.L) Unit ℂ) : Matrix (LL k []) (LL k [b, a]) ℂ :=
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ pairVec M xfer roots conj keep positive d hpc b a c')ᴴ

/-- **The first snake equation on the words of lifts**: `(ev ⊗_𝒩 1_b)(1_b ⊗_𝒩 coev) = 1_b`, from the snake equation
`(c'^* ⊗ 1)(1 ⊗ c) = 1` of the two vectors. -/
theorem liftWord_zig (c : Matrix (a.L × b.L) Unit ℂ) (c' : Matrix (b.L × a.L) Unit ℂ)
    (h : ∀ y y'' : b.L, ∑ x : a.L, star (c' (y, x) ()) * c (x, y'') () = if y = y'' then 1 else 0) :
    @HMul.hMul (Matrix (LL k [b]) (LL k [b, a, b]) ℂ) (Matrix (LL k [b, a, b]) (LL k [b]) ℂ)
      (Matrix (LL k [b]) (LL k [b]) ℂ) _
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [b, a]) (U' := []) (V := [b]) (V' := [b])
        (liftEv M xfer roots conj keep positive d hpc a b c') 1)
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [b]) (U' := [b]) (V := []) (V' := [a, b]) 1
        (liftCoev M xfer roots conj keep positive d hpc a b c)) = 1 := by
  rw [liftEv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, liftWordProd_one_kron_one, liftCoev,
    liftWordProd_single_left_one_kron, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [show (1 : Matrix (LL k [b]) (LL k [b]) ℂ) = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix (WL [b]) (WL [b]) ℂ) from
    Matrix.one_kronecker_one.symm]
  congr 1
  ext ⟨y, ⟨⟩⟩ ⟨y'', ⟨⟩⟩
  have e := h y'' y
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, pairVec, Matrix.of_apply, Fintype.sum_prod_type, wordAppend_cons_apply',
    wordAppend_nil_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  change (∑ w : b.L × (a.L × (b.L × Unit)), _) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_eq_single y'' (fun x _ hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
    split_ifs with h1 <;> first | rfl | exact absurd h1 hx) (by simp)]
  refine (Finset.sum_congr rfl fun x1 _ => ?_).trans (e.trans (if_congr ⟨fun h => by rw [h], fun h => (congrArg Prod.fst h).symm⟩ rfl rfl))
  rw [Finset.sum_eq_single y (fun x2 _ hx2 => by
    split_ifs with h1 h2 <;> first | rfl | exact absurd (congrArg Prod.fst h2).symm hx2) (by simp)]
  split_ifs with h1 h2
  · rfl
  · exact absurd rfl h2
  · exact absurd rfl h1

/-- **The second snake equation on the words of lifts**: `(1_a ⊗_𝒩 ev)(coev ⊗_𝒩 1_a) = 1_a`, from the snake equation
`(1 ⊗ c'^*)(c ⊗ 1) = 1` of the two vectors. -/
theorem liftWord_zag (c : Matrix (a.L × b.L) Unit ℂ) (c' : Matrix (b.L × a.L) Unit ℂ)
    (h : ∀ x x'' : a.L, ∑ y : b.L, c (x, y) () * star (c' (y, x'') ()) = if x = x'' then 1 else 0) :
    @HMul.hMul (Matrix (LL k [a]) (LL k [a, b, a]) ℂ) (Matrix (LL k [a, b, a]) (LL k [a]) ℂ)
      (Matrix (LL k [a]) (LL k [a]) ℂ) _
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [a]) (U' := [a]) (V := [b, a]) (V' := []) 1
        (liftEv M xfer roots conj keep positive d hpc a b c'))
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := []) (U' := [a, b]) (V := [a]) (V' := [a])
        (liftCoev M xfer roots conj keep positive d hpc a b c) 1) = 1 := by
  rw [liftEv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, liftWordProd_single_left_one_kron, liftCoev,
    liftWordProd_one_kron_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [show (1 : Matrix (LL k [a]) (LL k [a]) ℂ) = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix (WL [a]) (WL [a]) ℂ) from
    Matrix.one_kronecker_one.symm]
  congr 1
  ext ⟨x, ⟨⟩⟩ ⟨x'', ⟨⟩⟩
  have e := h x x''
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, pairVec, Matrix.of_apply, Fintype.sum_prod_type, wordAppend_cons_apply',
    wordAppend_nil_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  change (∑ x1 : a.L, ∑ w : b.L × (a.L × Unit), _) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_eq_single x (fun x1 _ hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
    split_ifs with h1 h2 <;> first | rfl | exact absurd h2.symm hx) (by simp)]
  refine (Finset.sum_congr rfl fun y1 _ => ?_).trans (e.trans (if_congr ⟨fun h => by rw [h],
    fun h => congrArg Prod.fst h⟩ rfl rfl))
  rw [Finset.sum_eq_single x'' (fun x3 _ hx3 => by
    split_ifs with h1 h2 <;> first | rfl | exact absurd (congrArg Prod.fst h1) hx3) (by simp)]
  split_ifs with h1 h2
  · exact mul_comm (star (c' (y1, x'') ())) (c (x, y1) ())
  · exact absurd rfl h2
  · exact absurd rfl h1

end WordSnakes

end SymPlGH.Paper.Section15Steps
