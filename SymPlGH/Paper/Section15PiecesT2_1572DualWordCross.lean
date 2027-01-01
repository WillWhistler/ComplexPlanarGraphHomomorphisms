module

public import SymPlGH.Paper.Section15Lemma1575ReadingLaws
public import SymPlGH.Paper.Section15PiecesLiftCrossWords
public import SymPlGH.Paper.Section15StepsBundlesPairF2

/-!
# Lemma 15.75 (T2c): the transport keeps the passages of the lifts of words

The passage `c_{U,V}` of the lifts of two words is the passage of their bundles beside the identity of `𝒩`; it is
passed by the passages through the doubled wire (the Yang–Baxter relation of the bundles with the doubled wire,
letter by letter, (15.liftyb)) and it is a map of the carriers, so it passes every piece literally,
`R_{VU,Y}(c_{U,V} ⊗ 1) = (1_Y ⊗ c_{U,V}) R_{UV,Y}`, and every string. Along a string with the cuts reached from `e` to
`ẽ`, the passage cut by `e` goes to the passage cut by `ẽ`.

* `bundleCross_dwPassed`, `bundleWordCross_dwPassed`, `wordCross_dwPassed`, `wordDWPass_append`,
  `wordCross_append_dwPassed`: **the passages of words are passed by the passages through the doubled wire**;
* `datumPiecePass_physical`, `datumStringPass_physical`: a physical map passed by the doubled wire and by the
  carriers passes every piece and every string;
* `datumStrRule_cut_one`: the identity at the cut `e` goes to the identity at the cut reached;
* `strRelWCrossLaw_of_chain`: **the transport keeps the passages of the lifts**.

Paper: Lemma 15.75 (T2c); the proof, *properties* (iii); (15.liftyb); Lemmas 15.57, 15.73 (T0a).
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
local notation "wC" => wordCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bWC" => bundleWordCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wA" => wordAppend M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρD" Z:max => bundlePassB M xfer roots conj keep positive d Z [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρW" U:max => wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) (hpc := hpc) U

local notation "DW" => strType q [false, true]

/-! ### The passages of words are passed by the passages through the doubled wire -/

section DWPassed

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- The passage of a product through the doubled wire, factor by factor, is the passage through a product. -/
theorem dwTensorPass_eq_prodPass {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (ρ₁ : Matrix (DW × Y₁) (Y₁ × DW) ℂ) (ρ₂ : Matrix (DW × Y₂) (Y₂ × DW) ℂ) :
    dwTensorPass ρ₁ ρ₂ = prodPass ρ₁ ρ₂ := by
  ext ⟨w, a, b⟩ ⟨⟨a', b'⟩, w'⟩
  rw [prodPass_apply]
  simp [dwTensorPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The passage of a word with a first letter through the doubled wire. -/
theorem wordDWPass_cons (B : LiftObj M xfer roots conj keep positive d hpc)
    (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    ρW (B :: U) = prodPass (ρD B) (ρW U) := by
  rw [← dwTensorPass_eq_prodPass]
  rfl

include lxfer in
/-- **The passage of two bundles is passed by the passages through the doubled wire** (Lemma 15.57, the Yang–Baxter
relation of two bundles with the doubled wire). -/
theorem bundleCross_dwPassed (B Z : LiftObj M xfer roots conj keep positive d hpc) :
    Passed (prodPass (ρD B) (ρD Z)) (prodPass (ρD Z) (ρD B)) (bundleCross M xfer roots conj keep positive d B Z) := by
  set Cr := bundleCross M xfer roots conj keep positive d B Z
  have hyb : (ρD Z ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
        (Equiv.prodAssoc DW Z.L B.L).symm (Equiv.prodAssoc Z.L DW B.L).symm *
      ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ ρD B) *
      (Cr ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix (Equiv.prodAssoc Z.L B.L DW).symm (Equiv.prodAssoc B.L Z.L DW).symm =
    ((1 : Matrix DW DW ℂ) ⊗ₖ Cr) *
      (ρD B ⊗ₖ (1 : Matrix Z.L Z.L ℂ)).submatrix (Equiv.prodAssoc DW B.L Z.L).symm (Equiv.prodAssoc B.L DW Z.L).symm *
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ ρD Z) := bundle_yb M xfer roots conj keep positive d B Z lxfer [false, true]
  intro w a' a w'
  obtain ⟨z, b⟩ := a'
  obtain ⟨b', z'⟩ := a
  have e := congrFun (congrFun hyb (w, z, b)) (b', z', w')
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, mul_one, one_mul, mul_zero, zero_mul,
    mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_irrel] at e
  simp only [Fintype.sum_prod_type, prodPass_apply, Finset.sum_mul, Finset.mul_sum]
  rw [e]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, zz]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include lxfer in
/-- **The passage of a bundle through a word is passed by the passages through the doubled wire.** -/
theorem bundleWordCross_dwPassed (B : LiftObj M xfer roots conj keep positive d hpc) :
    ∀ V : List (LiftObj M xfer roots conj keep positive d hpc),
      Passed (prodPass (ρD B) (ρW V)) (prodPass (ρW V) (ρD B)) (bWC B V)
  | [] => by
    rintro w ⟨⟨⟩, x⟩ ⟨x', ⟨⟩⟩ w'
    simp [Fintype.sum_prod_type, prodPass_apply, sum_wordL_nil, bundleWordCross, wordDWPass, Matrix.of_apply,
      ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  | Cc :: V => by
    rw [bundleWordCross, wordDWPass_cons]
    have h2 := ((bundleCross_dwPassed M xfer roots conj keep positive d lxfer hpc B Cc).kron_one_passed
      (ρW V)).reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
    rw [prodPass_assoc_symm, prodPass_assoc_symm] at h2
    have h1 := ((bundleWordCross_dwPassed B V).one_kron_passed (ρD Cc)).reindex (Equiv.refl _)
      (Equiv.prodAssoc _ _ _)
    rw [reindexPass_refl, ← prodPass_assoc, Equiv.coe_refl] at h1
    exact h2.mul_passed h1

include lxfer in
/-- **The passage of two words is passed by the passages through the doubled wire** (letter by letter). -/
theorem wordCross_dwPassed : ∀ U V : List (LiftObj M xfer roots conj keep positive d hpc),
    Passed (prodPass (ρW U) (ρW V)) (prodPass (ρW V) (ρW U)) (wC U V)
  | [], V => by
    rintro w ⟨v', ⟨⟩⟩ ⟨⟨⟩, v⟩ w'
    simp [Fintype.sum_prod_type, prodPass_apply, sum_wordL_nil, wordCross, wordDWPass, Matrix.of_apply, ite_mul,
      mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  | B :: U, V => by
    rw [wordDWPass_cons, wordCross]
    have h2 := ((wordCross_dwPassed U V).one_kron_passed (ρD B)).reindex (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _)
    rw [← prodPass_assoc, ← prodPass_assoc] at h2
    have h1 := ((bundleWordCross_dwPassed M xfer roots conj keep positive d lxfer hpc B V).kron_one_passed
      (ρW U)).reindex (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm
    rw [reindexPass_refl, prodPass_assoc_symm, Equiv.coe_refl] at h1
    exact h2.mul_passed h1

/-- **The passage of a concatenation through the doubled wire** is the passage of the two words, one after the other. -/
theorem wordDWPass_append (W : List (LiftObj M xfer roots conj keep positive d hpc)) :
    ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
      ρW (U ++ W) = reindexPass (wA U W) (prodPass (ρW U) (ρW W))
  | [] => by
    ext ⟨w, x⟩ ⟨x', w'⟩
    rw [reindexPass_apply]
    change (ρW W) (w, x) (x', w') = (prodPass (ρW []) (ρW W)) (w, (), x) (((), x'), w')
    rw [prodPass_apply]
    simp [wordDWPass, Matrix.of_apply, ite_mul, Finset.sum_ite_eq]
  | B :: U => by
    change ρW (B :: (U ++ W)) = _
    rw [wordDWPass_cons, wordDWPass_append W U, prodPass_reindex_right, wordDWPass_cons, prodPass_assoc,
      reindexPass_trans]
    congr 1

include lxfer in
/-- **The passage of two words, on the concatenations, is passed by the passages through the doubled wire.** -/
theorem wordCross_append_dwPassed (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    Passed (ρW (U ++ V)) (ρW (V ++ U)) ((wC U V).submatrix (wA V U) (wA U V)) := by
  have h := (wordCross_dwPassed M xfer roots conj keep positive d lxfer hpc U V).reindex (wA U V) (wA V U)
  rwa [← wordDWPass_append, ← wordDWPass_append] at h

end DWPassed

/-! ### A physical map passed by the doubled wire and the carriers passes the pieces and the strings -/

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- A physical map beside two identities, read on split coordinates. -/
theorem one_kron_one_kron_split {A B Cc Y Y' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Cc] [DecidableEq Cc] [DecidableEq Y] [DecidableEq Y'] (e : A ≃ B × Cc) (w : Matrix Y' Y ℂ) :
    ((1 : Matrix B B ℂ) ⊗ₖ ((1 : Matrix Cc Cc ℂ) ⊗ₖ w)).submatrix
        (fun p : A × Y' => ((e p.1).1, ((e p.1).2, p.2))) (fun p : A × Y => ((e p.1).1, ((e p.1).2, p.2))) =
      (1 : Matrix A A ℂ) ⊗ₖ w := by
  ext ⟨a, y⟩ ⟨a', y'⟩
  have h : ((e a).1 = (e a').1 ∧ (e a).2 = (e a').2) ↔ a = a' := by rw [← Prod.ext_iff, e.apply_eq_iff_eq]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases ha : a = a'
  · subst ha; simp
  · have h1 : ¬((e a).1 = (e a').1 ∧ (e a).2 = (e a').2) := fun h' => ha (h.mp h')
    by_cases h2 : (e a).1 = (e a').1
    · have h3 : ¬(e a).2 = (e a').2 := fun h3 => h1 ⟨h2, h3⟩
      simp [ha, h2, h3]
    · simp [ha, h2]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

section Physical

variable {M xfer roots conj keep positive d lxfer hpc R}
variable {X X' : PassDatum M xfer roots conj keep positive d lxfer hpc R}

/-- **A physical map passed by the doubled wire and by the carriers passes every piece**:
`R_{X′,Y}((1 ⊗ w) ⊗ 1) = (1_Y ⊗ w) R_{X,Y}`. -/
theorem datumPiecePass_physical (w : Matrix X'.Y X.Y ℂ)
    (hρ : X'.ρ * (w ⊗ₖ (1 : Matrix DW DW ℂ)) = ((1 : Matrix DW DW ℂ) ⊗ₖ w) * X.ρ)
    (hV : R.carrierPass X'.V * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w) =
      (w ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * R.carrierPass X.V) (x : Cs.X pieceSort) :
    datumPiecePass X' x * (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ w) * datumPiecePass X x := by
  unfold datumPiecePass
  rw [Matrix.mul_assoc, afterCarrier_hom (R.carrierPass X.V) (R.carrierPass X'.V) (R.carrierPass_unitary X.V).2
    (R.carrierPass_unitary X'.V).1 w hV, ← Matrix.mul_assoc, liftStrandPass_mul_kron, hρ,
    ← kron3_mul_liftStrandPass, Matrix.mul_assoc]

variable (M xfer roots conj keep positive d lxfer hpc R) in
/-- **A physical map passing every piece passes every string**, letter by letter:
`R_{X′,T}((1 ⊗ w) ⊗ 1) = (1_T ⊗ w) R_{X,T}`. -/
theorem datumStringPass_physical (w : Matrix X'.Y X.Y ℂ)
    (hP : ∀ x : Cs.X pieceSort, datumPiecePass X' x * (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ w) * datumPiecePass X x) :
    ∀ xs : List (Cs.X pieceSort),
      datumStringPass M xfer roots conj keep positive d lxfer hpc R X' xs *
          (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w) ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) ⊗ₖ w) *
          datumStringPass M xfer roots conj keep positive d lxfer hpc R X xs
  | [] => by
    ext ⟨⟨i, u⟩, b'⟩ ⟨⟨j, b⟩, u'⟩
    simp only [datumStringPass, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]
  | x :: xs => by
    have ih := datumStringPass_physical w hP xs
    set N := xs.length
    have e1 := kron_one_string_split (q := q) (k := k) (X := X.Y) (X' := X'.Y) N
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w)
    have e2 : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
        (1 : Matrix (strType q (doubledWord (N + 1))) (strType q (doubledWord (N + 1))) ℂ)) ⊗ₖ w =
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ
          ((1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ) ⊗ₖ w)).submatrix
          (liftStringTgtSplit (k := k) X'.Y N) (liftStringTgtSplit (k := k) X.Y N) := by
      rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, ← one_kron_one_kron_split (doubledSplit (q := q) (k := k) N) w]
      rfl
    have hc1 : ∀ (Z Z' : Type) [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] (fl : Matrix Z' Z ℂ),
        carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ fl :=
      fun Z Z' _ _ _ _ fl => by
        rw [carriedPast_kron, Matrix.one_kronecker_one, Matrix.mul_one, (R.carrierPass_unitary _).1,
          Matrix.one_kronecker_one]
    have ih' : (datumStringPass M xfer roots conj keep positive d lxfer hpc R X' xs).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
          (w ⊗ₖ (1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ))) =
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ((1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ) ⊗ₖ w)) *
          (datumStringPass M xfer roots conj keep positive d lxfer hpc R X xs).submatrix (Equiv.prodAssoc _ _ _).symm
            (Equiv.prodAssoc _ _ _).symm := by
      rw [← kron_assoc_symm_submatrix, ← kron_assoc_symm_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv, ih]
    have hstep : (datumPiecePass X' x ⊗ₖ (1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm id *
        ((((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w) ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ
          (1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ)) =
        carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
            ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (w ⊗ₖ (1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ))) *
          (datumPiecePass X x ⊗ₖ (1 : Matrix (strType q (doubledWord N)) (strType q (doubledWord N)) ℂ)).submatrix
            (Equiv.prodAssoc _ _ _).symm id := by
      rw [submatrixRows_mul, kronOne_mul_kronOne, hP x, ← kronOne_mul_kronOne, hc1,
        ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc _ _ _).symm, kron_assoc_symm_submatrix]
    rw [datumStringPass.eq_2, datumStringPass.eq_2]
    change _ * (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w) ⊗ₖ
      (1 : Matrix (strType q (doubledWord (N + 1))) (strType q (doubledWord (N + 1))) ℂ)) =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
        (1 : Matrix (strType q (doubledWord (N + 1))) (strType q (doubledWord (N + 1))) ℂ)) ⊗ₖ w) * _
    rw [e1, e2]
    erw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    congr 1
    rw [Matrix.mul_assoc, hstep, ← Matrix.mul_assoc, ← carriedPast_mul, ih', carriedPast_mul, hc1, Matrix.mul_assoc]

end Physical

/-! ### The identity at a cut goes to the identity at the cut reached -/

section Cut

set_option quotPrecheck false in
set_option hygiene false in
local notation "EN" => entriesOf M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R

/-- The left multiplication by `z` applied to the unit is `z`. -/
theorem frobLeftMulR_mulVec_unit (z : Fin k → ℂ) : leftMulR (frobRegAlg R) z *ᵥ (frobRegAlg R).unit = z := by
  funext i
  have h : ∀ a, ∑ b, (frobRegAlg R).mul i (a, b) * z a * (frobRegAlg R).unit b = z a * (if i = a then 1 else 0) :=
    fun a => by
      rw [← frobRegAlg_mul_unit R i a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Matrix.mulVec, dotProduct, leftMulR, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **`1_T ⊗_𝒩 (L_f ⊗ w)`** for a physical map `w` beside the left multiplication by `f`: `ρ_T(f) ⊗ w`. -/
theorem besideStr_entries_leftMulR_kron {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (N : ℕ) (f : Fin k → ℂ) (w : Matrix X' X ℂ) :
    besideStr M xfer roots conj keep positive d lxfer hpc R N (EN (leftMulR (frobRegAlg R) f ⊗ₖ w)) =
      numRightString M xfer roots conj keep positive d lxfer hpc R N f ⊗ₖ w := by
  have hEN : EN (leftMulR (frobRegAlg R) f ⊗ₖ w) = fun x' x => w x' x • f := by
    funext x' x
    have hb : sliceBlock (leftMulR (frobRegAlg R) f ⊗ₖ w) x' x = w x' x • leftMulR (frobRegAlg R) f := by
      ext a b
      simp only [sliceBlock, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    simp only [entriesOf, hb, Matrix.smul_mulVec, frobLeftMulR_mulVec_unit]
  rw [hEN]
  unfold besideStr
  simp only [numRightString_smul, Matrix.smul_kronecker]
  ext ⟨a, y'⟩ ⟨b, y⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y' (fun c _ hc => Finset.sum_eq_zero fun c' _ => by simp [hc]) (by simp),
    Finset.sum_eq_single y (fun c _ hc => by simp [Ne.symm hc]; intro h; exact absurd h hc) (by simp)]
  simp only [and_self, ite_true, mul_one]
  ring

/-- The right action of a central projection on the doubled wire is idempotent. -/
theorem numRight_idem {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) :
    NR e * NR e = NR e := by
  rw [← numRightString_one, ← numRightString_prod, he.2.1]

/-- **The identity at the cut `e` goes to the identity at the cut reached** (Lemma 15.75 (T2c), the numbers): along
a string with the chain of the cuts reached from `e` to `ẽ`, the rule holds for `L_e ⊗ 1` and `L_ẽ ⊗ 1`. -/
theorem strRelW_wordLeft_cut (W : List (LiftObj M xfer roots conj keep positive d hpc)) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      CutChain M xfer roots conj keep positive d lxfer hpc R xs e f →
      StrRelW M xfer roots conj keep positive d lxfer hpc R xs W W e (wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
        (wordLeft M xfer roots conj keep positive d lxfer hpc R W f)
  | [], e, f, he, hch => by
    have hfe : f = e := hch
    subst hfe
    exact strW_nil M xfer roots conj keep positive d lxfer hpc R f _
      (fun z => (wordLeft_comm_of_central M xfer roots conj keep positive d lxfer hpc R W he.1 z))
  | x :: xs, e, f, he, ⟨e', he', _, hc, hch'⟩ => by
    have ih := strRelW_wordLeft_cut W xs e' f he' hch'
    unfold StrRelW at ih ⊢
    refine datumStrRule_cons_of M xfer roots conj keep positive d lxfer hpc R
      (X := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R W)
      (X' := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R W) x xs _
      (wordLeft M xfer roots conj keep positive d lxfer hpc R W e') _ hc he'.1
      (fun z => wordLeft_comm_of_central M xfer roots conj keep positive d lxfer hpc R W he'.1 z) ?_ ih
    set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
    set Y := wordL M xfer roots conj keep positive d hpc W
    have hcut := wordPiecePass_mul_cut M xfer roots conj keep positive d lxfer hpc R x W hc
    have hNR := numRight_kron_eq_carriedPastW M xfer roots conj keep positive d lxfer hpc R W he'.1
    have hee : ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ) := by
      rw [kronOne_mul_kronOne, kronOne_mul_kronOne, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he.2.1]
    have hGN : (G ⊗ₖ (1 : Matrix Y Y ℂ)) * (NR e' ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (NR e' ⊗ₖ (1 : Matrix Y Y ℂ)) * (G ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      rw [kronOne_mul_kronOne, kronOne_mul_kronOne, pieceProj_numRight_comm]
    have hNN : (NR e' ⊗ₖ (1 : Matrix Y Y ℂ)) * (NR e' ⊗ₖ (1 : Matrix Y Y ℂ)) = NR e' ⊗ₖ (1 : Matrix Y Y ℂ) := by
      rw [kronOne_mul_kronOne, numRight_idem M xfer roots conj keep positive d lxfer hpc R he']
    unfold wordLeft
    rw [Matrix.mul_assoc, hee, ← hNR, Matrix.mul_assoc, hcut,
      ← Matrix.mul_assoc (NR e' ⊗ₖ (1 : Matrix Y Y ℂ)) (G ⊗ₖ (1 : Matrix Y Y ℂ)), ← hGN,
      Matrix.mul_assoc (G ⊗ₖ (1 : Matrix Y Y ℂ)), ← Matrix.mul_assoc (NR e' ⊗ₖ (1 : Matrix Y Y ℂ)), hNN]

end Cut

/-! ### The passage of two words of lifts passes every string, and the transport keeps it -/

section Cross

/-- **The passage of two words of lifts passes every string literally**: `R_{VU,T}(c_{U,V} ⊗ 1) = (1_T ⊗ c_{U,V})
R_{UV,T}`, the passage being the passage of the bundles beside the identity of `𝒩`. -/
theorem datumStringPass_wordCross (U V : List (LiftObj M xfer roots conj keep positive d hpc))
    (xs : List (Cs.X pieceSort)) :
    datumStringPass M xfer roots conj keep positive d lxfer hpc R (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R (V ++ U)) xs *
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (wC U V).submatrix (wA V U) (wA U V)) ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) ⊗ₖ
          (wC U V).submatrix (wA V U) (wA U V)) *
        datumStringPass M xfer roots conj keep positive d lxfer hpc R (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R (U ++ V)) xs :=
  datumStringPass_physical M xfer roots conj keep positive d lxfer hpc R
    (X := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R (U ++ V))
    (X' := PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R (V ++ U)) _
    (fun x => datumPiecePass_physical _
      ((passed_iff _ _ _).mp (wordCross_append_dwPassed M xfer roots conj keep positive d lxfer hpc U V))
      (carrierPass_mul_of_hom R (wordCross_append_jointHom M xfer roots conj keep positive d lxfer hpc U V)) x) xs

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

/-- **The transport keeps the passages of the lifts** (Lemma 15.75 (T2c); the proof, *properties* (iii)): along a
string with the cuts reached from `e` to `ẽ`, the passage `c_{U,V}` cut by `e` goes to the passage cut by `ẽ`. -/
theorem strRelWCrossLaw_of_chain {O : OuterOpening (shoreFamily M)} {xs : List (Cs.X pieceSort)} {e f : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f) :
    StrRelWCrossLaw M xfer roots conj keep positive d lxfer hpc hper R xs e f := by
  intro U V
  have hc := cutChain_of_wordChain M xfer roots conj keep positive d lxfer hpc R xs e f hch
  have hcut := strRelW_wordLeft_cut M xfer roots conj keep positive d lxfer hpc R (U ++ V) xs e f he hc
  have hP := datumStringPass_wordCross M xfer roots conj keep positive d lxfer hpc R U V xs
  set YU := wordL M xfer roots conj keep positive d hpc (U ++ V)
  set YV := wordL M xfer roots conj keep positive d hpc (V ++ U)
  set Sx := strType q (doubledWord xs.length)
  set E := (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix YU YU ℂ)) ⊗ₖ (1 : Matrix Sx Sx ℂ)
  have hee : E * E = E := by
    rw [kronOne_mul_kronOne, kronOne_mul_kronOne, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he.2.1]
  unfold StrRelW DatumStrRule at hcut ⊢
  change datumStringPass M xfer roots conj keep positive d lxfer hpc R (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R (V ++ U)) xs *
      ((wordLeft M xfer roots conj keep positive d lxfer hpc R (V ++ U) e * liftWordCross M xfer roots conj keep positive d hpc U V) ⊗ₖ
        (1 : Matrix Sx Sx ℂ)) * E =
    besideStr M xfer roots conj keep positive d lxfer hpc R xs.length
      (entriesOf M xfer roots conj keep positive d lxfer hpc R
        (wordLeft M xfer roots conj keep positive d lxfer hpc R (V ++ U) f * liftWordCross M xfer roots conj keep positive d hpc U V)) *
      datumStringPass M xfer roots conj keep positive d lxfer hpc R (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R (U ++ V)) xs * E
  rw [liftWordCross_eq]
  unfold wordLeft at hcut ⊢
  change datumStringPass M xfer roots conj keep positive d lxfer hpc R _ xs * E * E =
    besideStr M xfer roots conj keep positive d lxfer hpc R xs.length
      (entriesOf M xfer roots conj keep positive d lxfer hpc R (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix YU YU ℂ))) *
      datumStringPass M xfer roots conj keep positive d lxfer hpc R _ xs * E at hcut
  rw [besideStr_entries_leftMulR_kron, Matrix.mul_assoc, hee] at hcut
  set w := (wC U V).submatrix (wA V U) (wA U V)
  have hl : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix YV YV ℂ)) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w) * (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix YU YU ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hk : (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix YV YV ℂ)) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w) =
      leftMulR (frobRegAlg R) f ⊗ₖ w := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hs : numRightString M xfer roots conj keep positive d lxfer hpc R xs.length f ⊗ₖ w =
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix Sx Sx ℂ)) ⊗ₖ w) *
        (numRightString M xfer roots conj keep positive d lxfer hpc R xs.length f ⊗ₖ (1 : Matrix YU YU ℂ)) := by
    rw [Matrix.one_kronecker_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hl, hk, besideStr_entries_leftMulR_kron, hs, ← kronOne_mul_kronOne, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ E E, hee, hP]
  simp only [Matrix.mul_assoc] at hcut ⊢
  rw [← hcut]

end Cross

end SymPlGH.Paper.Section15Steps
