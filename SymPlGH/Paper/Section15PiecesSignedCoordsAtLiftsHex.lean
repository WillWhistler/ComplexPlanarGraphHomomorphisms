module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLifts
public import SymPlGH.Paper.Section15PiecesCalcAdjoint
public import SymPlGH.Paper.Section15PiecesLiftGenerators

/-!
# The passages of two words of lifts, made letter by letter

The proof of Lemma 15.72 (*the calculus of the lifts*): the passage `c_{U,V}` of the lifts of two words is made
factor by factor in the first word (the hexagon), and every map of the calculus of the lifts at a cut commutes with
the passages of words, `c_{U′,V} (g ⊗_𝒩 1_V) = (1_V ⊗_𝒩 g) c_{U,V}`.

* `wordCrossB U V`: the passage of the bundles of `U` through those of `V`, on the concatenations;
* `wordCrossB_append_left`: the hexagon in the first word, for the bundles;
* `liftWordCross_append_left`: **the hexagon in the first word**, `c_{U₁ U₂, V} = (c_{U₁,V} ⊗_𝒩 1)(1 ⊗_𝒩 c_{U₂,V})`;
* `liftWordCross_natural`: **the passages of words are natural** in maps of the lifts.

Paper: Lemmas 15.57, 15.67 and 15.75; the proof of Lemma 15.72.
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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wC" => wordCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wA" => wordAppend M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wAs" => wordAssoc M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wT" => wordTensor M xfer roots conj keep positive d hpc

/-! ### The passages of the bundles of words, on the concatenations -/

section Bundles

/-- **The passage of the bundles of `U` through those of `V`**, on the coordinates of the concatenations. -/
def wordCrossB (U V : List LO) : Matrix (WL (V ++ U)) (WL (U ++ V)) ℂ :=
  (wC U V).submatrix (wA V U) (wA U V)

theorem wordAppend_wordAssoc_symm (U V W : List LO) (y : WL (U ++ (V ++ W))) :
    wA (U ++ V) W ((wAs U V W).symm y) = ((wA U V).symm ((wA U (V ++ W) y).1, (wA V W (wA U (V ++ W) y).2).1),
      (wA V W (wA U (V ++ W) y).2).2) := by
  have h := wordAppend_wordAssoc M xfer roots conj keep positive d hpc U V W ((wAs U V W).symm y)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  simp

/-- **The hexagon in the first word, for the bundles**: `c_{U₁ U₂, V} = (c_{U₁,V} ⊗ 1)(1 ⊗ c_{U₂,V})`, regrouped. -/
theorem wordCrossB_append_left (U₁ U₂ V : List LO) :
    wordCrossB M xfer roots conj keep positive d hpc (U₁ ++ U₂) V =
      (wT (wordCrossB M xfer roots conj keep positive d hpc U₁ V) (1 : Matrix (WL U₂) (WL U₂) ℂ)).submatrix
          (wAs V U₁ U₂).symm id *
        (wT (1 : Matrix (WL U₁) (WL U₁) ℂ) (wordCrossB M xfer roots conj keep positive d hpc U₂ V)).submatrix
          (wAs U₁ V U₂) (wAs U₁ U₂ V) := by
  ext x y
  obtain ⟨⟨v, u⟩, rfl⟩ := (wA V (U₁ ++ U₂)).symm.surjective x
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := (wA U₁ U₂).symm.surjective u
  obtain ⟨⟨a, v'⟩, rfl⟩ := (wA (U₁ ++ U₂) V).symm.surjective y
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (wA U₁ U₂).symm.surjective a
  simp only [wordCrossB, wordTensor, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Function.comp_apply, id]
  rw [wordCross_append_prodPass, Equiv.apply_symm_apply, Equiv.apply_symm_apply, reindexPass_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, prodPass_apply]
  rw [← Equiv.sum_comp (wA (U₁ ++ V) U₂).symm, Fintype.sum_prod_type, ← Equiv.sum_comp (wA U₁ V).symm,
    Fintype.sum_prod_type]
  simp only [wordAppend_wordAssoc, wordAppend_wordAssoc_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    Matrix.one_apply, mul_one, one_mul, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

end Bundles

/-! ### The hexagon for the lifts -/

section Lift

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWC" => liftWordCross M xfer roots conj keep positive d hpc (k := k)

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem one_kron_submatrix_prodMap {A A' B B' : Type} (X : Matrix A' B' ℂ) (e : A → A') (e' : B → B') :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X).submatrix (Prod.map id e) (Prod.map id e') =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X.submatrix e e' := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rfl

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem one_kron_submatrix_prodMap_left {A A' B : Type} (X : Matrix A' B ℂ) (e : A → A') :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X).submatrix (Prod.map id e) id =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X.submatrix e id := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rfl

/-- `1_U ⊗_𝒩 (1 ⊗ Y) = 1 ⊗ (1_U ⊗ Y)`. -/
theorem liftWordProd_one_kron_word {U V V' : List LO} (Y : Matrix (WL V') (WL V) ℂ) :
    LWP (1 : Matrix (LL k U) (LL k U) ℂ) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Y) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wT (1 : Matrix (WL U) (WL U) ℂ) Y := by
  rw [← liftWordProd_one_kron_both M xfer roots conj keep positive d lxfer hpc R, Matrix.one_kronecker_one]

/-- **The hexagon in the first word**: the passage of a concatenation through a word is the passage of the first
factor, then of the second, `c_{U₁ U₂, V} = (c_{U₁,V} ⊗_𝒩 1_{U₂})(1_{U₁} ⊗_𝒩 c_{U₂,V})`, regrouped. -/
theorem liftWordCross_append_left (U₁ U₂ V : List LO) :
    LWC (U₁ ++ U₂) V =
      (LWP (LWC U₁ V) (1 : Matrix (LL k U₂) (LL k U₂) ℂ)).submatrix (Prod.map id (wAs V U₁ U₂).symm) id *
        (LWP (1 : Matrix (LL k U₁) (LL k U₁) ℂ) (LWC U₂ V)).submatrix (Prod.map id (wAs U₁ V U₂))
          (Prod.map id (wAs U₁ U₂ V)) := by
  rw [liftWordCross_eq, liftWordCross_eq, liftWordCross_eq, liftWordProd_one_kron_one, liftWordProd_one_kron_word,
    one_kron_submatrix_prodMap, one_kron_submatrix_prodMap_left, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  congr 1
  exact wordCrossB_append_left M xfer roots conj keep positive d hpc U₁ U₂ V

/-! ### The passages of words are natural -/

/-- **A map of the lifts passed by the lift of every object of grade zero**: `c_{U′,Z} (g ⊗_𝒩 1_Z) = (1_Z ⊗_𝒩 g)
c_{U,Z}`. -/
def LiftPassed {U U' : List LO} (g : Matrix (LL k U') (LL k U) ℂ) : Prop :=
  ∀ Z : LO, LWC U' [Z] * LWP g (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ) =
    LWP (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ) g * LWC U [Z]

theorem liftWordCross_nil_left_natural {U U' : List LO} (g : Matrix (LL k U') (LL k U) ℂ) :
    LWC [] U' * LWP (1 : Matrix (LL k []) (LL k []) ℂ) g = LWP g (1 : Matrix (LL k []) (LL k []) ℂ) * LWC [] U := by
  rw [liftWordProd_nil_left]
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [liftWordCross_eq, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, wordCross,
    Matrix.of_apply, Fintype.sum_prod_type, liftWordProd_one_right_apply, Matrix.one_apply, wordAppend_nil_apply]
  rw [Finset.sum_congr rfl fun x₁ _ => (Equiv.sum_comp (wA U []).symm _).symm]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply, wordL_nil_eq, ite_true, ite_mul, mul_ite, one_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, sum_wordL_nil]

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem submatrix_prodMap_symm {α α' β β' : Type} (A : Matrix (Fin k × α') (Fin k × β') ℂ) (e : α ≃ α') (f : β ≃ β') :
    (A.submatrix (Prod.map id e) (Prod.map id f)).submatrix (Prod.map id e.symm) (Prod.map id f.symm) = A := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem submatrix_prodMap_mul_id {α α' β β' γ : Type} [Fintype β] [Fintype β'] (A : Matrix α' (Fin k × β') ℂ)
    (B : Matrix (Fin k × β') γ ℂ) (r : α → α') (e : β ≃ β') :
    A.submatrix r (Prod.map id e) * B.submatrix (Prod.map id e) id = (A * B).submatrix r id :=
  (Matrix.submatrix_mul A B r (Prod.map id e) id (Equiv.prodCongr (Equiv.refl (Fin k)) e).bijective).symm

/-- A passage of a one-letter word through a word passed: `c_{Z,U′} (1_Z ⊗_𝒩 g) = (g ⊗_𝒩 1_Z) c_{Z,U}`. -/
theorem liftWordCross_single_natural {U U' : List LO} {g : Matrix (LL k U') (LL k U) ℂ}
    (hg : LiftPassed M xfer roots conj keep positive d lxfer hpc R g) (Z : LO) :
    LWC [Z] U' * LWP (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ) g = LWP g (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ) * LWC [Z] U := by
  have h1 := liftWordCross_symm M xfer roots conj keep positive d lxfer hpc (k := k) U' [Z]
  have h2 := liftWordCross_symm M xfer roots conj keep positive d lxfer hpc (k := k) [Z] U
  calc LWC [Z] U' * LWP (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ) g
      = LWC [Z] U' * LWP (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ) g * (LWC U [Z] * LWC [Z] U) := by rw [h2, Matrix.mul_one]
    _ = LWC [Z] U' * (LWC U' [Z] * LWP g (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ)) * LWC [Z] U := by
        rw [hg Z]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **A word passed by a map**: `c_{V,U′} (1_V ⊗_𝒩 g) = (g ⊗_𝒩 1_V) c_{V,U}` for a map `g` passed by the lift of every
object of grade zero. -/
theorem liftWordCross_natural_left {U U' : List LO} {g : Matrix (LL k U') (LL k U) ℂ}
    (hg : LiftPassed M xfer roots conj keep positive d lxfer hpc R g) :
    ∀ V : List LO, LWC V U' * LWP (1 : Matrix (LL k V) (LL k V) ℂ) g = LWP g (1 : Matrix (LL k V) (LL k V) ℂ) * LWC V U
  | [] => liftWordCross_nil_left_natural M xfer roots conj keep positive d lxfer hpc R g
  | Z :: V => by
    have ih := liftWordCross_natural_left hg V
    have hZ := liftWordCross_single_natural M xfer roots conj keep positive d lxfer hpc R hg Z
    have hc : ∀ X : List LO, LWC (Z :: V) X =
        @HMul.hMul (Matrix (LL k (X ++ (Z :: V))) (LL k (Z :: (X ++ V))) ℂ)
          (Matrix (LL k (Z :: (X ++ V))) (LL k ((Z :: V) ++ X)) ℂ) (Matrix (LL k (X ++ (Z :: V))) (LL k ((Z :: V) ++ X)) ℂ)
          _ ((LWP (LWC [Z] X) (1 : Matrix (LL k V) (LL k V) ℂ)).submatrix (Prod.map id (wAs X [Z] V).symm) id)
          (LWP (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ) (LWC V X)) := by
      intro X
      have h := liftWordCross_append_left M xfer roots conj keep positive d lxfer hpc R [Z] V X
      rwa [submatrix_wordAssoc_single] at h
    have hm := liftWordProd_one_mid_assoc M xfer roots conj keep positive d lxfer hpc R (U := [Z]) (W := V) g
    rw [submatrix_wordAssoc_single] at hm
    have hr := liftWordProd_one_right_assoc M xfer roots conj keep positive d lxfer hpc R (V := [Z]) (W := V) g
    have hr' : LWP g (1 : Matrix (LL k (Z :: V)) (LL k (Z :: V)) ℂ) =
        (LWP (LWP g (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ)) (1 : Matrix (LL k V) (LL k V) ℂ)).submatrix
          (Prod.map id (wAs U' [Z] V).symm) (Prod.map id (wAs U [Z] V).symm) := by
      rw [hr, submatrix_prodMap_symm]
    have s1 := (liftWordProd_one_mul M xfer roots conj keep positive d lxfer hpc R (U := [Z]) (LWC V U')
      (LWP (1 : Matrix (LL k V) (LL k V) ℂ) g)).symm
    rw [ih, liftWordProd_one_mul, ← hm] at s1
    have s2 : LWP (LWC [Z] U') (1 : Matrix (LL k V) (LL k V) ℂ) *
        LWP (LWP (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ) g) (1 : Matrix (LL k V) (LL k V) ℂ) =
        LWP (LWP g (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ)) (1 : Matrix (LL k V) (LL k V) ℂ) *
          LWP (LWC [Z] U) (1 : Matrix (LL k V) (LL k V) ℂ) := by
      rw [← liftWordProd_mul_one, hZ, liftWordProd_mul_one]
    rw [hc U', hc U, liftWordProd_cons_left M xfer roots conj keep positive d lxfer hpc R Z (U := V) g, hr', Matrix.mul_assoc, s1, ← Matrix.mul_assoc,
      SymPlGH.Tensor.Symmetry.submatrix_id_mul, s2, ← Matrix.mul_assoc, submatrix_prodMap_mul_id]

/-- **The passages of words are natural** in a map passed by the lift of every object of grade zero:
`c_{U′,V} (g ⊗_𝒩 1_V) = (1_V ⊗_𝒩 g) c_{U,V}`. -/
theorem liftWordCross_natural {U U' : List LO} {g : Matrix (LL k U') (LL k U) ℂ}
    (hg : LiftPassed M xfer roots conj keep positive d lxfer hpc R g) (V : List LO) :
    LWC U' V * LWP g (1 : Matrix (LL k V) (LL k V) ℂ) = LWP (1 : Matrix (LL k V) (LL k V) ℂ) g * LWC U V := by
  have h := liftWordCross_natural_left M xfer roots conj keep positive d lxfer hpc R hg V
  have h1 := liftWordCross_symm M xfer roots conj keep positive d lxfer hpc (k := k) U' V
  have h2 := liftWordCross_symm M xfer roots conj keep positive d lxfer hpc (k := k) U V
  calc LWC U' V * LWP g (1 : Matrix (LL k V) (LL k V) ℂ)
      = LWC U' V * LWP g (1 : Matrix (LL k V) (LL k V) ℂ) * (LWC V U * LWC U V) := by rw [h2, Matrix.mul_one]
    _ = LWC U' V * (LWC V U' * LWP (1 : Matrix (LL k V) (LL k V) ℂ) g) * LWC U V := by
        rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_assoc, liftWordCross_symm M xfer roots conj keep positive d lxfer hpc V U', Matrix.one_mul]

end Lift

end SymPlGH.Paper.Section15Steps
