module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBalanced
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimCat
public import SymPlGH.Evaluation.Odd.Structure.DatumComplex
public import SymPlGH.Evaluation.Odd.Chains.BalancedIso
public import SymPlGH.Evaluation.Odd.Chains.CyclicTrace
public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimHom

/-!
# The opened tensor product is the balanced product of bimodules (Lemma 13.25 and Section 43)

Lemma 13.25 (the tensor rule of opened maps), Section 43 (the balanced product, its unitary identifications
suppressed).

* `jt_mapRing`: the multiplication map read through a ring map is the multiplication map of the read
  algebra and passage.
* `RecordDatum.wordJt_coisometry`: the complex reading of `wordJt u u'` is a coisometry: the reference
  algebra is special (`Laws.specialDaggerFrobenius`) and the word passages are unitary
  (`wordPassage_cinv_eq_adj`).
* `wordJtC_balanced`, `wordJtC_left`, `wordJtC_right`: it is balanced and carries the outer actions, for
  every element of the reference (by linearity from the left multiplications).
* `refAlgebra_bijective`, `refFrobenius_tau`: the reference acts regularly on its coordinates, so its
  Frobenius trace is the matrix trace; `card_eq_trace_balancing`: the balanced product of `F(u)` and
  `F(u')` has the dimension of `F(u u')`.
* `openedTensorIso u u' : F(u) ⊗ F(u') ≅ F(u u')` in `BimCat`, with the adjoint as inverse
  (`Chains.BimCat.isoOfCoisometry`), and `openedHom_otensor`: the reading of `f ⊗ g` is
  `J (f ⊗ g) J†`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

section Map

variable {𝕜 𝕜' : Type} [CommRing 𝕜] [CommRing 𝕜'] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- Mapping a ring homomorphism over right multiplication is right multiplication in the mapped
algebra. -/
theorem rightMulR_mapRing_generic (f : 𝕜 →+* 𝕜') (A : RegAlgebra Λ 𝕜) (z : Λ → 𝕜) :
    (rightMulR A z).map f = rightMulR (A.mapRing f) (fun i => f (z i)) := by
  ext i a
  simp [rightMulR, RegAlgebra.mapRing]

/-- Mapping a ring homomorphism over the right action through a passage is the right action in the
mapped data. -/
theorem passRightAct_mapRing (f : 𝕜 →+* 𝕜') (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (z : Λ → 𝕜) :
    (passRightAct A P z).map f = passRightAct (A.mapRing f) (P.mapRing f) (fun i => f (z i)) := by
  have hk : ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z).map f = (1 : Matrix Y Y 𝕜') ⊗ₖ (rightMulR A z).map f := by
    ext ⟨y, s⟩ ⟨y', s'⟩
    simp only [Matrix.map_apply, kroneckerMap_apply, Matrix.one_apply, map_mul]
    split_ifs <;> simp
  rw [passRightAct, passRightAct, Matrix.map_mul, Matrix.map_mul, hk, rightMulR_mapRing_generic]
  rfl

omit [Fintype Y'] in
/-- Mapping a ring homomorphism over the tensorator is the tensorator of the mapped data. -/
theorem jt_mapRing (f : 𝕜 →+* 𝕜') (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) :
    (jt A P Y').map f = jt (A.mapRing f) (P.mapRing f) Y' := by
  ext p q
  simp only [jt, Matrix.map_apply, Matrix.of_apply, map_mul]
  have h := congrFun (congrFun (passRightAct_mapRing f A P (Pi.single q.2.1 1)) (p.1, p.2.1)) q.1
  rw [Matrix.map_apply] at h
  rw [h]
  congr 2
  · funext i; by_cases hi : i = q.2.1
    · subst hi; simp
    · simp [hi]
  · split_ifs <;> simp

end Map

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The complex reading of the multiplication map of two words is a coisometry.** -/
theorem wordJt_coisometry (u u' : List (Fin R.letters)) :
    (wordJt laws u u').map L.complexEmbedding * ((wordJt laws u u').map L.complexEmbedding)ᴴ = 1 := by
  set f : L.K →+* ℂ := L.complexEmbedding
  have hA : ((R.regAlgebra laws).mapRing f).mul * (((R.regAlgebra laws).mapRing f).mul)ᴴ = 1 :=
    laws.specialDaggerFrobenius.special
  have hP : ((wordPassage (R.refPassage laws) u).mapRing f).cinv = (((wordPassage (R.refPassage laws) u).mapRing f).c)ᴴ := by
    change (wordPassage (R.refPassage laws) u).cinv.map f = ((wordPassage (R.refPassage laws) u).c.map f)ᴴ
    rw [wordPassage_cinv_eq_adj laws u, laws.map_adj]
  have hJ := jt_mul_conjTranspose (Y' := WordIdx R.letterDim u') _ _ hA hP
  rw [wordJt, ← Matrix.submatrix_map, jt_mapRing]
  set J := jt ((R.regAlgebra laws).mapRing f) ((wordPassage (R.refPassage laws) u).mapRing f) (WordIdx R.letterDim u')
  have e : J.submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')) id =
      J.submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')) (Equiv.refl _) := rfl
  rw [e, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hJ, Matrix.submatrix_one_equiv]

/-- Reindexing the coordinates of a word does not change `A ⊗ 1`. -/
theorem kron_one_submatrix_equiv {Λ X X' : Type} [Fintype Λ] [DecidableEq Λ] [DecidableEq X] [DecidableEq X']
    (A : Matrix Λ Λ L.K) (σ : X ≃ X') :
    (A ⊗ₖ (1 : Matrix X' X' L.K)).submatrix (Equiv.prodCongr (Equiv.refl Λ) σ) (Equiv.prodCongr (Equiv.refl Λ) σ) =
      A ⊗ₖ (1 : Matrix X X L.K) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp [Matrix.one_apply, σ.injective.eq_iff]

/-- **`wordJt` is balanced.** -/
theorem wordJt_balanced (u u' : List (Fin R.letters)) (x : R.Reg → L.K) :
    wordJt laws u u' * (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) x ⊗ₖ
      (1 : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim u') L.K)) =
    wordJt laws u u' * ((1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) ⊗ₖ
      (R.leftMul x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u') (WordIdx R.letterDim u') L.K))) := by
  have h := jt_balanced (Y' := WordIdx R.letterDim u') (R.regAlgebra laws) (R.regAlgebra_assoc laws)
    (wordPassage (R.refPassage laws) u) x
  have h' := congrArg (fun M => M.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u u')) id) h
  exact h'

/-- **`wordJt` carries left multiplication.** -/
theorem wordJt_left (u u' : List (Fin R.letters)) (x : R.Reg → L.K) :
    wordJt laws u u' * ((R.leftMul x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) ⊗ₖ
      (1 : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim u') L.K)) =
    (R.leftMul x ⊗ₖ (1 : Matrix (WordIdx R.letterDim (u ++ u')) (WordIdx R.letterDim (u ++ u')) L.K)) *
      wordJt laws u u' := by
  have h := jt_left (Y' := WordIdx R.letterDim u') (R.regAlgebra laws) (R.regAlgebra_assoc laws)
    (wordPassage (R.refPassage laws) u) (R.passLeft_wordPassage laws u) x
  have h' := congrArg (fun M => M.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u u')) id) h
  rw [wordJt, ← kron_one_submatrix_equiv (R.leftMul x) (appendEquiv R.letterDim u u')]
  have e : (jt (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u')).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u u')) id =
      (jt (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u')).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u u')) (Equiv.refl _) := rfl
  rw [e, Matrix.submatrix_mul_equiv]
  exact h'

/-- **`wordJt` carries the right action of the second word to that of the joined word.** -/
theorem wordJt_right (u u' : List (Fin R.letters)) (x : R.Reg → L.K) :
    wordJt laws u u' * ((1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) ⊗ₖ
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u') x) =
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (u ++ u')) x * wordJt laws u u' := by
  have h := jt_right (R.regAlgebra laws) (R.regAlgebra_assoc laws) (wordPassage (R.refPassage laws) u)
    (wordPassage (R.refPassage laws) u') (R.passLeft_wordPassage laws u') x
  have h' := congrArg (fun M => M.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u u')) id) h
  rw [R.passRightAct_append laws, wordJt]
  have e : (jt (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u')).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u u')) id =
      (jt (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u')).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u u')) (Equiv.refl _) := rfl
  rw [e, Matrix.submatrix_mul_equiv]
  exact h'

omit laws in
/-- The complex image of a Kronecker product is the Kronecker product of the images. -/
theorem kron_map {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (M : Matrix A B L.K) (N : Matrix C D L.K) :
    (M ⊗ₖ N).map L.complexEmbedding = M.map L.complexEmbedding ⊗ₖ N.map L.complexEmbedding := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp [Matrix.kroneckerMap_apply]

omit laws in
/-- The complex image of the identity is the identity. -/
theorem one_map {A : Type} [DecidableEq A] : (1 : Matrix A A L.K).map L.complexEmbedding = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- The complex reading of the multiplication map of two words. -/
abbrev wordJtC (u u' : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim (u ++ u'))
      ((R.Reg × WordIdx R.letterDim u) × (R.Reg × WordIdx R.letterDim u')) ℂ :=
  (wordJt laws u u').map L.complexEmbedding

/-- The complex word tensorator is balanced for complex left multiplications. -/
theorem wordJtC_balanced_gen (u u' : List (Fin R.letters)) (x : R.Reg → L.K) :
    R.wordJtC laws u u' * (R.openedRight laws u (R.leftMulC x) ⊗ₖ
      (1 : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim u') ℂ)) =
    R.wordJtC laws u u' * ((1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ) ⊗ₖ
      (R.leftMulC x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u') (WordIdx R.letterDim u') ℂ))) := by
  have h := congrArg (fun M => M.map L.complexEmbedding) (R.wordJt_balanced laws u u' x)
  simp only [Matrix.map_mul, kron_map, one_map] at h
  rw [openedRight_leftMulC, leftMulC]
  exact h

/-- The complex word tensorator intertwines the left actions of complex left multiplications. -/
theorem wordJtC_left_gen (u u' : List (Fin R.letters)) (x : R.Reg → L.K) :
    R.wordJtC laws u u' * ((R.leftMulC x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) ⊗ₖ
      (1 : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim u') ℂ)) =
    (R.leftMulC x ⊗ₖ (1 : Matrix (WordIdx R.letterDim (u ++ u')) (WordIdx R.letterDim (u ++ u')) ℂ)) *
      R.wordJtC laws u u' := by
  have h := congrArg (fun M => M.map L.complexEmbedding) (R.wordJt_left laws u u' x)
  simp only [Matrix.map_mul, kron_map, one_map] at h
  rw [leftMulC]
  exact h

/-- The complex word tensorator intertwines the opened right actions of complex left
multiplications. -/
theorem wordJtC_right_gen (u u' : List (Fin R.letters)) (x : R.Reg → L.K) :
    R.wordJtC laws u u' * ((1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ) ⊗ₖ
      R.openedRight laws u' (R.leftMulC x)) =
    R.openedRight laws (u ++ u') (R.leftMulC x) * R.wordJtC laws u u' := by
  have h := congrArg (fun M => M.map L.complexEmbedding) (R.wordJt_right laws u u' x)
  simp only [Matrix.map_mul, kron_map, one_map] at h
  rw [openedRight_leftMulC, openedRight_leftMulC]
  exact h

/-- On the reference algebra, the complex word tensorator is balanced. -/
theorem wordJtC_balanced (u u' : List (Fin R.letters)) {a : Matrix R.Reg R.Reg ℂ} (ha : a ∈ R.refAlgebra laws) :
    R.wordJtC laws u u' * (R.openedRight laws u a ⊗ₖ
      (1 : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim u') ℂ)) =
    R.wordJtC laws u u' * ((1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ) ⊗ₖ
      (a ⊗ₖ (1 : Matrix (WordIdx R.letterDim u') (WordIdx R.letterDim u') ℂ))) := by
  change a ∈ Submodule.span ℂ (Set.range R.leftMulC) at ha
  induction ha using Submodule.span_induction with
  | mem y hy => obtain ⟨x, rfl⟩ := hy; exact R.wordJtC_balanced_gen laws u u' x
  | zero => simp [openedRight_zero]
  | add y z _ _ h1 h2 =>
    rw [openedRight_add, Matrix.add_kronecker, Matrix.mul_add, h1, h2, Matrix.add_kronecker,
      Matrix.kronecker_add, Matrix.mul_add]
  | smul c y _ h1 =>
    rw [openedRight_smul, Matrix.smul_kronecker, Matrix.mul_smul, h1, Matrix.smul_kronecker,
      Matrix.kronecker_smul, Matrix.mul_smul]

/-- On the reference algebra, the complex word tensorator intertwines the left actions. -/
theorem wordJtC_left (u u' : List (Fin R.letters)) {a : Matrix R.Reg R.Reg ℂ} (ha : a ∈ R.refAlgebra laws) :
    R.wordJtC laws u u' * ((a ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) ⊗ₖ
      (1 : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim u') ℂ)) =
    (a ⊗ₖ (1 : Matrix (WordIdx R.letterDim (u ++ u')) (WordIdx R.letterDim (u ++ u')) ℂ)) *
      R.wordJtC laws u u' := by
  change a ∈ Submodule.span ℂ (Set.range R.leftMulC) at ha
  induction ha using Submodule.span_induction with
  | mem y hy => obtain ⟨x, rfl⟩ := hy; exact R.wordJtC_left_gen laws u u' x
  | zero => simp
  | add y z _ _ h1 h2 =>
    rw [Matrix.add_kronecker, Matrix.add_kronecker, Matrix.mul_add, h1, h2, Matrix.add_kronecker, Matrix.add_mul]
  | smul c y _ h1 =>
    rw [Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.mul_smul, h1, Matrix.smul_kronecker, Matrix.smul_mul]

/-- On the reference algebra, the complex word tensorator intertwines the opened right actions. -/
theorem wordJtC_right (u u' : List (Fin R.letters)) {a : Matrix R.Reg R.Reg ℂ} (ha : a ∈ R.refAlgebra laws) :
    R.wordJtC laws u u' * ((1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ) ⊗ₖ
      R.openedRight laws u' a) =
    R.openedRight laws (u ++ u') a * R.wordJtC laws u u' := by
  change a ∈ Submodule.span ℂ (Set.range R.leftMulC) at ha
  induction ha using Submodule.span_induction with
  | mem y hy => obtain ⟨x, rfl⟩ := hy; exact R.wordJtC_right_gen laws u u' x
  | zero => simp [openedRight_zero]
  | add y z _ _ h1 h2 =>
    rw [openedRight_add, Matrix.kronecker_add, Matrix.mul_add, h1, h2, openedRight_add, Matrix.add_mul]
  | smul c y _ h1 =>
    rw [openedRight_smul, Matrix.kronecker_smul, Matrix.mul_smul, h1, openedRight_smul, Matrix.smul_mul]

/-- An element of the reference is the left multiplication by its value at the unit. -/
theorem refAlgebra_eq_leftMulR {a : Matrix R.Reg R.Reg ℂ} (ha : a ∈ R.refAlgebra laws) :
    a = leftMulR (R.regC laws) (a *ᵥ R.unitVecC) := by
  change a ∈ Submodule.span ℂ (Set.range R.leftMulC) at ha
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    rw [leftMulC_mulVec_unit laws]
    ext i b
    simp [leftMulC, leftMulR, RegAlgebra.mapRing, regAlgebra, leftMul_apply, map_sum, map_mul]
  | zero => ext i b; simp [leftMulR]
  | add y z _ _ h1 h2 =>
    conv_lhs => rw [h1, h2]
    ext i b
    simp [leftMulR, Matrix.add_mulVec, mul_add, Finset.sum_add_distrib]
  | smul c y _ h1 =>
    conv_lhs => rw [h1]
    ext i b
    simp [leftMulR, Matrix.smul_mulVec, Finset.mul_sum, mul_left_comm]

/-- **The reference acts regularly on its coordinates**: `a ↦ a 1` is a bijection onto `ℂ^R`. -/
theorem refAlgebra_bijective :
    Function.Bijective fun a : R.refAlgebra laws => (a : Matrix R.Reg R.Reg ℂ) *ᵥ R.unitVecC := by
  constructor
  · intro a b h
    apply Subtype.ext
    rw [R.refAlgebra_eq_leftMulR laws a.2, R.refAlgebra_eq_leftMulR laws b.2]
    exact congrArg _ h
  · intro v
    have hmem : (∑ i, v i • R.leftMulC (Pi.single i 1)) ∈ R.refAlgebra laws :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    refine ⟨⟨_, hmem⟩, ?_⟩
    change (∑ i, v i • R.leftMulC (Pi.single i 1)) *ᵥ R.unitVecC = v
    rw [Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, leftMulC_mulVec_unit laws]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [vecC]
    · intro b _ hb
      have : (Pi.single b (1 : L.K) : R.Reg → L.K) j = 0 := Pi.single_eq_of_ne (Ne.symm hb) _
      simp [vecC, this]
    · simp

/-- The trace form of the reference Frobenius algebra is the matrix trace. -/
theorem refFrobenius_tau (a : R.refAlgebra laws) :
    (R.refFrobenius laws).τ a = (a : Matrix R.Reg R.Reg ℂ).trace :=
  Chains.RefFrobenius.tau_eq_matrix_trace _ _ (R.refAlgebra_bijective laws) a

/-- **The dimension of the balanced product of two opened words** is the dimension of the joined word. -/
theorem card_eq_trace_balancing (u u' : List (Fin R.letters)) :
    (Fintype.card (R.Reg × WordIdx R.letterDim (u ++ u')) : ℂ) =
      ((R.openedBimodule laws u).balancing (R.openedBimodule laws u') (R.refFrobenius laws).toSeparability).trace := by
  rw [Chains.RefBimodule.trace_balancing_of_free_left _ _ _ (Fintype.card (WordIdx R.letterDim u') : ℂ)]
  · change (Fintype.card (R.Reg × WordIdx R.letterDim (u ++ u')) : ℂ) =
      Fintype.card (WordIdx R.letterDim u') * Fintype.card (R.Reg × WordIdx R.letterDim u)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_congr (appendEquiv R.letterDim u u'), Fintype.card_prod]
    push_cast; ring
  · intro a
    change ((a : Matrix R.Reg R.Reg ℂ) ⊗ₖ (1 : Matrix (WordIdx R.letterDim u') (WordIdx R.letterDim u') ℂ)).trace = _
    rw [Matrix.trace_kronecker, Matrix.trace_one, refFrobenius_tau]
    ring

/-- **(d4) The opened word of a joined word is the balanced product of the opened words**, by the
unitary `J = wordJtC · E` (multiplication on the balanced range). -/
def openedTensorIso (u u' : List (Fin R.letters)) :
    Chains.BimCat.tensorObj (R.openedObj laws u) (R.openedObj laws u') ≅ R.openedObj laws (u ++ u') :=
  Chains.BimCat.isoOfCoisometry (R.openedObj laws u) (R.openedObj laws u') (R.openedObj laws (u ++ u'))
    (R.wordJtC laws u u') (fun a => R.wordJtC_balanced laws u u' a.2) (fun a => R.wordJtC_left laws u u' a.2)
    (fun b => R.wordJtC_right laws u u' (MulOpposite.unop b).2) (R.wordJt_coisometry laws u u')
    (R.card_eq_trace_balancing laws u u')

/-- `wordJtC` on the coordinates of the objects. -/
abbrev jtB (u u' : List (Fin R.letters)) :
    Matrix (R.openedObj laws (u ++ u')).bim.ι ((R.openedObj laws u).bim.ι × (R.openedObj laws u').bim.ι) ℂ :=
  R.wordJtC laws u u'

/-- The matrix of the opened tensor isomorphism is the word tensorator times the balancing
projection. -/
theorem mat_tensorIso_hom (u u' : List (Fin R.letters)) :
    Chains.BimCat.mat (R.openedTensorIso laws u u').hom =
      R.jtB laws u u' * (Chains.BimCat.bc (R.openedObj laws u) (R.openedObj laws u')).E := rfl

/-- The word tensorator absorbs the balancing projection of the balanced product. -/
theorem wordJtC_mul_balancing (u u' : List (Fin R.letters)) :
    R.jtB laws u u' * (R.openedObj laws u).bim.balancing (R.openedObj laws u').bim
      (R.refFrobenius laws).toSeparability = R.jtB laws u u' :=
  (R.openedObj laws u).bim.mul_balancing_of_balanced (R.openedObj laws u').bim _ _
    (fun a => R.wordJtC_balanced laws u u' a.2)

/-- **(d4), the tensor of maps**: the reading of the opened tensor product of two opened bimodule maps
is `J (f ⊗ g) J†`. -/
theorem openedHom_otensor {u v u' v' : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap u' v'}
    (hf : R.OBimod laws f) (hg : R.OBimod laws g) :
    R.openedHom laws (otensor laws f g) (obimod_otensor hf hg) =
      (R.openedTensorIso laws u u').inv ≫ (R.openedHom laws f hf ⊗ₘ R.openedHom laws g hg) ≫
        (R.openedTensorIso laws v v').hom := by
  apply Chains.BimHom.ext
  rw [show Chains.BimHom.mat (R.openedHom laws (otensor laws f g) (obimod_otensor hf hg)) =
    R.unitValC laws (otensor laws f g) from rfl]
  change _ = Chains.BimCat.mat ((R.openedTensorIso laws u u').inv ≫ (R.openedHom laws f hf ⊗ₘ R.openedHom laws g hg) ≫
      (R.openedTensorIso laws v v').hom)
  rw [Chains.BimCat.mat_comp, Chains.BimCat.mat_comp]
  rw [Chains.BimCat.mat_tensorHom', openedHom_mat, openedHom_mat,
    show Chains.BimCat.mat (R.openedTensorIso laws u u').inv = (Chains.BimCat.mat (R.openedTensorIso laws u u').hom)ᴴ from rfl,
    mat_tensorIso_hom, mat_tensorIso_hom]
  unfold Chains.BimCat.tmat
  set Tu := R.jtB laws u u'
  set Tv := R.jtB laws v v'
  set Eu := (Chains.BimCat.bc (R.openedObj laws u) (R.openedObj laws u')).E
  set Ev := (Chains.BimCat.bc (R.openedObj laws v) (R.openedObj laws v')).E
  have hEu : Eu * Euᴴ = (R.openedObj laws u).bim.balancing (R.openedObj laws u').bim
      (R.refFrobenius laws).toSeparability := (Chains.BimCat.bc (R.openedObj laws u) (R.openedObj laws u')).range
  have hEv : Ev * Evᴴ = (R.openedObj laws v).bim.balancing (R.openedObj laws v').bim
      (R.refFrobenius laws).toSeparability := (Chains.BimCat.bc (R.openedObj laws v) (R.openedObj laws v')).range
  have hTu : Tu * (R.openedObj laws u).bim.balancing (R.openedObj laws u').bim
      (R.refFrobenius laws).toSeparability = Tu := R.wordJtC_mul_balancing laws u u'
  have hTv : Tv * (R.openedObj laws v).bim.balancing (R.openedObj laws v').bim
      (R.refFrobenius laws).toSeparability = Tv := R.wordJtC_mul_balancing laws v v'
  have hPTu : (R.openedObj laws u).bim.balancing (R.openedObj laws u').bim
      (R.refFrobenius laws).toSeparability * Tuᴴ = Tuᴴ := by
    have := congrArg conjTranspose hTu
    rwa [conjTranspose_mul, Chains.RefBimodule.balancing_conjTranspose] at this
  set U : Matrix (R.openedObj laws (v ++ v')).bim.ι (R.openedObj laws (u ++ u')).bim.ι ℂ :=
    R.unitValC laws (otensor laws f g) with hU
  set FG : Matrix ((R.openedObj laws v).bim.ι × (R.openedObj laws v').bim.ι)
      ((R.openedObj laws u).bim.ι × (R.openedObj laws u').bim.ι) ℂ :=
    R.unitValC laws f ⊗ₖ R.unitValC laws g with hFG
  have hcomm : U * Tu = Tv * FG := by
    have h := congrArg (fun M => M.map L.complexEmbedding) (R.atUnit_otensor_wordJt laws f g hf.2.2 hg.2.1)
    simp only [Matrix.map_mul, kron_map] at h
    exact h
  have hco : Tu * Tuᴴ = 1 := R.wordJt_coisometry laws u u'
  calc U = U * Tu * Tuᴴ := by rw [Matrix.mul_assoc, hco, Matrix.mul_one]
    _ = Tv * FG * Tuᴴ := by rw [hcomm]
    _ = Tv * (Ev * Evᴴ) * FG * (Eu * Euᴴ) * Tuᴴ := by
        rw [hEv, hTv, Matrix.mul_assoc _ (Eu * Euᴴ), hEu, hPTu]
    _ = Tv * Ev * (Evᴴ * FG * Eu) * (Tu * Eu)ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
