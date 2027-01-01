module

public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Evaluation.Odd.Record.TermRight
public import SymPlGH.Evaluation.Odd.Chains.BimCategory
public import SymPlGH.Evaluation.Odd.Fine.MatrixRefFrobenius

/-!
# The opened words of a record datum as bimodules over the reference

Lemma 13.19 (the opened object `F(u) = R ⊗ u` with the left action of `R` and the right
action through the passage), Section 43 (finite Hilbert bimodules over the reference, the category
`BimCat`).

* `RecordDatum.refAlgebra`: the reference in `ℂ`, the star subalgebra of `Matrix R.Reg R.Reg ℂ` spanned by
  the left multiplications. Its star is the conjugate transpose. The coordinates of `R` are orthonormal for
  the matrix inner product and `RecordDatum.adj` is the conjugate transpose, so the opened adjoint `oadj` is
  the adjoint of `BimCat`, the conjugate transpose in the coordinates of `R ⊗ u`.
* `RecordDatum.refFrobenius`: its special dagger Frobenius normalization (`Fine.matrixRefFrobenius`).
* `RecordDatum.openedBimodule u`: the opened word `F(u)` as a bimodule over the reference: the left action
  `a ⊗ 1`, the right action `c_u^{-1} (1 ⊗ R_x) c_u` for `a = L_x`, a `*`-representation since the passages
  are unitary and `R_x^* = R_{x^*}` (`RecordDatum.adj_rightMul_star`).
* `RecordDatum.openedObj u`: the object of `BimCat`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix MulOpposite
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- The image of a regular algebra under a ring map. -/
def RegAlgebra.mapRing {Λ : Type} [Fintype Λ] [DecidableEq Λ] {𝕜 𝕜' : Type} [CommRing 𝕜] [CommRing 𝕜']
    (f : 𝕜 →+* 𝕜') (A : RegAlgebra Λ 𝕜) : RegAlgebra Λ 𝕜' where
  mul := A.mul.map f
  unit := fun i => f (A.unit i)
  unit_mul := fun i b => by
    have h := congrArg f (A.unit_mul i b)
    simp only [map_sum, map_mul] at h
    simp only [Matrix.map_apply]
    rw [h]; split_ifs <;> simp

/-- The image of a reference passage under a ring map. -/
def RefPassage.mapRing {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] {𝕜 𝕜' : Type}
    [CommRing 𝕜] [CommRing 𝕜'] (f : 𝕜 →+* 𝕜') (P : RefPassage Λ Y 𝕜) : RefPassage Λ Y 𝕜' where
  c := P.c.map f
  cinv := P.cinv.map f
  c_cinv := by rw [← Matrix.map_mul, P.c_cinv, Matrix.map_one _ (map_zero f) (map_one f)]
  cinv_c := by rw [← Matrix.map_mul, P.cinv_c, Matrix.map_one _ (map_zero f) (map_one f)]

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws

omit laws in
/-- A vector of the reference, read in `ℂ`. -/
abbrev vecC (x : R.Reg → L.K) : R.Reg → ℂ := fun i => L.complexEmbedding (x i)

omit laws in
/-- The left multiplication by an element of the reference, read in `ℂ`. -/
def leftMulC (x : R.Reg → L.K) : Matrix R.Reg R.Reg ℂ := (R.leftMul x).map L.complexEmbedding

/-- Complex left multiplication is multiplicative. -/
theorem leftMulC_mul (x y : R.Reg → L.K) : R.leftMulC x * R.leftMulC y = R.leftMulC (R.prod x y) := by
  rw [leftMulC, leftMulC, leftMulC, ← Matrix.map_mul, leftMul_mul_leftMul laws]

/-- Complex left multiplication by the unit is the identity. -/
theorem leftMulC_unit : R.leftMulC R.unit = 1 := by
  rw [leftMulC, leftMul_unit laws, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The conjugate transpose of complex left multiplication by `x` is left multiplication by the star
of `x`. -/
theorem leftMulC_conjTranspose (x : R.Reg → L.K) : (R.leftMulC x)ᴴ = R.leftMulC (R.star x) := by
  rw [leftMulC, leftMulC, ← laws.map_adj, adj_leftMul' laws]

/-- **The reference in `ℂ`**: the complex span of the left multiplications, a star subalgebra of the
matrices on the coordinates of `R` (the star being the conjugate transpose). -/
def refAlgebra : StarSubalgebra ℂ (Matrix R.Reg R.Reg ℂ) where
  carrier := Submodule.span ℂ (Set.range R.leftMulC)
  mul_mem' {a b} ha hb := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
        rw [leftMulC_mul laws]; exact Submodule.subset_span ⟨_, rfl⟩
      | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
      | add y z _ _ h1 h2 => rw [Matrix.mul_add]; exact Submodule.add_mem _ h1 h2
      | smul c y _ h1 => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c h1
    | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
    | add y z _ _ h1 h2 => rw [Matrix.add_mul]; exact Submodule.add_mem _ h1 h2
    | smul c y _ h1 => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c h1
  one_mem' := by rw [← leftMulC_unit laws]; exact Submodule.subset_span ⟨_, rfl⟩
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ c ?_
    rw [← leftMulC_unit laws]; exact Submodule.subset_span ⟨_, rfl⟩
  star_mem' {a} ha := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, rfl⟩ := hx
      change (R.leftMulC x)ᴴ ∈ _
      rw [leftMulC_conjTranspose laws]; exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add y z _ _ h1 h2 => rw [star_add]; exact Submodule.add_mem _ h1 h2
    | smul c y _ h1 => rw [star_smul]; exact Submodule.smul_mem _ _ h1

/-- **The special dagger Frobenius normalization of the reference.** -/
def refFrobenius : Chains.RefFrobenius (R.refAlgebra laws) := Fine.matrixRefFrobenius _

/-- The reference as a regular algebra in `ℂ`. -/
abbrev regC : RegAlgebra R.Reg ℂ := (R.regAlgebra laws).mapRing L.complexEmbedding

/-- The passage of a word, in `ℂ`. -/
abbrev wordPassC (u : List (Fin R.letters)) : RefPassage R.Reg (WordIdx R.letterDim u) ℂ :=
  (wordPassage (R.refPassage laws) u).mapRing L.complexEmbedding

/-- The unit of the reference, as a complex vector. -/
abbrev unitVecC : R.Reg → ℂ := R.vecC R.unit

/-- **The right action of a matrix on the opened word**: `a ↦ c_u^{-1} (1 ⊗ R_{a 1}) c_u`, the right
multiplication by the element `a 1` transported through the passage of the word. -/
def openedRight (u : List (Fin R.letters)) (a : Matrix R.Reg R.Reg ℂ) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ :=
  passRightAct (R.regC laws) (R.wordPassC laws u) (a *ᵥ R.unitVecC)

/-- Complex left multiplication by `x` applied to the unit vector is the complex vector of `x`. -/
theorem leftMulC_mulVec_unit (x : R.Reg → L.K) : R.leftMulC x *ᵥ R.unitVecC = R.vecC x := by
  ext i
  have h := congrArg (fun v => L.complexEmbedding (v i)) (leftMul_mulVec_unit laws x)
  simpa [leftMulC, Matrix.mulVec, dotProduct, map_sum, map_mul] using h

omit laws in
/-- Right multiplication in the complexified regular algebra by the image of `z` is the image of
right multiplication by `z`. -/
theorem rightMulR_mapRing (A : RegAlgebra R.Reg L.K) (z : R.Reg → L.K) :
    rightMulR (A.mapRing L.complexEmbedding) (R.vecC z) = (rightMulR A z).map L.complexEmbedding := by
  ext i a
  simp [rightMulR, RegAlgebra.mapRing, map_sum, map_mul]

omit laws in
/-- Mapping into `ℂ` commutes with the Kronecker product with the identity on the left. -/
theorem one_kronecker_map {Y : Type} [Fintype Y] [DecidableEq Y] (M : Matrix R.Reg R.Reg L.K) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ M.map L.complexEmbedding) =
      ((1 : Matrix Y Y L.K) ⊗ₖ M).map L.complexEmbedding := by
  ext ⟨y, a⟩ ⟨y', b⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.one_apply, map_mul]
  split_ifs <;> simp

/-- The complex right action of the passage of a word at the image of `z` is the image of the right
action at `z`. -/
theorem passRightAct_vecC (u : List (Fin R.letters)) (z : R.Reg → L.K) :
    passRightAct (R.regC laws) (R.wordPassC laws u) (R.vecC z) =
      (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z).map L.complexEmbedding := by
  unfold passRightAct
  rw [rightMulR_mapRing, one_kronecker_map, Matrix.map_mul, Matrix.map_mul]
  rfl

/-- The opened right action of a word at a complex left multiplication is the image of the right
action of the passage. -/
theorem openedRight_leftMulC (u : List (Fin R.letters)) (x : R.Reg → L.K) :
    R.openedRight laws u (R.leftMulC x) =
      (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) x).map L.complexEmbedding := by
  rw [openedRight, leftMulC_mulVec_unit laws, passRightAct_vecC]

/-- The opened right action is additive. -/
theorem openedRight_add (u : List (Fin R.letters)) (a b : Matrix R.Reg R.Reg ℂ) :
    R.openedRight laws u (a + b) = R.openedRight laws u a + R.openedRight laws u b := by
  have h : rightMulR (R.regC laws) ((a + b) *ᵥ R.unitVecC) =
      rightMulR (R.regC laws) (a *ᵥ R.unitVecC) + rightMulR (R.regC laws) (b *ᵥ R.unitVecC) := by
    ext i c
    simp [rightMulR, Matrix.add_mulVec, mul_add, Finset.sum_add_distrib]
  simp only [openedRight, passRightAct, h, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]

/-- The opened right action commutes with scalar multiplication. -/
theorem openedRight_smul (u : List (Fin R.letters)) (c : ℂ) (a : Matrix R.Reg R.Reg ℂ) :
    R.openedRight laws u (c • a) = c • R.openedRight laws u a := by
  have h : rightMulR (R.regC laws) ((c • a) *ᵥ R.unitVecC) = c • rightMulR (R.regC laws) (a *ᵥ R.unitVecC) := by
    have hv : (c • a) *ᵥ R.unitVecC = c • (a *ᵥ R.unitVecC) := by
      ext j; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    ext i d
    simp only [rightMulR, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hv, Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [openedRight, passRightAct, h, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The opened right action of zero is zero. -/
theorem openedRight_zero (u : List (Fin R.letters)) : R.openedRight laws u 0 = 0 := by
  simpa using R.openedRight_smul laws u 0 0

/-- The opened right action of the identity is the identity. -/
theorem openedRight_one (u : List (Fin R.letters)) : R.openedRight laws u 1 = 1 := by
  rw [← leftMulC_unit laws, openedRight_leftMulC, R.passRightAct_unit laws,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- On the reference algebra, the opened right action is an anti-homomorphism: it sends `b a` to the
product of the actions of `a` and `b`. -/
theorem openedRight_mul {u : List (Fin R.letters)} {a b : Matrix R.Reg R.Reg ℂ}
    (ha : a ∈ R.refAlgebra laws) (hb : b ∈ R.refAlgebra laws) :
    R.openedRight laws u (b * a) = R.openedRight laws u a * R.openedRight laws u b := by
  change a ∈ Submodule.span ℂ (Set.range R.leftMulC) at ha
  change b ∈ Submodule.span ℂ (Set.range R.leftMulC) at hb
  induction ha using Submodule.span_induction with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
      rw [leftMulC_mul laws, openedRight_leftMulC, openedRight_leftMulC, openedRight_leftMulC,
        R.passRightAct_prod laws, Matrix.map_mul]
    | zero => rw [Matrix.zero_mul, openedRight_zero, Matrix.mul_zero]
    | add y z _ _ h1 h2 => rw [Matrix.add_mul, openedRight_add, openedRight_add, h1, h2, Matrix.mul_add]
    | smul c y _ h1 => rw [Matrix.smul_mul, openedRight_smul, openedRight_smul, h1, Matrix.mul_smul]
  | zero => rw [Matrix.mul_zero, openedRight_zero, Matrix.zero_mul]
  | add y z _ _ h1 h2 => rw [Matrix.mul_add, openedRight_add, openedRight_add, h1, h2, Matrix.add_mul]
  | smul c y _ h1 => rw [Matrix.mul_smul, openedRight_smul, openedRight_smul, h1, Matrix.smul_mul]

/-- On the reference algebra, the opened right action commutes with conjugate transposition. -/
theorem openedRight_star {u : List (Fin R.letters)} {a : Matrix R.Reg R.Reg ℂ} (ha : a ∈ R.refAlgebra laws) :
    R.openedRight laws u aᴴ = (R.openedRight laws u a)ᴴ := by
  change a ∈ Submodule.span ℂ (Set.range R.leftMulC) at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    rw [leftMulC_conjTranspose laws, openedRight_leftMulC, openedRight_leftMulC, ← rstar_eq_star laws,
      ← R.adj_passRightAct laws _ (R.unitary_word laws u), laws.map_adj]
  | zero => rw [Matrix.conjTranspose_zero, openedRight_zero, Matrix.conjTranspose_zero]
  | add y z _ _ h1 h2 => rw [Matrix.conjTranspose_add, openedRight_add, openedRight_add, h1, h2,
      Matrix.conjTranspose_add]
  | smul c y _ h1 => rw [Matrix.conjTranspose_smul, openedRight_smul, openedRight_smul, h1,
      Matrix.conjTranspose_smul]

/-- On the reference algebra, the opened right action of `b` commutes with the left action `a ⊗ 1`.
-/
theorem openedRight_comm {u : List (Fin R.letters)} {a b : Matrix R.Reg R.Reg ℂ}
    (ha : a ∈ R.refAlgebra laws) (hb : b ∈ R.refAlgebra laws) :
    (a ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) * R.openedRight laws u b =
      R.openedRight laws u b * (a ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) := by
  change a ∈ Submodule.span ℂ (Set.range R.leftMulC) at ha
  change b ∈ Submodule.span ℂ (Set.range R.leftMulC) at hb
  induction ha using Submodule.span_induction with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
      have h := leftMul_comm_rightAct (R.regAlgebra laws) (R.regAlgebra_assoc laws)
        (wordPassage (R.refPassage laws) u) (R.passLeft_wordPassage laws u) x y
      have h' := congrArg (Matrix.map · L.complexEmbedding) h
      simp only [Matrix.map_mul] at h'
      rw [openedRight_leftMulC, leftMulC]
      convert h' using 2 <;>
      · ext ⟨i, w⟩ ⟨j, w'⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.one_apply, map_mul]
        split_ifs <;> simp [leftMulR, regAlgebra, leftMul_apply]
    | zero => rw [openedRight_zero, Matrix.mul_zero, Matrix.zero_mul]
    | add y z _ _ h1 h2 => rw [openedRight_add, Matrix.mul_add, Matrix.add_mul, h1, h2]
    | smul c y _ h1 => rw [openedRight_smul, Matrix.mul_smul, Matrix.smul_mul, h1]
  | zero => rw [Matrix.zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
  | add y z _ _ h1 h2 => rw [Matrix.add_kronecker, Matrix.add_mul, Matrix.mul_add, h1, h2]
  | smul c y _ h1 => rw [Matrix.smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, h1]

omit laws in
/-- The Kronecker product with the identity of a word, as an algebra map. -/
def kronOne (Y : Type) [Fintype Y] [DecidableEq Y] :
    Matrix R.Reg R.Reg ℂ →ₐ[ℂ] Matrix (R.Reg × Y) (R.Reg × Y) ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun a => a ⊗ₖ (1 : Matrix Y Y ℂ)
      map_add' := fun a b => Matrix.add_kronecker a b 1
      map_smul' := fun c a => Matrix.smul_kronecker c a 1 }
    (Matrix.one_kronecker_one) (fun a b => by
      change (a * b) ⊗ₖ (1 : Matrix Y Y ℂ) = (a ⊗ₖ 1) * (b ⊗ₖ 1)
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one])

/-- **The opened word `F(u)` as a bimodule over the reference** (Lemma 13.19): the left action
`a ⊗ 1`, the right action through the passage of the word. -/
def openedBimodule (u : List (Fin R.letters)) : Chains.RefBimodule (R.refAlgebra laws) where
  ι := R.Reg × WordIdx R.letterDim u
  left := (kronOne (WordIdx R.letterDim u)).comp (R.refAlgebra laws).subtype.toAlgHom
  right := AlgHom.ofLinearMap
    { toFun := fun b => R.openedRight laws u (unop b).1
      map_add' := fun a b => R.openedRight_add laws u _ _
      map_smul' := fun c a => R.openedRight_smul laws u c _ }
    (R.openedRight_one laws u) (fun x y => R.openedRight_mul laws (unop x).2 (unop y).2)
  left_star a := by
    change (a.1)ᴴ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) = (a.1 ⊗ₖ 1)ᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  right_star a := R.openedRight_star laws a.2
  commute a b := R.openedRight_comm laws a.2 b.2

/-- **The opened word as an object of the bimodules over the reference.** -/
def openedObj (u : List (Fin R.letters)) : Chains.BimCat (R.refFrobenius laws) := ⟨R.openedBimodule laws u⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
