module

public import SymPlGH.Evaluation.Odd.Codes.MatrixCodeFamily
public import SymPlGH.Evaluation.Odd.Fine.RegularStandard
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Odd.Structure.CornerIdentityWire
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Odd.Fine.StrandCopy
public import SymPlGH.Core.SuccessivePassageUnitarity

@[expose] public section

attribute [local simp] Function.swap

/-!
# The blocks of an opened letter over a commutative reference as ranges of passage blocks
(Section 15)

Section 15 (with `A := O_L ⊗ O_R` with one slot of each sort, `X_` is the bundle of `X`, the ordinary
Hilbert space underlying `X` as a bimodule over `A`, and for an original word `T`,
`U_A(X ⊗_A F_A(T)) = X_ ⊗ T` and `U_A(F_A(T) ⊗_A X) = T ⊗ X_`; the source
identification), Section 13 (a passage natural for both COPY operations is a magic array) and Lemma 13.19 (the
opening `F(Y) = A ⊗ Y`, right action `(m ⊗ I)(I ⊗ c⁻¹)`).

Let `A` be a commutative special dagger Frobenius algebra in matrix form (`m`, `η`) and `c` the passage of `A`
through a physical letter `Y`, unitary and natural for the product and the unit. In the basis of copied points
`e_a` of `A` (`MatrixCode.Coordinates`, `exists_copyBasis`) the passage is a magic array `Q`
(`letterQ_magic`), whose block from the input point `a` to the output point `b` is
`Q_(ba) = (1 ⊗ e_bᴴ) c (e_a ⊗ 1)`.

In the opening `A ⊗ Y`, with left multiplication and the right action through `c`, a copied point acts on the left by
`e_a e_aᴴ` (`leftAction_point`) and on the right by `cᴴ (1 ⊗ e_b e_bᴴ) c` (`openedRight_point`). The corner
projection `l(e_a) r(e_b)` is `E_a Q_(ba) E_aᴴ`, `E_a = e_a ⊗ 1` (`corner_eq`). Hence every isometric coordinate
`W` of the `(a, b)` block of the opened letter gives an isometry `J = E_aᴴ W` of the block into `Y` with
`J Jᴴ = Q_(ba)` (`blockJ_iso`, `blockJ_range`): the blocks are the ranges of the passage blocks of `A` through `Y`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1) (comm : ∀ x y z, m x (y, z) = m x (z, y))

/-- **A commutative special dagger Frobenius algebra as a code** on its whole space. -/
abbrev refCode : MatrixCode where
  H := X
  P := 1
  m := m
  η := η
  idem := Matrix.one_mul 1
  adj := Matrix.conjTranspose_one
  supp :=
    { output := Matrix.one_mul _
      left_input := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
      right_input := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
      unitSupport := Matrix.one_mul _
      leftUnit := laws.leftUnit
      rightUnit := laws.rightUnit
      assoc := laws.assoc }
  frob := laws
  comm := comm

variable {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × X) (X × Y) ℂ}
  (iso : cᴴ * c = 1) (coiso : c * cᴴ = 1)
  (natMul : MatrixPassNatural (successiveCablePassage c c) c m)
  (natUnit : MatrixPassNatural (unitCarrierPassage (H := Y)) c η)

include iso coiso natMul natUnit in
/-- The passage of the reference through the letter satisfies the passage laws of its code. -/
theorem ref_pass_laws : PassLaws (refCode laws comm) c where
  iso := iso
  coiso := coiso
  support := by
    change c * ((1 : Matrix X X ℂ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (1 : Matrix X X ℂ)) * c
    rw [one_kronecker_one, one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  mul := natMul
  unit := natUnit

/-- The copied points of the reference. -/
abbrev refB : (refCode laws comm).Coordinates := (refCode laws comm).coords

/-- The copied point `a` of the reference, as a column over `X`. -/
def pt (a : Fin (refB laws comm).k) : Matrix X Unit ℂ := Matrix.of fun x u => (refB laws comm).e a x u

/-- **The passage of the reference through the letter in the basis of copied points.** -/
abbrev letterQ : Matrix (Y × Fin (refB laws comm).k) (Fin (refB laws comm).k × Y) ℂ :=
  (refB laws comm).probePass c

include iso coiso natMul natUnit in
/-- **It is a magic array of projections** (Section 13). -/
theorem letterQ_magic : CheckerboardBlockProjections (letterQ laws comm (c := c)) :=
  (refB laws comm).probePass_magic (ref_pass_laws laws comm iso coiso natMul natUnit)

variable (Y) in
/-- The point `e_a` placed on the reference factor of the opening. -/
def pointE (a : Fin (refB laws comm).k) : Matrix (X × Y) Y ℂ :=
  Matrix.of fun p y => (refB laws comm).e a p.1 () * if p.2 = y then 1 else 0

variable (Y) in
/-- The point `e_b` placed on the reference factor after the letter. -/
def pointF (b : Fin (refB laws comm).k) : Matrix (Y × X) Y ℂ :=
  Matrix.of fun p y => (if p.1 = y then 1 else 0) * (refB laws comm).e b p.2 ()

/-- The minimal projections of a commutative reference are orthonormal columns. -/
theorem e_orth (a b : Fin (refB laws comm).k) :
    ∑ x : X, star ((refB laws comm).e a x ()) * (refB laws comm).e b x () = if a = b then 1 else 0 := by
  have := (refB laws comm).orth a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at this
  exact this

/-- The minimal projections of a commutative reference are complete. -/
theorem e_complete (x x' : X) :
    ∑ a, (refB laws comm).e a x () * star ((refB laws comm).e a x' ()) = if x = x' then 1 else 0 := by
  have h : (Matrix.of fun x a => (refB laws comm).e a x () : Matrix X (Fin (refB laws comm).k) ℂ) *
      (Matrix.of fun x a => (refB laws comm).e a x () : Matrix X (Fin (refB laws comm).k) ℂ)ᴴ = (1 : Matrix X X ℂ) :=
    (refB laws comm).iota_range
  have h2 := congrFun (congrFun h x) x'
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h2
  exact h2

/-- The point embeddings are complete. -/
theorem sum_pointE :
    ∑ a, (pointE laws comm Y a) * (pointE laws comm Y a)ᴴ = (1 : Matrix (X × Y) (X × Y) ℂ) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [Matrix.sum_apply, pointE, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
    apply_ite star, star_one, star_zero, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : y = y'
  · subst h
    simpa [mul_comm, mul_left_comm, mul_assoc] using e_complete laws comm x x'
  · simp [h]

/-- The range projection of the second point embedding at `b` is `1 ⊗ₖ` the range projection of the
    point `b`. -/
theorem pointF_mul_adj (b : Fin (refB laws comm).k) :
    pointF laws comm Y b * (pointF laws comm Y b)ᴴ =
      (1 : Matrix Y Y ℂ) ⊗ₖ (pt laws comm b * (pt laws comm b)ᴴ) := by
  ext ⟨y, x⟩ ⟨y', x'⟩
  rw [Matrix.kroneckerMap_apply]
  simp only [pointF, pt, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = y'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The range projection of the first point embedding at `a` is the range projection of the point
    `a` tensored with `1`. -/
theorem pointE_mul_adj (a : Fin (refB laws comm).k) :
    pointE laws comm Y a * (pointE laws comm Y a)ᴴ =
      (pt laws comm a * (pt laws comm a)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [Matrix.kroneckerMap_apply]
  simp only [pointE, pt, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = y'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The block of the passage in the basis of copied points**: `Q_(ba) = (1 ⊗ e_bᴴ) c (e_a ⊗ 1)`. -/
theorem passageBlock_letterQ (b a : Fin (refB laws comm).k) :
    passageBlock (letterQ laws comm (c := c)) b a = (pointF laws comm Y b)ᴴ * c * pointE laws comm Y a := by
  ext y z
  simp only [passageBlock, letterQ, MatrixCode.Coordinates.probePass]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    MatrixCode.Coordinates.iota, pointF, pointE, Matrix.of_apply, Matrix.one_apply]
  simp only [Finset.sum_mul, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, apply_ite star, star_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [@eq_comm _ y]

/-- **A copied point acts on the left by the projection onto it.** -/
theorem leftAction_point (a : Fin (refB laws comm).k) :
    frobeniusLeftAction m (pt laws comm a) = pt laws comm a * (pt laws comm a)ᴴ := by
  change frobeniusLeftAction m ((refB laws comm).e a) = (refB laws comm).e a * ((refB laws comm).e a)ᴴ
  have hcol : ∀ b, frobeniusLeftAction m ((refB laws comm).e a) * (refB laws comm).e b =
      (refB laws comm).e a * ((refB laws comm).e a)ᴴ * (refB laws comm).e b := by
    intro b
    rw [frobeniusLeftAction_mul_eq_columnTensor]
    have hp := (refB laws comm).prod a b
    change m * columnTensor _ _ = _ at hp
    rw [hp, Matrix.mul_assoc]
    have ho : ((refB laws comm).e a)ᴴ * (refB laws comm).e b = if a = b then 1 else 0 := by
      ext u v
      have := (refB laws comm).orth a b
      split_ifs with h
      · subst h; simpa using this
      · simpa [h] using this
    rw [ho]
    split_ifs <;> simp
  have hι : ∀ A A' : Matrix X X ℂ, (∀ b, A * (refB laws comm).e b = A' * (refB laws comm).e b) → A = A' := by
    intro A A' h
    have hr : (Matrix.of fun x a => (refB laws comm).e a x () : Matrix X (Fin (refB laws comm).k) ℂ) *
        (Matrix.of fun x a => (refB laws comm).e a x () : Matrix X (Fin (refB laws comm).k) ℂ)ᴴ = 1 :=
      (refB laws comm).iota_range
    have hA : A * (Matrix.of fun x a => (refB laws comm).e a x () : Matrix X (Fin (refB laws comm).k) ℂ) =
        A' * (Matrix.of fun x a => (refB laws comm).e a x () : Matrix X (Fin (refB laws comm).k) ℂ) := by
      ext x b
      have := congrFun (congrFun (h b) x) ()
      simpa [Matrix.mul_apply] using this
    calc A = A * ((Matrix.of fun x a => (refB laws comm).e a x () : Matrix X (Fin (refB laws comm).k) ℂ) *
          (Matrix.of fun x a => (refB laws comm).e a x () : Matrix X (Fin (refB laws comm).k) ℂ)ᴴ) := by
          rw [hr, Matrix.mul_one]
      _ = A' := by rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hr, Matrix.mul_one]
  exact hι _ _ hcol

include comm in
/-- In a commutative algebra the right and the left multiplications agree. -/
theorem frobRight_eq_leftAction (v : Matrix X Unit ℂ) : frobRight m v = frobeniusLeftAction m v := by
  ext i j
  simp only [frobRight, Matrix.of_apply, SymPlGH.Evaluation.Odd.Structure.frobeniusLeftAction_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [comm]

/-- **A copied point acts on the right of the opened letter by `cᴴ (1 ⊗ e_b e_bᴴ) c`.** -/
theorem openedRight_point (b : Fin (refB laws comm).k) :
    openedRight m η c (frobeniusLeftAction m (pt laws comm b)) =
      cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (pt laws comm b * (pt laws comm b)ᴴ)) * c := by
  unfold openedRight
  rw [leftAction_unit laws, frobRight_eq_leftAction comm, leftAction_point]

include iso coiso natMul natUnit in
/-- **The corner of the opened letter at the points `a`, `b`** is `E_a Q_(ba) E_aᴴ`. -/
theorem corner_eq (a b : Fin (refB laws comm).k) :
    (frobeniusLeftAction m (pt laws comm a) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        openedRight m η c (frobeniusLeftAction m (pt laws comm b)) =
      pointE laws comm Y a * passageBlock (letterQ laws comm (c := c)) b a * (pointE laws comm Y a)ᴴ := by
  have hmag := letterQ_magic laws comm iso coiso natMul natUnit
  rw [openedRight_point laws comm, leftAction_point, ← pointE_mul_adj, ← pointF_mul_adj]
  have hherm : (pointE laws comm Y a)ᴴ * cᴴ * pointF laws comm Y b = passageBlock (letterQ laws comm (c := c)) b a := by
    have h := (hmag.hermitian b a)
    unfold Matrix.IsHermitian at h
    rw [← h, passageBlock_letterQ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hsplit : (pointF laws comm Y b)ᴴ * c =
      ∑ a', passageBlock (letterQ laws comm (c := c)) b a' * (pointE laws comm Y a')ᴴ := by
    calc (pointF laws comm Y b)ᴴ * c = (pointF laws comm Y b)ᴴ * c *
          ∑ a', pointE laws comm Y a' * (pointE laws comm Y a')ᴴ := by rw [sum_pointE, Matrix.mul_one]
      _ = _ := by
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [passageBlock_letterQ, ← Matrix.mul_assoc]
  calc pointE laws comm Y a * (pointE laws comm Y a)ᴴ * (cᴴ * (pointF laws comm Y b * (pointF laws comm Y b)ᴴ) * c)
      = pointE laws comm Y a * ((pointE laws comm Y a)ᴴ * cᴴ * pointF laws comm Y b) *
          ((pointF laws comm Y b)ᴴ * c) := by simp only [Matrix.mul_assoc]
    _ = pointE laws comm Y a * (∑ a', passageBlock (letterQ laws comm (c := c)) b a *
          passageBlock (letterQ laws comm (c := c)) b a' * (pointE laws comm Y a')ᴴ) := by
        rw [hherm, hsplit, Matrix.mul_assoc, Matrix.mul_sum]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        simp only [hmag.rowProduct]
        rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
        simp only [↓reduceIte]
        rw [Matrix.mul_assoc]

/-- **Coordinates of a corner of the form `E Q Eᴴ` give an isometry into the letter with range `Q`.** -/
theorem blockJ_iso {Z Y' D : Type} [Fintype Z] [Fintype Y'] [DecidableEq Y'] [Fintype D] [DecidableEq D]
    {E : Matrix Z Y' ℂ} (hE : Eᴴ * E = 1) {Q : Matrix Y' Y' ℂ} {W : Matrix Z D ℂ} (hW : Wᴴ * W = 1)
    (hrange : W * Wᴴ = E * Q * Eᴴ) : (Eᴴ * W)ᴴ * (Eᴴ * W) = 1 := by
  have hfix : E * Eᴴ * W = W := by
    calc E * Eᴴ * W = E * Eᴴ * (W * Wᴴ) * W := by
          rw [Matrix.mul_assoc (E * Eᴴ), Matrix.mul_assoc W, hW, Matrix.mul_one]
      _ = E * (Eᴴ * E) * Q * Eᴴ * W := by rw [hrange]; simp only [Matrix.mul_assoc]
      _ = W * Wᴴ * W := by rw [hE, Matrix.mul_one, ← hrange]
      _ = W := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc E, hfix, hW]

/-- If `W` has range `E * Q * Eᴴ` for an isometry `E`, then `Eᴴ * W` has range `Q`. -/
theorem blockJ_range {Z Y' D : Type} [Fintype Z] [Fintype Y'] [DecidableEq Y'] [Fintype D]
    {E : Matrix Z Y' ℂ} (hE : Eᴴ * E = 1) {Q : Matrix Y' Y' ℂ} {W : Matrix Z D ℂ}
    (hrange : W * Wᴴ = E * Q * Eᴴ) : (Eᴴ * W) * (Eᴴ * W)ᴴ = Q := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc W, hrange]
  simp only [← Matrix.mul_assoc, hE, Matrix.one_mul]
  rw [Matrix.mul_assoc, hE, Matrix.mul_one]

section PairAlgebra

/-! ### The algebra of one slot of each of two codes crossing literally (Section 15) -/

variable {XL XR Y : Type} [Fintype XL] [DecidableEq XL] [Fintype XR] [DecidableEq XR] [Fintype Y] [DecidableEq Y]
  {pL : Matrix (Y × XL) (XL × Y) ℂ} {pR : Matrix (Y × XR) (XR × Y) ℂ}
  (hL : CheckerboardBlockProjections pL) (hR : CheckerboardBlockProjections pR)
  (hcomm : ∀ a c b d, passageBlock pL a c * passageBlock pR b d = passageBlock pR b d * passageBlock pL a c)
include hL hR hcomm

/-- **The passage of the pair algebra is a magic array** when the passages of the two codes are magic and their
blocks commute (the literal mixed crossing of the two codes). -/
theorem pairPass_magic : CheckerboardBlockProjections (successiveCablePassage pL pR) where
  hermitian b a := by
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    rw [passageBlock_successiveCablePassage]
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul, (hL.hermitian b1 a1).eq, (hR.hermitian b2 a2).eq, hcomm]
  rowProduct b a a' := by
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨c1, c2⟩ := a'
    rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage,
      show passageBlock pL b1 a1 * passageBlock pR b2 a2 * (passageBlock pL b1 c1 * passageBlock pR b2 c2) =
        (passageBlock pL b1 a1 * passageBlock pL b1 c1) * (passageBlock pR b2 a2 * passageBlock pR b2 c2) by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (passageBlock pR b2 a2), ← hcomm]; simp only [Matrix.mul_assoc],
      hL.rowProduct, hR.rowProduct]
    by_cases h1 : a1 = c1 <;> by_cases h2 : a2 = c2 <;> simp [h1, h2]
  columnProduct a b b' := by
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨c1, c2⟩ := b'
    rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage,
      show passageBlock pL b1 a1 * passageBlock pR b2 a2 * (passageBlock pL c1 a1 * passageBlock pR c2 a2) =
        (passageBlock pL b1 a1 * passageBlock pL c1 a1) * (passageBlock pR b2 a2 * passageBlock pR c2 a2) by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (passageBlock pR b2 a2), ← hcomm]; simp only [Matrix.mul_assoc],
      hL.columnProduct, hR.columnProduct]
    by_cases h1 : b1 = c1 <;> by_cases h2 : b2 = c2 <;> simp [h1, h2]
  rowSum b := by
    obtain ⟨b1, b2⟩ := b
    rw [Fintype.sum_prod_type]
    simp only [passageBlock_successiveCablePassage]
    rw [← hL.rowSum b1, Finset.sum_congr rfl fun x _ => by rw [← Matrix.mul_sum, hR.rowSum b2, Matrix.mul_one]]
  columnSum a := by
    obtain ⟨a1, a2⟩ := a
    rw [Fintype.sum_prod_type]
    simp only [passageBlock_successiveCablePassage]
    rw [← hL.columnSum a1, Finset.sum_congr rfl fun x _ => by rw [← Matrix.mul_sum, hR.columnSum a2, Matrix.mul_one]]

/-- The pair passage passes the unit of the pair algebra. -/
theorem pairPass_unit :
    MatrixPassNatural (unitCarrierPassage (H := Y)) (successiveCablePassage pL pR) (onesCol (XL × XR)) := by
  have hm := pairPass_magic hL hR hcomm
  rw [matrixPassNatural_iff_block]
  intro b u
  simp only [onesCol, Matrix.of_apply, one_smul, Fintype.sum_unique]
  rw [hm.rowSum b]
  ext y z
  simp [passageBlock, unitCarrierPassage, Matrix.one_apply]

end PairAlgebra

end SymPlGH.Evaluation.Odd.Codes
