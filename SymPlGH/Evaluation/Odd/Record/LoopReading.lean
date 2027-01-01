module

public import SymPlGH.Evaluation.Odd.Record.MoritaRelTensor
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.TwistRootTerm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reading of the loop of a letter at a block

Section 13 (the loop transport: the loop of `X_j` around a central element `y` of the algebra at the right end of
`X_j` is `F(cap)(Θ ⊗ y ⊗ I)F(cap)^*`, and it sends the central projection of a block to a positive multiple of that of
the block that the selected piece pairs with it, and to zero otherwise), Section 12 (the loop of `X` around a
nonnegative central test reads at a block `b` a positive multiple of the test at `l(b)`, by Lemma 13.23), Section 14
(the restricted genuine cap is nonzero there by the snake; each nonzero block of the carrier contributes a strictly
positive weight, the squared norm of the corresponding cup component, nonzero by the snake on that block), with the
Morita lines of Lemma 13.23.

At a letter `x` of a record datum with Morita lines, an operator `W` on `F(Y_x) = R ⊗ Y_x`, passed through the letter
and traced over its coordinates, gives the matrix `letterLoop x W` on `R`,
`T(r) = ∑_y (e_y^* ⊗ 1) c_x W c_x^{-1} (e_y ⊗ r)`: the value of the closed loop of the letter with its inner region on
the left of the letter. For `W` the left multiplication by a central `z` after a sum of readers `Q = ∑_(i ∈ I) Θ_i`:

* `MoritaLines.coord_central`: a central element has scalar blocks;
* `MoritaLines.actLeft_line`, `MoritaLines.leftMul_central_line`: the left action on a line of a letter moves its row
  index, and a central element acts on it by its scalar at the left block;
* `MoritaLines.coord_letterLoop`: **the reading of the loop at a right block `c'` is `∑_b κ_I(b, c') ζ_b(z)`**,
  `ζ_b(z)` the scalar of `z` at `b`, with the weight
  `κ_I(b, c') = n_(c')⁻¹ ∑_(i ∈ I) ∑_(μ, j, y) |⟨w_(x,i,b,c',μ)(j, 0), 1 ⊗ e_y⟩|²` (`MoritaLines.loopWeight`);
* `MoritaLines.loopWeight_nonneg`, `MoritaLines.loopWeight_ne_zero_iff`: the weight is real and nonnegative, and it
  is nonzero exactly when some reader of `I` has a line from `b` to `c'` (a line orthogonal to every `1 ⊗ e_y` is
  orthogonal to every `r ⊗ e_y`, by the left action on the lines, hence zero).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker ComplexOrder

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

/-- **The loop of a letter around an operator of its opened strand**: `T(r) = ∑_y (e_y^* ⊗ 1) c_x W c_x^{-1} (e_y ⊗ r)`
on the coordinates of `R`. -/
def letterLoop (R : RecordDatum L) (x : Fin R.letters)
    (W : Matrix (R.Reg × Fin (R.letterDim x)) (R.Reg × Fin (R.letterDim x)) L.K) : Matrix R.Reg R.Reg L.K :=
  Matrix.of fun s r => ∑ y, (R.passage x * W * R.adj (R.passage x)) (y, s) (y, r)

/-- The vector `1 ⊗ e_y` of `F(Y_x)`. -/
def unitAt (R : RecordDatum L) (x : Fin R.letters) (y : Fin (R.letterDim x)) : R.Reg × Fin (R.letterDim x) → L.K :=
  fun p => if p.2 = y then R.unit p.1 else 0

/-- The vector `e_y ⊗ v` of `Y_x ⊗ R`. -/
def atY (R : RecordDatum L) (x : Fin R.letters) (y : Fin (R.letterDim x)) (v : R.Reg → L.K) :
    Fin (R.letterDim x) × R.Reg → L.K :=
  fun q => if q.1 = y then v q.2 else 0

variable (laws : R.Laws)

include laws in
/-- `⟨y, w x⟩ = ⟨y x^*, w⟩` in `R` (the Frobenius form is tracial). -/
theorem inner_prod_right (y w x : R.Reg → L.K) : R.inner y (R.prod w x) = R.inner (R.prod y (R.star x)) w := by
  rw [← MoritaRel.rightMulR_mulVec laws x w, MoritaRel.inner_mulVec laws, R.adj_rightMul_star laws,
    MoritaRel.rightMulR_mulVec laws]

include laws in
/-- `⟨v, w⟩ = conj ⟨w, v⟩`. -/
theorem inner_swap {X : Type} [Fintype X] (v w : X → L.K) : R.inner v w = R.conj (R.inner w v) := by
  simp only [RecordDatum.inner, map_sum, map_mul, R.conj_conj laws]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

include laws in
/-- **The passage of a letter carries `1 ⊗ e_y` to `e_y ⊗ 1`** (the unit law of Lemma 13.19), so its inverse carries
`e_y ⊗ 1` back to `1 ⊗ e_y`. -/
theorem adj_passage_mulVec_atY_unit (x : Fin R.letters) (y : Fin (R.letterDim x)) :
    R.adj (R.passage x) *ᵥ R.atY x y R.unit = R.unitAt x y := by
  have h : R.passage x *ᵥ R.unitAt x y = R.atY x y R.unit := by
    funext ⟨y', v⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, unitAt, atY, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← laws.passage_unit x y' v y]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← h, Matrix.mulVec_mulVec, laws.passage_unitary_left, Matrix.one_mulVec]

include laws in
/-- **The inverse passage of `e_y ⊗ v` is the right action of `v` on `1 ⊗ e_y`** (Lemma 13.19). -/
theorem adj_passage_mulVec_atY (x : Fin R.letters) (y : Fin (R.letterDim x)) (v : R.Reg → L.K) :
    R.adj (R.passage x) *ᵥ R.atY x y v =
      passRightAct (R.regAlgebra laws) (R.refPassage laws x) v *ᵥ R.unitAt x y := by
  rw [← MoritaRel.actRight_eq laws]
  funext ⟨s, y'⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, atY, RecordDatum.actRight, RecordDatum.rightAct,
    Matrix.of_apply, unitAt]
  have hL : ∀ x₁ : Fin (R.letterDim x), (∑ x₂, R.adj (R.passage x) (s, y') (x₁, x₂) * if x₁ = y then v x₂ else 0) =
      if y = x₁ then ∑ x₂, R.adj (R.passage x) (s, y') (y, x₂) * v x₂ else 0 := by
    intro x₁
    by_cases h : x₁ = y
    · subst h; simp
    · simp [h, Ne.symm h]
  have hR : ∀ x₁ : R.Reg, (∑ x₂ : Fin (R.letterDim x), ∑ x₃,
      ((∑ x₄, R.mul s (x₁, x₄) * R.adj (R.passage x) (x₄, y') (x₂, x₃)) * if x₂ = y then R.unit x₁ else 0) * v x₃) =
      ∑ x₃, ∑ x₄, R.unit x₁ * R.mul s (x₁, x₄) * (R.adj (R.passage x) (x₄, y') (y, x₃) * v x₃) := by
    intro x₁
    rw [Finset.sum_eq_single y]
    · simp only [ite_true, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => by ring
    · intro b _ hb
      simp [hb]
    · simp
  simp only [hL, hR, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, laws.unit_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

include laws in
/-- **The right action is adjoint to the right action of the involution** through a unitary passage. -/
theorem inner_passRightAct {Y : Type} [Fintype Y] [DecidableEq Y] {P : RefPassage R.Reg Y L.K}
    (hP : P.cinv = R.adj P.c) (z : R.Reg → L.K) (v w : R.Reg × Y → L.K) :
    R.inner (passRightAct (R.regAlgebra laws) P z *ᵥ v) w =
      R.inner v (passRightAct (R.regAlgebra laws) P (R.star z) *ᵥ w) := by
  have hzw : R.adj (R.rightMul (R.star z)) = R.rightMul (R.star (R.star z)) := by
    rw [← rightMul_eq_rightMulR (R.star z) laws, R.adj_rightMul_star laws]
    rfl
  rw [MoritaRel.inner_mulVec laws, R.adj_passRightAct_of_unitary laws hP hzw, R.star_star laws]

/-- **The reading of the loop of a letter through the coordinates**: the Hermitian product of `e` with the loop applied
to the unit is the sum over the coordinates `y` of the letter of the products of `e_y ⊗ e` with `c W c^{-1}` applied to
`e_y ⊗ 1`. -/
theorem inner_letterLoop (x : Fin R.letters)
    (W : Matrix (R.Reg × Fin (R.letterDim x)) (R.Reg × Fin (R.letterDim x)) L.K) (e : R.Reg → L.K) :
    R.inner e (R.letterLoop x W *ᵥ R.unit) =
      ∑ y, R.inner (R.atY x y e) ((R.passage x * W * R.adj (R.passage x)) *ᵥ R.atY x y R.unit) := by
  simp only [RecordDatum.inner, Matrix.mulVec, dotProduct, letterLoop, Matrix.of_apply, Fintype.sum_prod_type, atY]
  have hR : ∀ y : Fin (R.letterDim x), (∑ x₁, ∑ x₂, R.conj (if x₁ = y then e x₂ else 0) *
      ∑ x₃, ∑ x₄, (R.passage x * W * R.adj (R.passage x)) (x₁, x₂) (x₃, x₄) * if x₃ = y then R.unit x₄ else 0) =
      ∑ p, R.conj (e p) * ∑ i, (R.passage x * W * R.adj (R.passage x)) (y, p) (y, i) * R.unit i := by
    intro y
    rw [Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [ite_eq_left rfl]
      congr 1
      rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [Finset.sum_congr rfl fun y _ => hR y]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

end RecordDatum

namespace MoritaLines

variable {laws : R.Laws} (M : MoritaLines R laws)

/-- The first index of a block. -/
abbrev i0 (b : Fin M.blocks) : Fin (M.size b) := ⟨0, M.size_pos b⟩

/-- The product of matrix units `(j, k)` and `(k, k')` of one block is the unit `(j, k')`. -/
theorem prod_unit_cancel (b : Fin M.blocks) (j k k' : Fin (M.size b)) :
    R.prod (M.unit b j k) (M.unit b k k') = M.unit b j k' := by
  rw [M.unit_mul]
  simp

/-- The product of matrix units of one block with different inner indices is zero. -/
theorem prod_unit_orth (b : Fin M.blocks) (j k k' k'' : Fin (M.size b)) (h : k ≠ k') :
    R.prod (M.unit b j k) (M.unit b k' k'') = 0 := by
  rw [M.unit_mul]
  simp [h]

/-- **A central element has scalar blocks** (Lemma 13.23): its coordinate at `e_(b,j,k)` is that at `e_(b,0,0)` on
the diagonal and zero off it. -/
theorem coord_central {z : R.Reg → L.K} (hz : R.IsCentral z) (b : Fin M.blocks) (j k : Fin (M.size b)) :
    M.coord z b j k = if j = k then M.coord z b (M.i0 b) (M.i0 b) else 0 := by
  have hoff : ∀ j k : Fin (M.size b), R.inner (M.unit b j k) z = if k = j then R.inner (M.unit b j j) z else 0 := by
    intro j k
    have e1 : R.inner (M.unit b j k) z = R.inner (R.prod (M.unit b j k) (M.unit b j j)) z :=
      calc R.inner (M.unit b j k) z = R.inner (R.prod (R.star (M.unit b j j)) (M.unit b j k)) z := by
            rw [M.unit_star, M.prod_unit_cancel]
        _ = R.inner (M.unit b j k) (R.prod (M.unit b j j) z) := (MoritaRel.inner_prod_left laws _ _ _).symm
        _ = R.inner (M.unit b j k) (R.prod z (M.unit b j j)) := by rw [hz.prod_comm]
        _ = R.inner (R.prod (M.unit b j k) (R.star (M.unit b j j))) z := R.inner_prod_right laws _ _ _
        _ = R.inner (R.prod (M.unit b j k) (M.unit b j j)) z := by rw [M.unit_star]
    rw [e1]
    by_cases h : k = j
    · subst h
      rw [M.prod_unit_cancel, ite_eq_left rfl]
    · rw [M.prod_unit_orth b j k j j h, ite_eq_right h, MoritaRel.inner_zero_left]
  have hdiag : ∀ j : Fin (M.size b), R.inner (M.unit b j j) z = R.inner (M.unit b (M.i0 b) (M.i0 b)) z := by
    intro j
    calc R.inner (M.unit b j j) z = R.inner (R.prod (R.star (M.unit b (M.i0 b) j)) (M.unit b (M.i0 b) j)) z := by
          rw [M.unit_star, M.prod_unit_cancel]
      _ = R.inner (M.unit b (M.i0 b) j) (R.prod (M.unit b (M.i0 b) j) z) :=
          (MoritaRel.inner_prod_left laws _ _ _).symm
      _ = R.inner (M.unit b (M.i0 b) j) (R.prod z (M.unit b (M.i0 b) j)) := by rw [hz.prod_comm]
      _ = R.inner (R.prod (M.unit b (M.i0 b) j) (R.star (M.unit b (M.i0 b) j))) z := R.inner_prod_right laws _ _ _
      _ = R.inner (M.unit b (M.i0 b) (M.i0 b)) z := by rw [M.unit_star, M.prod_unit_cancel]
  rw [M.coord_eq, M.coord_eq, hoff]
  by_cases h : j = k
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, hdiag]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_div]

/-- The left action of the datum is the product on the reference factor. -/
theorem actLeft_apply_prod (a : Fin R.letters) (z : R.Reg → L.K) (v : R.Reg × Fin (R.letterDim a) → L.K)
    (p : R.Reg × Fin (R.letterDim a)) : R.actLeft a z v p = R.prod z (fun t => v (t, p.2)) p.1 := by
  simp only [RecordDatum.actLeft, RecordDatum.leftMul, RecordDatum.prod, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The left action of the datum is linear in the element. -/
theorem actLeft_expand (a : Fin R.letters) (z : R.Reg → L.K) (v : R.Reg × Fin (R.letterDim a) → L.K) :
    R.actLeft a z v = ∑ b', ∑ j', ∑ k', M.coord z b' j' k' • R.actLeft a (M.unit b' j' k') v := by
  funext p
  conv_lhs => rw [actLeft_apply_prod, M.expand z]
  simp only [R.prod_sum_left, R.prod_smul_left, Finset.sum_apply, Pi.smul_apply, actLeft_apply_prod]

/-- **The left action on a line of a letter moves its row index**: `z w(j, k) = ∑_(j') z_(b,j',j) w(j', k)`. -/
theorem actLeft_line (a : Fin R.letters) (i : Fin (R.readerCount a)) (b c : Fin M.blocks) (μ : Fin (M.mult a i b c))
    (j : Fin (M.size b)) (k : Fin (M.size c)) (z : R.Reg → L.K) :
    R.actLeft a z (M.line a i b c μ j k) = ∑ j', M.coord z b j' j • M.line a i b c μ j' k := by
  rw [M.actLeft_expand]
  simp only [M.line_left]
  rw [Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k' _ hk
      simp [hk]
    · simp
  · intro b' _ hb
    simp [hb]
  · simp

/-- **A central element acts on a line of a letter by its scalar at the left block.** -/
theorem leftMul_central_line {z : R.Reg → L.K} (hz : R.IsCentral z) (a : Fin R.letters) (i : Fin (R.readerCount a))
    (b c : Fin M.blocks) (μ : Fin (M.mult a i b c)) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) *ᵥ
        M.line a i b c μ j k = M.coord z b (M.i0 b) (M.i0 b) • M.line a i b c μ j k := by
  rw [← MoritaRel.actLeft_eq laws, M.actLeft_line, Finset.sum_eq_single j]
  · rw [M.coord_central hz, ite_eq_left rfl]
  · intro j' _ hj
    rw [M.coord_central hz, ite_eq_right hj, zero_smul]
  · simp

/-- **The weight of the loop of a letter** (Section 14) from its left block `b` to its right block `c`
through the readers of `I`: `n_c⁻¹ ∑_(i ∈ I) ∑_(μ, j, y) |⟨w_(x,i,b,c,μ)(j, 0), 1 ⊗ e_y⟩|²`, the squared norms of the
components of the cup at the pair of blocks. -/
def loopWeight (x : Fin R.letters) (I : Finset (Fin (R.readerCount x))) (b c : Fin M.blocks) : L.K :=
  (M.size c : L.K)⁻¹ * ∑ i ∈ I, ∑ μ, ∑ j, ∑ y,
    R.conj (R.inner (M.line x i b c μ j (M.i0 c)) (R.unitAt x y)) *
      R.inner (M.line x i b c μ j (M.i0 c)) (R.unitAt x y)

/-- A sum of readers applied to a vector is the sum of the projections of the vector on the lines
    of those readers. -/
theorem mulVec_reader_sum (x : Fin R.letters) (I : Finset (Fin (R.readerCount x)))
    (u : R.Reg × Fin (R.letterDim x) → L.K) :
    (∑ i ∈ I, R.reader x i) *ᵥ u =
      ∑ i ∈ I, ∑ b, ∑ c, ∑ μ, ∑ j, ∑ k, R.inner (M.line x i b c μ j k) u • M.line x i b c μ j k := by
  rw [Matrix.sum_mulVec]
  simp only [M.reader_expand]

/-- **The reading of the loop of a letter at a right block** (Sections 12, 13 and 14): around the left
multiplication by a central `z` after the readers of `I`, the loop read at the first matrix unit of the block `c'` is
`∑_b κ_I(b, c') ζ_b(z)`. -/
theorem coord_letterLoop (x : Fin R.letters) (I : Finset (Fin (R.readerCount x))) {z : R.Reg → L.K}
    (hz : R.IsCentral z) (c' : Fin M.blocks) :
    M.coord (R.letterLoop x ((leftMulR (R.regAlgebra laws) z ⊗ₖ
        (1 : Matrix (Fin (R.letterDim x)) (Fin (R.letterDim x)) L.K)) * ∑ i ∈ I, R.reader x i) *ᵥ R.unit)
        c' (M.i0 c') (M.i0 c') =
      ∑ b, M.loopWeight x I b c' * M.coord z b (M.i0 b) (M.i0 b) := by
  set W := (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix (Fin (R.letterDim x)) (Fin (R.letterDim x)) L.K)) *
    ∑ i ∈ I, R.reader x i with hWdef
  have hW : ∀ y, W *ᵥ R.unitAt x y = ∑ i ∈ I, ∑ b, ∑ c, ∑ μ, ∑ j, ∑ k,
      (M.coord z b (M.i0 b) (M.i0 b) * R.inner (M.line x i b c μ j k) (R.unitAt x y)) • M.line x i b c μ j k := by
    intro y
    rw [hWdef, ← Matrix.mulVec_mulVec, M.mulVec_reader_sum]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, M.leftMul_central_line hz, smul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [mul_comm]
  have hP : ∀ y, passRightAct (R.regAlgebra laws) (R.refPassage laws x) (M.unit c' (M.i0 c') (M.i0 c')) *ᵥ
      (W *ᵥ R.unitAt x y) = ∑ i ∈ I, ∑ b, ∑ μ, ∑ j, (M.coord z b (M.i0 b) (M.i0 b) *
        R.inner (M.line x i b c' μ j (M.i0 c')) (R.unitAt x y)) • M.line x i b c' μ j (M.i0 c') := by
    intro y
    rw [hW]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single c']
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (M.i0 c')]
      · rw [M.line_rightAct_same]
      · intro k _ hk
        rw [M.line_rightAct_ne_row _ _ _ _ _ _ _ (Ne.symm hk), smul_zero]
      · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      rw [M.line_rightAct_ne _ _ _ _ _ _ _ (Ne.symm hc), smul_zero]
    · simp
  have hy : ∀ y, R.inner (R.atY x y (M.unit c' (M.i0 c') (M.i0 c')))
      ((R.passage x * W * R.adj (R.passage x)) *ᵥ R.atY x y R.unit) =
      ∑ i ∈ I, ∑ b, ∑ μ, ∑ j, M.coord z b (M.i0 b) (M.i0 b) *
        (R.conj (R.inner (M.line x i b c' μ j (M.i0 c')) (R.unitAt x y)) *
          R.inner (M.line x i b c' μ j (M.i0 c')) (R.unitAt x y)) := by
    intro y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, MoritaRel.inner_mulVec laws, R.adj_passage_mulVec_atY laws,
      R.adj_passage_mulVec_atY_unit laws, R.inner_passRightAct laws (P := R.refPassage laws x) rfl, M.unit_star, hP]
    simp only [MoritaRel.inner_sum_right, MoritaRel.inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [R.inner_swap laws (R.unitAt x y)]
    ring
  rw [M.coord_eq, R.inner_letterLoop]
  simp only [hy]
  unfold loopWeight
  rw [div_eq_inv_mul, Finset.mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ i ∈ I, ∑ y, ∑ b, ∑ μ, ∑ j, (M.size c' : L.K)⁻¹ * (M.coord z b (M.i0 b) (M.i0 b) *
          (R.conj (R.inner (M.line x i b c' μ j (M.i0 c')) (R.unitAt x y)) *
            R.inner (M.line x i b c' μ j (M.i0 c')) (R.unitAt x y)))
      = ∑ i ∈ I, ∑ b, ∑ μ, ∑ j, ∑ y, (M.size c' : L.K)⁻¹ * (M.coord z b (M.i0 b) (M.i0 b) *
          (R.conj (R.inner (M.line x i b c' μ j (M.i0 c')) (R.unitAt x y)) *
            R.inner (M.line x i b c' μ j (M.i0 c')) (R.unitAt x y))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        exact Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring

/-- **A line of a letter is not orthogonal to every `1 ⊗ e_y`** at some row index: otherwise, moving the left action
across the Hermitian product, the line is orthogonal to every `r ⊗ e_y`, hence zero. -/
theorem exists_inner_unitAt_ne (x : Fin R.letters) (i : Fin (R.readerCount x)) (b c : Fin M.blocks)
    (μ : Fin (M.mult x i b c)) (k : Fin (M.size c)) :
    ∃ j y, R.inner (M.line x i b c μ j k) (R.unitAt x y) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hx : ∀ (r : R.Reg → L.K) (y : Fin (R.letterDim x)), R.inner (M.line x i b c μ (M.i0 b) k)
      ((leftMulR (R.regAlgebra laws) r ⊗ₖ (1 : Matrix (Fin (R.letterDim x)) (Fin (R.letterDim x)) L.K)) *ᵥ
        R.unitAt x y) = 0 := by
    intro r y
    rw [MoritaRel.inner_mulVec laws, R.adj_kronecker, R.adj_leftMul laws, R.adj_one, ← MoritaRel.actLeft_eq laws,
      M.actLeft_line, MoritaRel.inner_sum_left]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [MoritaRel.inner_smul_left, hcon j' y, mul_zero]
  have hzero : M.line x i b c μ (M.i0 b) k = 0 := by
    funext ⟨s, y⟩
    have h := hx (R.ev s) y
    have hv : (leftMulR (R.regAlgebra laws) (R.ev s) ⊗ₖ (1 : Matrix (Fin (R.letterDim x)) (Fin (R.letterDim x)) L.K))
        *ᵥ R.unitAt x y = fun q => if q = (s, y) then 1 else 0 := by
      funext ⟨t, y'⟩
      rw [kron_one_right_mulVec]
      simp only [leftMulR, RecordDatum.regAlgebra, Matrix.of_apply, RecordDatum.unitAt, RecordDatum.ev, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq]
      by_cases hy : y' = y
      · subst hy
        simp only [ite_true, and_true]
        rw [← laws.mul_unit t s]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · simp [hy]
    rw [hv] at h
    simp only [RecordDatum.inner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    have h' := congrArg R.conj h
    rwa [R.conj_conj laws, map_zero] at h'
  have hn := M.line_orthonormal x i b c μ (M.i0 b) k b c μ (M.i0 b) k
  rw [hzero] at hn
  simp [MoritaRel.inner_zero_left] at hn

/-- The complex embedding of the weight is the nonnegative real `n_c⁻¹ ∑ |⟨w, 1 ⊗ e_y⟩|²`. -/
theorem emb_loopWeight (x : Fin R.letters) (I : Finset (Fin (R.readerCount x))) (b c : Fin M.blocks) :
    L.complexEmbedding (M.loopWeight x I b c) =
      (((M.size c : ℝ)⁻¹ * ∑ i ∈ I, ∑ μ, ∑ j, ∑ y,
        Complex.normSq (L.complexEmbedding (R.inner (M.line x i b c μ j (M.i0 c)) (R.unitAt x y))) : ℝ) : ℂ) := by
  unfold loopWeight
  simp only [map_mul, map_sum, map_inv₀, map_natCast, laws.conj_embedding, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]

/-- **The weight is real and nonnegative.** -/
theorem loopWeight_nonneg (x : Fin R.letters) (I : Finset (Fin (R.readerCount x))) (b c : Fin M.blocks) :
    0 ≤ L.complexEmbedding (M.loopWeight x I b c) := by
  rw [M.emb_loopWeight]
  exact Complex.zero_le_real.mpr (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))

/-- **The weight is nonzero exactly when a reader of `I` has a line from `b` to `c`** (the snake on that block). -/
theorem loopWeight_ne_zero_iff (x : Fin R.letters) (I : Finset (Fin (R.readerCount x))) (b c : Fin M.blocks) :
    M.loopWeight x I b c ≠ 0 ↔ ∃ i ∈ I, 0 < M.mult x i b c := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    apply h
    unfold loopWeight
    rw [Finset.sum_eq_zero, mul_zero]
    intro i hi
    refine Finset.sum_eq_zero fun μ _ => absurd μ.2 ?_
    have := hcon i hi
    omega
  · rintro ⟨i, hi, hm⟩
    obtain ⟨j, y, hne⟩ := M.exists_inner_unitAt_ne x i b c ⟨0, hm⟩ (M.i0 c)
    intro h0
    have he := M.emb_loopWeight x I b c
    rw [h0, map_zero] at he
    have hpos : (0 : ℝ) < (M.size c : ℝ)⁻¹ * ∑ i ∈ I, ∑ μ, ∑ j, ∑ y,
        Complex.normSq (L.complexEmbedding (R.inner (M.line x i b c μ j (M.i0 c)) (R.unitAt x y))) := by
      refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (M.size_pos c))) ?_
      refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) ⟨i, hi, ?_⟩
      refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Complex.normSq_nonneg _) ⟨⟨0, hm⟩, Finset.mem_univ _, ?_⟩
      refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
        ⟨j, Finset.mem_univ _, ?_⟩
      refine Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨y, Finset.mem_univ _, ?_⟩
      refine Complex.normSq_pos.mpr fun h => hne ?_
      exact L.complexEmbedding.injective (h.trans (map_zero _).symm)
    have := congrArg Complex.re he
    simp only [Complex.ofReal_re, Complex.zero_re] at this
    linarith

end MoritaLines

end SymPlGH.Evaluation.Odd.Record
