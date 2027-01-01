module

public import SymPlGH.Evaluation.Odd.Record.LineCoefficients
public import SymPlGH.Evaluation.Odd.Record.SelectedNodes
public import SymPlGH.Evaluation.Odd.Record.Loop
public import SymPlGH.Evaluation.Odd.Record.TermRight
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.RootCoefficient

/-!
# The rows of the record lie in finitely many lines

Theorem 13.30 (for every port type `P` and every column
`(a, c)` the bank of lines spanned by the rows realised at that column is finite), Lemma 15.23
and Section 13 (the selected letters are partial Morita lines of multiplicity one).

Fix a column: the input is a line `v = v_(b,c,j,k)` of a selected word, twisted by `α_h`, and the
map `X` of a subexpression is twisted on the left by `α_g` and right-linear. Then `v` is fixed by left
multiplication by the matrix unit `e_(b,j,j)` and by the right action of `e_(c,k,k)`, so the image
`y = X (α_h ⊗ I) v` is fixed by left multiplication by `q₁ = α_(g h)(e_(b,j,j))` and by the right action
of `q₂ = α_h(e_(c,k,k))`. Both are corners: `q z q ∈ K q` for every `z`, since `α` is an algebra
automorphism and `e z e` is a multiple of `e` (`slot_unit_corner`). On a word of line letters the
coefficients `D` of `y` in the lines therefore satisfy `D = Q₁ D Q₂` and `λ D = Q₁ E D`, `λ D = D E Q₂`
for the matrix units `E`; such a family is a multiple of one product of a column of `Q₁` and a row of
`Q₂` (`rankOne_of_corners`). So every row at every column is a multiple of a bank vector
(`WordLines.lineRow_twisted`), fixed by the twists, the two input blocks and indices and two pivots:
finitely many, whatever the length of the words. This holds for every subexpression of the record,
with `term_twistedLeft` and `term_rightLin` (`exists_rowBank`), also with the input index of the block
ranging (`WordLines.fullRow_twisted`, `exists_fullRowBank`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-! ## A family fixed by two corners is a multiple of one product -/

section Abstract

variable {B : Type} [Fintype B] [DecidableEq B] {n : B → ℕ} {K : Type} [Field K]

/-- **A coefficient family fixed by two corners lies on one line.** `D` is fixed by `Q₁` on the left
indices and `Q₂` on the right indices, and multiplying by a matrix unit between two copies of
`Q₁` (or `Q₂`) returns a multiple of `D`. Then `D` is zero or a multiple of the product of a column
of `Q₁` and a row of `Q₂`. -/
theorem rankOne_of_corners (D : (b c : B) → Fin (n b) → Fin (n c) → K)
    (Q₁ : (b : B) → Fin (n b) → Fin (n b) → K) (Q₂ : (c : B) → Fin (n c) → Fin (n c) → K)
    (fix₁ : ∀ b c j k, D b c j k = ∑ m, Q₁ b j m * D b c m k)
    (fix₂ : ∀ b c j k, D b c j k = ∑ m, D b c j m * Q₂ c m k)
    (cor₁ : ∀ (b₀ : B) (p : Fin (n b₀)), ∃ l : K, ∀ b c j k,
      l * D b c j k = if h : b₀ = b then Q₁ b j (h ▸ p) * D b c (h ▸ p) k else 0)
    (cor₂ : ∀ (c₀ : B) (p : Fin (n c₀)), ∃ l : K, ∀ b c j k,
      l * D b c j k = if h : c₀ = c then D b c j (h ▸ p) * Q₂ c (h ▸ p) k else 0) :
    (∀ b c j k, D b c j k = 0) ∨
      ∃ (μ : K) (b₀ : B) (p : Fin (n b₀)) (c₀ : B) (r : Fin (n c₀)), ∀ b c j k,
        D b c j k = μ * ((if h : b₀ = b then Q₁ b j (h ▸ p) else 0) *
          (if h : c₀ = c then Q₂ c (h ▸ r) k else 0)) := by
  by_cases h0 : ∀ b c j k, D b c j k = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨b₁, c₁, j₁, k₁, hD⟩ := h0
  have s1 : ∑ m, Q₁ b₁ j₁ m * D b₁ c₁ m k₁ ≠ 0 := by rw [← fix₁]; exact hD
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero s1
  obtain ⟨l, hl⟩ := cor₁ b₁ m
  have hl1 := hl b₁ c₁ j₁ k₁
  simp only [dite_true] at hl1
  have hl0 : l ≠ 0 := by
    intro h; rw [h, zero_mul] at hl1; exact hm hl1.symm
  have hDm : D b₁ c₁ m k₁ ≠ 0 := right_ne_zero_of_mul hm
  have s2 : ∑ r, D b₁ c₁ m r * Q₂ c₁ r k₁ ≠ 0 := by rw [← fix₂]; exact hDm
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero s2
  obtain ⟨l', hl'⟩ := cor₂ c₁ r
  have hl'1 := hl' b₁ c₁ m k₁
  simp only [dite_true] at hl'1
  have hl'0 : l' ≠ 0 := by
    intro h; rw [h, zero_mul] at hl'1; exact hr hl'1.symm
  refine ⟨l⁻¹ * l'⁻¹ * D b₁ c₁ m r, b₁, m, c₁, r, fun b c j k => ?_⟩
  have e1 : D b c j k = l⁻¹ * (if h : b₁ = b then Q₁ b j (h ▸ m) * D b c (h ▸ m) k else 0) := by
    rw [← hl b c j k, ← mul_assoc, inv_mul_cancel₀ hl0, one_mul]
  by_cases hb : b₁ = b
  · subst hb
    by_cases hc : c₁ = c
    · subst hc
      have e2 : D b₁ c₁ m k = l'⁻¹ * (D b₁ c₁ m r * Q₂ c₁ r k) := by
        have := hl' b₁ c₁ m k
        simp only [dite_true] at this
        rw [← this, ← mul_assoc, inv_mul_cancel₀ hl'0, one_mul]
      rw [e1]
      simp only [dite_true]
      rw [e2]
      ring
    · have e2 : D b₁ c m k = 0 := by
        have := hl' b₁ c m k
        simp only [hc, dite_false] at this
        exact (mul_eq_zero.mp this).resolve_left hl'0
      rw [e1]
      simp [hc, e2]
  · rw [e1]
    simp [hb]

end Abstract

/-! ## Products and corners in the reference -/

/-- Matrices that agree on every vector are equal. -/
theorem mat_ext_mulVec {K : Type} [Field K] {ι κ : Type} [Fintype κ] [DecidableEq κ] {P Q : Matrix ι κ K}
    (h : ∀ w, P *ᵥ w = Q *ᵥ w) : P = Q := by
  ext i k
  have := congrFun (h (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- `α_g` is multiplicative. -/
theorem slotAction_prod (laws : R.Laws) (g : R.Perms) (u v : R.Reg → L.K) :
    R.slotAction g *ᵥ R.prod u v = R.prod (R.slotAction g *ᵥ u) (R.slotAction g *ᵥ v) := by
  rw [R.prod_eq_leftMul_mulVec, R.prod_eq_leftMul_mulVec, Matrix.mulVec_mulVec,
    ← R.leftMulR_eq laws, R.slotAction_leftMul laws, ← Matrix.mulVec_mulVec, R.leftMulR_eq laws]

/-- Left multiplication by a product is the product of the left multiplications. -/
theorem leftMulR_prod (laws : R.Laws) (a b : R.Reg → L.K) :
    leftMulR (R.regAlgebra laws) (R.prod a b) =
      leftMulR (R.regAlgebra laws) a * leftMulR (R.regAlgebra laws) b := by
  refine mat_ext_mulVec fun w => ?_
  rw [← Matrix.mulVec_mulVec, R.leftMulR_eq laws, R.leftMulR_eq laws, R.leftMulR_eq laws,
    ← R.prod_eq_leftMul_mulVec, ← R.prod_eq_leftMul_mulVec, ← R.prod_eq_leftMul_mulVec,
    R.prod_assoc laws]

/-- Right multiplication in the regular algebra is the record's right multiplication. -/
theorem rightMulR_eq (laws : R.Laws) (z : R.Reg → L.K) :
    rightMulR (R.regAlgebra laws) z = R.rightMul z := rfl

/-- Right multiplication by a product is the reversed product of the right multiplications. -/
theorem rightMulR_prod (laws : R.Laws) (a b : R.Reg → L.K) :
    rightMulR (R.regAlgebra laws) (R.prod a b) =
      rightMulR (R.regAlgebra laws) b * rightMulR (R.regAlgebra laws) a := by
  refine mat_ext_mulVec fun w => ?_
  rw [← Matrix.mulVec_mulVec, R.rightMulR_eq laws, R.rightMulR_eq laws, R.rightMulR_eq laws,
    ← R.prod_eq_rightMul_mulVec, ← R.prod_eq_rightMul_mulVec, ← R.prod_eq_rightMul_mulVec,
    R.prod_assoc laws]

/-- The right action of a product is the reversed product of the right actions. -/
theorem passRightAct_prod (laws : R.Laws) {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : RefPassage R.Reg Y L.K) (a b : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) P (R.prod a b) =
      passRightAct (R.regAlgebra laws) P b * passRightAct (R.regAlgebra laws) P a := by
  unfold passRightAct
  rw [R.rightMulR_prod laws]
  have hk : ((1 : Matrix Y Y L.K) ⊗ₖ (rightMulR (R.regAlgebra laws) b * rightMulR (R.regAlgebra laws) a)) =
      ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) b) *
        ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) a) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hk]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P.c P.cinv, P.c_cinv, Matrix.one_mul]

/-- Left multiplication commutes with scalars in the vector. -/
theorem leftMulR_smul (laws : R.Laws) (s : L.K) (z : R.Reg → L.K) :
    leftMulR (R.regAlgebra laws) (s • z) = s • leftMulR (R.regAlgebra laws) z := by
  ext i b
  simp only [leftMulR, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The right action through a passage commutes with scalars in the vector. -/
theorem passRightAct_smul (laws : R.Laws) {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : RefPassage R.Reg Y L.K) (s : L.K) (z : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) P (s • z) = s • passRightAct (R.regAlgebra laws) P z := by
  have h : rightMulR (R.regAlgebra laws) (s • z) = s • rightMulR (R.regAlgebra laws) z := by
    ext i b
    simp only [rightMulR, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold passRightAct
  rw [h, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Left multiplication commutes with finite sums in the vector. -/
theorem leftMulR_finsum (laws : R.Laws) {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K) :
    leftMulR (R.regAlgebra laws) (∑ i ∈ s, f i) = ∑ i ∈ s, leftMulR (R.regAlgebra laws) (f i) := by
  ext i b
  simp only [leftMulR, Matrix.of_apply, Finset.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The right action through a passage commutes with finite sums in the vector. -/
theorem passRightAct_finsum (laws : R.Laws) {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : RefPassage R.Reg Y L.K) {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) P (∑ i ∈ s, f i) = ∑ i ∈ s, passRightAct (R.regAlgebra laws) P (f i) := by
  have h : rightMulR (R.regAlgebra laws) (∑ i ∈ s, f i) = ∑ i ∈ s, rightMulR (R.regAlgebra laws) (f i) := by
    ext i b
    simp only [rightMulR, Matrix.of_apply, Finset.sum_apply, Matrix.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have hk : ((1 : Matrix Y Y L.K) ⊗ₖ ∑ i ∈ s, rightMulR (R.regAlgebra laws) (f i)) =
      ∑ i ∈ s, ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) (f i)) := by
    ext p q
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  unfold passRightAct
  rw [h, hk, Matrix.mul_sum, Matrix.sum_mul]

/-- `α_g α_(g⁻¹) = I`. -/
theorem slotAction_mulVec_inv (laws : R.Laws) (g : R.Perms) (w : R.Reg → L.K) :
    R.slotAction g *ᵥ (R.slotAction g⁻¹ *ᵥ w) = w := by
  rw [Matrix.mulVec_mulVec, ← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one,
    Matrix.one_mulVec]

end RecordDatum

namespace MoritaLines

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (M : MoritaLines R laws)

/-- The product with zero on the left is zero. -/
theorem prod_zero_left (v : R.Reg → L.K) : R.prod 0 v = 0 := by
  funext i; simp [RecordDatum.prod]

/-- The product with zero on the right is zero. -/
theorem prod_zero_right (v : R.Reg → L.K) : R.prod v 0 = 0 := by
  funext i; simp [RecordDatum.prod]

/-- Matrix units of one block multiply as matrix units. -/
theorem unit_mul_same (b : Fin M.blocks) (j k p r : Fin (M.size b)) :
    R.prod (M.unit b j k) (M.unit b p r) = if k = p then M.unit b j r else 0 := by
  rw [M.unit_mul]; simp

/-- Matrix units of different blocks multiply to zero. -/
theorem unit_mul_ne {b b' : Fin M.blocks} (h : b ≠ b') (j k : Fin (M.size b)) (p r : Fin (M.size b')) :
    R.prod (M.unit b j k) (M.unit b' p r) = 0 := by
  rw [M.unit_mul]; simp [h]

/-- **A diagonal matrix unit is a corner**: `e z e = z_(b,j,j) e`. -/
theorem unit_corner (b : Fin M.blocks) (j : Fin (M.size b)) (w : R.Reg → L.K) :
    R.prod (R.prod (M.unit b j j) w) (M.unit b j j) = M.coord w b j j • M.unit b j j := by
  conv_lhs => rw [M.expand w]
  simp only [R.prod_sum_left, R.prod_sum_right, R.prod_smul_left, R.prod_smul_right]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · rw [M.unit_mul_same, ite_eq_left rfl, M.unit_mul_same, ite_eq_left rfl]
      · intro r _ hr
        rw [M.unit_mul_same, ite_eq_left rfl, M.unit_mul_same, ite_eq_right hr, smul_zero]
      · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [M.unit_mul_same, ite_eq_right (Ne.symm hp), prod_zero_left, smul_zero]
    · simp
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_
    rw [M.unit_mul_ne (Ne.symm hb'), prod_zero_left, smul_zero]
  · simp

/-- **The twisted diagonal matrix units are corners**: `α_g(e) z α_g(e) ∈ K α_g(e)`. -/
theorem slot_unit_corner (g : R.Perms) (b : Fin M.blocks) (j : Fin (M.size b)) (w : R.Reg → L.K) :
    R.prod (R.prod (R.slotAction g *ᵥ M.unit b j j) w) (R.slotAction g *ᵥ M.unit b j j) =
      M.coord (R.slotAction g⁻¹ *ᵥ w) b j j • (R.slotAction g *ᵥ M.unit b j j) := by
  conv_lhs => rw [← R.slotAction_mulVec_inv laws g w]
  rw [← R.slotAction_prod laws, ← R.slotAction_prod laws, M.unit_corner, Matrix.mulVec_smul]

end MoritaLines

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- A finite sum tensored with the identity is the sum of the tensors. -/
theorem finsum_kron_one {ι Λ Y : Type} [Fintype Y] [DecidableEq Y] (s : Finset ι)
    (f : ι → Matrix Λ Λ L.K) :
    (∑ i ∈ s, f i) ⊗ₖ (1 : Matrix Y Y L.K) = ∑ i ∈ s, (f i ⊗ₖ (1 : Matrix Y Y L.K)) := by
  ext p q
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-! ## The actions of the reference on expansions in the lines of a word -/

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

/-- The vector with the coefficients `D` in the lines of a selected word. -/
def expand4 (sw : SelWord R) (D : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K) :
    sw.Coords → L.K :=
  ∑ b, ∑ c, ∑ j, ∑ k, D b c j k • W.line sw b c j k

/-- The coefficients of a vector in the lines of a selected word. -/
def coef4 (sw : SelWord R) (y : sw.Coords → L.K) :
    (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K :=
  fun b c j k => R.inner (W.line sw b c j k) y / W.norm sw c

/-- Coefficients supported on the pairs of the partial bijection of the word. -/
def Supp (sw : SelWord R) (D : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K) : Prop :=
  ∀ b c j k, M.leftOf sw c ≠ some b → D b c j k = 0

/-- The coordinates of a vector are supported on the lines of the word. -/
theorem coef4_supp (sw : SelWord R) (y : sw.Coords → L.K) : Supp sw (W.coef4 sw y) := by
  intro b c j k h
  simp [coef4, W.line_off sw b c j k h, RecordDatum.inner]

/-- A vector fixed by the selection projection is the expansion of its coordinates. -/
theorem expand4_coef4 (sw : SelWord R) (hv : ∀ s ∈ sw, M.isLine s.1) (y : sw.Coords → L.K)
    (hy : selProj R laws sw *ᵥ y = y) : y = W.expand4 sw (W.coef4 sw y) := by
  conv_lhs => rw [← hy]
  exact W.sel_expand sw hv y

/-- The coordinates of the expansion of supported data are the data. -/
theorem coef4_expand4 (sw : SelWord R) (hv : ∀ s ∈ sw, M.isLine s.1)
    (D : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K) (hD : Supp sw D) :
    W.coef4 sw (W.expand4 sw D) = D := by
  funext b c j k
  by_cases hb : M.leftOf sw c = some b
  · exact W.coefOf_expansion sw hv rfl D b c hb j k
  · rw [W.coef4_supp sw _ b c j k hb, hD b c j k hb]

/-- The expansion is injective on supported data. -/
theorem expand4_inj (sw : SelWord R) (hv : ∀ s ∈ sw, M.isLine s.1)
    {D D' : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K} (hD : Supp sw D) (hD' : Supp sw D')
    (h : W.expand4 sw D = W.expand4 sw D') : D = D' := by
  rw [← W.coef4_expand4 sw hv D hD, h, W.coef4_expand4 sw hv D' hD']

/-- Scaling an expansion scales the data. -/
theorem smul_expand4 (sw : SelWord R) (s : L.K)
    (D : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K) :
    s • W.expand4 sw D = W.expand4 sw (fun b c j k => s * D b c j k) := by
  simp only [expand4, Finset.smul_sum, smul_smul]

/-- **Left multiplication on a line**: `z v_(b,c,j,k) = ∑_j' z_(b,j',j) v_(b,c,j',k)`. -/
theorem left_line (sw : SelWord R) (z : R.Reg → L.K) (b c : Fin M.blocks) (j : Fin (M.size b))
    (k : Fin (M.size c)) :
    (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix (WordIdx R.letterDim sw.letters)
        (WordIdx R.letterDim sw.letters) L.K)) *ᵥ W.line sw b c j k =
      ∑ j', M.coord z b j' j • W.line sw b c j' k := by
  conv_lhs => rw [M.expand z]
  simp only [R.leftMulR_finsum laws, R.leftMulR_smul laws, finsum_kron_one, Matrix.smul_kronecker,
    Matrix.sum_mulVec, Matrix.smul_mulVec, W.line_left]
  rw [Finset.sum_eq_single b]
  · simp only [dite_true]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr; simp [hr]
    · simp
  · intro b' _ hb'
    simp [hb']
  · simp

/-- **The right action on a line**: `v_(b,c,j,k) z = ∑_k' z_(c,k,k') v_(b,c,j,k')`. -/
theorem right_line (sw : SelWord R) (z : R.Reg → L.K) (b c : Fin M.blocks) (j : Fin (M.size b))
    (k : Fin (M.size c)) :
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters) z *ᵥ W.line sw b c j k =
      ∑ k', M.coord z c k k' • W.line sw b c j k' := by
  conv_lhs => rw [M.expand z]
  simp only [R.passRightAct_finsum laws, R.passRightAct_smul laws,
    Matrix.sum_mulVec, Matrix.smul_mulVec, W.line_right]
  rw [Finset.sum_eq_single c]
  · simp only [dite_true]
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hr; simp [hr]
    · simp
  · intro c' _ hc'
    simp [hc']
  · simp

/-- Left multiplication of an expansion multiplies the data by the block coordinates on the left. -/
theorem left_expand4 (sw : SelWord R) (z : R.Reg → L.K)
    (D : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K) :
    (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix (WordIdx R.letterDim sw.letters)
        (WordIdx R.letterDim sw.letters) L.K)) *ᵥ W.expand4 sw D =
      W.expand4 sw (fun b c j k => ∑ m, M.coord z b j m * D b c m k) := by
  simp only [expand4, Matrix.mulVec_sum, Matrix.mulVec_smul, W.left_line, Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  conv_lhs => enter [2, k]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- Right multiplication of an expansion multiplies the data by the block coordinates on the right.
-/
theorem right_expand4 (sw : SelWord R) (z : R.Reg → L.K)
    (D : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K) :
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters) z *ᵥ W.expand4 sw D =
      W.expand4 sw (fun b c j k => ∑ n, D b c j n * M.coord z c n k) := by
  simp only [expand4, Matrix.mulVec_sum, Matrix.mulVec_smul, W.right_line, Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]


/-- Support is preserved by multiplying on the left. -/
theorem supp_left (sw : SelWord R) (Q : (b : Fin M.blocks) → Fin (M.size b) → Fin (M.size b) → L.K)
    {D : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K} (hD : Supp sw D) :
    Supp sw (fun b c j k => ∑ m, Q b j m * D b c m k) := by
  intro b c j k h
  simp [hD b c _ k h]

/-- Support is preserved by multiplying on the right. -/
theorem supp_right (sw : SelWord R) (Q : (c : Fin M.blocks) → Fin (M.size c) → Fin (M.size c) → L.K)
    {D : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K} (hD : Supp sw D) :
    Supp sw (fun b c j k => ∑ n, D b c j n * Q c n k) := by
  intro b c j k h
  simp [hD b c j _ h]

/-- **A selected vector fixed by two corners lies on one line** (Theorem 13.30 on line words): if
`q₁ y = y`, `y q₂ = y`, and `q₁ z q₁ ∈ K q₁`, `q₂ z q₂ ∈ K q₂` for every `z`, the coefficients of `y`
are zero or a multiple of the product of a column of `q₁` and a row of `q₂`. -/
theorem coef4_corners (sw : SelWord R) (hv : ∀ s ∈ sw, M.isLine s.1) (y : sw.Coords → L.K)
    (hy : selProj R laws sw *ᵥ y = y) (q₁ q₂ : R.Reg → L.K)
    (hl : (leftMulR (R.regAlgebra laws) q₁ ⊗ₖ (1 : Matrix (WordIdx R.letterDim sw.letters)
        (WordIdx R.letterDim sw.letters) L.K)) *ᵥ y = y)
    (hr : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters) q₂ *ᵥ y = y)
    (c₁ : ∀ w, ∃ l : L.K, R.prod (R.prod q₁ w) q₁ = l • q₁)
    (c₂ : ∀ w, ∃ l : L.K, R.prod (R.prod q₂ w) q₂ = l • q₂) :
    (∀ b c j k, W.coef4 sw y b c j k = 0) ∨
      ∃ (μ : L.K) (b₀ : Fin M.blocks) (p : Fin (M.size b₀)) (c₀ : Fin M.blocks) (r : Fin (M.size c₀)),
        ∀ b c j k, W.coef4 sw y b c j k = μ * ((if h : b₀ = b then M.coord q₁ b j (h ▸ p) else 0) *
          (if h : c₀ = c then M.coord q₂ c (h ▸ r) k else 0)) := by
  set D := W.coef4 sw y with hDdef
  have hsupp : Supp sw D := W.coef4_supp sw y
  have hyD : y = W.expand4 sw D := W.expand4_coef4 sw hv y hy
  have kr : ∀ a b : R.Reg → L.K, (leftMulR (R.regAlgebra laws) (R.prod a b) ⊗ₖ (1 : Matrix (WordIdx R.letterDim sw.letters)
        (WordIdx R.letterDim sw.letters) L.K)) =
      (leftMulR (R.regAlgebra laws) a ⊗ₖ (1 : Matrix (WordIdx R.letterDim sw.letters)
        (WordIdx R.letterDim sw.letters) L.K)) * (leftMulR (R.regAlgebra laws) b ⊗ₖ (1 : Matrix (WordIdx R.letterDim sw.letters)
        (WordIdx R.letterDim sw.letters) L.K)) := by
    intro a b
    rw [R.leftMulR_prod laws, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  refine rankOne_of_corners D (M.coord q₁) (M.coord q₂) ?_ ?_ ?_ ?_
  · have e : W.expand4 sw D = W.expand4 sw (fun b c j k => ∑ m, M.coord q₁ b j m * D b c m k) := by
      rw [← W.left_expand4, ← hyD, hl]
    have := W.expand4_inj sw hv hsupp (supp_left sw _ hsupp) e
    intro b c j k
    exact congrFun (congrFun (congrFun (congrFun this b) c) j) k
  · have e : W.expand4 sw D = W.expand4 sw (fun b c j k => ∑ n, D b c j n * M.coord q₂ c n k) := by
      rw [← W.right_expand4, ← hyD, hr]
    have := W.expand4_inj sw hv hsupp (supp_right sw _ hsupp) e
    intro b c j k
    exact congrFun (congrFun (congrFun (congrFun this b) c) j) k
  · intro b₀ p
    obtain ⟨l, hlq⟩ := c₁ (M.unit b₀ p p)
    refine ⟨l, ?_⟩
    have op : (leftMulR (R.regAlgebra laws) q₁ ⊗ₖ (1 : Matrix (WordIdx R.letterDim sw.letters)
        (WordIdx R.letterDim sw.letters) L.K)) *ᵥ ((leftMulR (R.regAlgebra laws) (M.unit b₀ p p) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim sw.letters) (WordIdx R.letterDim sw.letters) L.K)) *ᵥ y) = l • y := by
      conv_lhs => rw [← hl]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← kr, ← kr, hlq, R.leftMulR_smul laws,
        Matrix.smul_kronecker, Matrix.smul_mulVec, hl]
    rw [hyD, W.left_expand4, W.left_expand4, W.smul_expand4] at op
    have := W.expand4_inj sw hv (supp_left sw _ (supp_left sw _ hsupp))
      (fun b c j k h => by simp [hsupp b c j k h]) op
    intro b c j k
    have e := congrFun (congrFun (congrFun (congrFun this b) c) j) k
    rw [← e]
    by_cases h : b₀ = b
    · subst h
      simp only [dite_true]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single p]
        · simp [M.coord_unit]
        · intro m' _ hm'; simp [M.coord_unit, Ne.symm hm']
        · simp
      · intro m _ hm
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m' _ => ?_)
        simp [M.coord_unit, Ne.symm hm]
      · simp
    · simp [M.coord_unit, h]
  · intro c₀ p
    obtain ⟨l, hlq⟩ := c₂ (M.unit c₀ p p)
    refine ⟨l, ?_⟩
    have op : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters) q₂ *ᵥ
        (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters) (M.unit c₀ p p) *ᵥ y) = l • y := by
      conv_lhs => rw [← hr]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← R.passRightAct_prod laws, ← R.passRightAct_prod laws,
        ← R.prod_assoc laws, hlq, R.passRightAct_smul laws, Matrix.smul_mulVec, hr]
    rw [hyD, W.right_expand4, W.right_expand4, W.smul_expand4] at op
    have := W.expand4_inj sw hv (supp_right sw _ (supp_right sw _ hsupp))
      (fun b c j k h => by simp [hsupp b c j k h]) op
    intro b c j k
    have e := congrFun (congrFun (congrFun (congrFun this b) c) j) k
    rw [← e]
    by_cases h : c₀ = c
    · subst h
      simp only [dite_true]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single p]
        · simp [M.coord_unit]
        · intro m' _ hm'; simp [M.coord_unit, Ne.symm hm']
        · simp
      · intro m _ hm
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun m' _ => ?_) _
        simp [M.coord_unit, Ne.symm hm]
      · simp
    · simp [M.coord_unit, h]

end WordLines


/-! ## The bank of lines -/

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- The index of a matrix unit: a block and an index in it. -/
abbrev UnitIdx := Σ b : Fin M.blocks, Fin (M.size b)

/-- The matrix of left multiplication by `z` on the left indices of the lines. -/
def leftCoef (z : R.Reg → L.K) (β m : M.UnitIdx) : L.K :=
  if h : m.1 = β.1 then M.coord z β.1 β.2 (h ▸ m.2) else 0

/-- The matrix of the right action of `z` on the right indices of the lines. -/
def rightCoef (z : R.Reg → L.K) (n γ : M.UnitIdx) : L.K :=
  if h : n.1 = γ.1 then M.coord z γ.1 (h ▸ n.2) γ.2 else 0

/-- **The bank vector** of the twists `g₁, g₂`, the input unit indices `x₀, z₀` and the pivots
`x, z`: the column `x` of `α_(g₁)(e_(x₀,x₀))` times the row `z` of `α_(g₂)(e_(z₀,z₀))`. -/
def bankVec (g₁ g₂ : R.Perms) (x₀ z₀ x z : M.UnitIdx) : M.UnitIdx × M.UnitIdx → L.K :=
  fun p => M.leftCoef (R.slotAction g₁ *ᵥ M.unit x₀.1 x₀.2 x₀.2) p.1 x *
    M.rightCoef (R.slotAction g₂ *ᵥ M.unit z₀.1 z₀.2 z₀.2) z p.2

end MoritaLines

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

/-- **The row** of a vector of `F(Y_v)` on the lines of a selected word with the letters `v`. -/
def lineRow (sw : SelWord R) {v : List (Fin R.letters)} (e : sw.letters = v)
    (y : R.Reg × WordIdx R.letterDim v → L.K) : M.UnitIdx × M.UnitIdx → L.K :=
  fun p => W.coefOf sw e y p.1.1 p.2.1 p.1.2 p.2.2

/-- **The bank of lines at one column** (Lemma 15.23 and Theorem 13.30): the row at the column `(c, k)` and the input
index `(b, j)` of a map twisted by `α_g` and right-linear, applied after the twist `α_h` of the input,
is zero or a multiple of a bank vector of the twists `g h` and `h`. -/
theorem lineRow_twisted (su sv : SelWord R) (hv : ∀ s ∈ sv, M.isLine s.1) {u v : List (Fin R.letters)}
    (eu : su.letters = u) (ev : sv.letters = v)
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (g : R.Perms)
    (tw : R.Twisted laws g X)
    (rl : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) X)
    (h : R.Perms) (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c))
    (sel : R.selAt laws v (R.posOf sv) *ᵥ
        (X *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
          W.castLine su eu b c j k)) =
        X *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
          W.castLine su eu b c j k)) :
    W.lineRow sv ev (X *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
        W.castLine su eu b c j k)) = 0 ∨
      ∃ (μ : L.K) (x z : M.UnitIdx),
        W.lineRow sv ev (X *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
          W.castLine su eu b c j k)) = μ • M.bankVec (g * h) h ⟨b,j⟩ ⟨c,k⟩ x z := by
  subst eu ev
  set A := (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim su.letters) (WordIdx R.letterDim su.letters) L.K))
  set Y := X *ᵥ (A *ᵥ W.castLine su rfl b c j k) with hY
  have hcast : W.castLine su rfl b c j k = W.line su b c j k := rfl
  have hsel : selProj R laws sv *ᵥ Y = Y := by rw [R.selProj_eq_selAt laws sv]; exact sel
  have hl : (leftMulR (R.regAlgebra laws) (R.slotAction (g * h) *ᵥ M.unit b j j) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim sv.letters) (WordIdx R.letterDim sv.letters) L.K)) *ᵥ Y = Y := by
    have fixv : (leftMulR (R.regAlgebra laws) (M.unit b j j) ⊗ₖ (1 : Matrix (WordIdx R.letterDim su.letters)
        (WordIdx R.letterDim su.letters) L.K)) *ᵥ W.line su b c j k = W.line su b c j k := by
      rw [W.line_left]; simp
    conv_rhs => rw [hY, hcast, ← fixv]
    rw [hY, hcast, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc X A, R.slotAction_leftMul_kron laws h, ← Matrix.mul_assoc, tw, Matrix.mulVec_mulVec,
      laws.slotAction_mul, Matrix.mul_assoc]
  have hr : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sv.letters)
      (R.slotAction h *ᵥ M.unit c k k) *ᵥ Y = Y := by
    have fixv : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) su.letters) (M.unit c k k) *ᵥ
        W.line su b c j k = W.line su b c j k := by
      rw [W.line_right]; simp
    conv_rhs => rw [hY, hcast, ← fixv]
    rw [hY, hcast, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc X A, slot_passRightAct (R.slotNatural_wordPassage laws su.letters) h, ← Matrix.mul_assoc,
      ← rl, Matrix.mul_assoc]
  rcases W.coef4_corners sv hv Y hsel _ _ hl hr (fun w => ⟨_, M.slot_unit_corner (g * h) b j w⟩)
      (fun w => ⟨_, M.slot_unit_corner h c k w⟩) with h0 | ⟨μ, b₀, p, c₀, r, hμ⟩
  · left
    funext q
    exact h0 q.1.1 q.2.1 q.1.2 q.2.2
  · right
    refine ⟨μ, ⟨b₀,p⟩, ⟨c₀,r⟩, ?_⟩
    funext q
    exact hμ q.1.1 q.2.1 q.1.2 q.2.2

end WordLines

/-- A vector lies in a bank: zero or a nonzero multiple of a representative. -/
def InRowBank {K ι : Type} [Field K] {n : ℕ} (rep : Fin n → ι → K) (y : ι → K) : Prop :=
  y = 0 ∨ ∃ (s : K) (r : Fin n), s ≠ 0 ∧ y = s • rep r

/-- **A finite family spans finitely many lines**: its nonzero members are a bank for all their
multiples. -/
theorem exists_bank_of_fintype {K ι κ : Type} [Field K] [Fintype ι] (f : ι → κ → K) :
    ∃ (n : ℕ) (rep : Fin n → κ → K), (∀ r, rep r ≠ 0) ∧ ∀ i (μ : K), InRowBank rep (μ • f i) := by
  classical
  let S := Finset.univ.filter (fun i => f i ≠ 0)
  refine ⟨S.card, fun r => f (S.equivFin.symm r).1, fun r => (Finset.mem_filter.mp (S.equivFin.symm r).2).2, ?_⟩
  intro i μ
  by_cases h : μ • f i = 0
  · exact Or.inl h
  · right
    have hμ : μ ≠ 0 := fun e => h (by rw [e, zero_smul])
    have hf : f i ≠ 0 := fun e => h (by rw [e, smul_zero])
    have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    refine ⟨μ, S.equivFin ⟨i, hi⟩, hμ, ?_⟩
    simp

/-! ## Rows with the input index -/

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- The row at the input block `b` with all its input indices `j`. -/
def fullRow (b : Fin M.blocks) (F : Fin (M.size b) → M.UnitIdx × M.UnitIdx → L.K) :
    M.UnitIdx × (M.UnitIdx × M.UnitIdx) → L.K :=
  fun q => if h : q.1.1 = b then F (h ▸ q.1.2) q.2 else 0

/-- The full bank vector: the input index `j` of the block of `x₀` moved by `α_(g₁)(e_(j,j₀))` from
the bank vector at `x₀ = (b, j₀)`. -/
def fullBankVec (g₁ g₂ : R.Perms) (x₀ z₀ x z : M.UnitIdx) :
    M.UnitIdx × (M.UnitIdx × M.UnitIdx) → L.K :=
  fun q => if h : q.1.1 = x₀.1 then
      ∑ m : Fin (M.size q.2.1.1), M.coord (R.slotAction g₁ *ᵥ M.unit x₀.1 (h ▸ q.1.2) x₀.2) q.2.1.1 q.2.1.2 m *
        M.bankVec g₁ g₂ x₀ z₀ x z (⟨q.2.1.1, m⟩, q.2.2)
    else 0

end MoritaLines

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

/-- **The bank of lines with the input index** (Lemma 15.23: the input left block is forced by the column and the
input left index ranges over the block): the rows at all input indices of the block `b` together are
zero or a multiple of one full bank vector. -/
theorem fullRow_twisted (su sv : SelWord R) (hv : ∀ s ∈ sv, M.isLine s.1) {u v : List (Fin R.letters)}
    (eu : su.letters = u) (ev : sv.letters = v)
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (g : R.Perms)
    (tw : R.Twisted laws g X)
    (rl : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) X)
    (h : R.Perms) (b c : Fin M.blocks) (k : Fin (M.size c))
    (sel : ∀ j, R.selAt laws v (R.posOf sv) *ᵥ
        (X *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
          W.castLine su eu b c j k)) =
        X *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
          W.castLine su eu b c j k)) :
    M.fullRow b (fun j => W.lineRow sv ev (X *ᵥ ((R.slotAction h ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ W.castLine su eu b c j k))) = 0 ∨
      ∃ (μ : L.K) (j₀ : Fin (M.size b)) (x z : M.UnitIdx),
        M.fullRow b (fun j => W.lineRow sv ev (X *ᵥ ((R.slotAction h ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ W.castLine su eu b c j k))) =
          μ • M.fullBankVec (g * h) h ⟨b,j₀⟩ ⟨c,k⟩ x z := by
  rcases Nat.eq_zero_or_pos (M.size b) with hb0 | hbpos
  · left
    funext q
    unfold MoritaLines.fullRow
    split_ifs with hq
    · exact absurd (hq ▸ q.1.2).2 (by omega)
    · rfl
  set j₀ : Fin (M.size b) := ⟨0, hbpos⟩
  have move : ∀ j, W.lineRow sv ev (X *ᵥ ((R.slotAction h ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ W.castLine su eu b c j k)) =
      fun p => ∑ m : Fin (M.size p.1.1), M.coord (R.slotAction (g * h) *ᵥ M.unit b j j₀) p.1.1 p.1.2 m *
        W.lineRow sv ev (X *ᵥ ((R.slotAction h ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ W.castLine su eu b c j₀ k))
          (⟨p.1.1, m⟩, p.2) := by
    intro j
    subst eu ev
    set A := (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim su.letters) (WordIdx R.letterDim su.letters) L.K))
    have hcast : ∀ j, W.castLine su rfl b c j k = W.line su b c j k := fun _ => rfl
    have hsel : selProj R laws sv *ᵥ (X *ᵥ (A *ᵥ W.castLine su rfl b c j₀ k)) = X *ᵥ (A *ᵥ W.castLine su rfl b c j₀ k) := by
      rw [R.selProj_eq_selAt laws sv]; exact sel j₀
    have mv : (leftMulR (R.regAlgebra laws) (M.unit b j j₀) ⊗ₖ (1 : Matrix (WordIdx R.letterDim su.letters)
        (WordIdx R.letterDim su.letters) L.K)) *ᵥ W.line su b c j₀ k = W.line su b c j k := by
      rw [W.line_left]; simp
    have op : X *ᵥ (A *ᵥ W.castLine su rfl b c j k) =
        (leftMulR (R.regAlgebra laws) (R.slotAction (g * h) *ᵥ M.unit b j j₀) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim sv.letters) (WordIdx R.letterDim sv.letters) L.K)) *ᵥ
          (X *ᵥ (A *ᵥ W.castLine su rfl b c j₀ k)) := by
      rw [hcast, hcast, ← mv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc X A, R.slotAction_leftMul_kron laws h, ← Matrix.mul_assoc, tw, Matrix.mulVec_mulVec,
        laws.slotAction_mul, Matrix.mul_assoc]
    have ex := W.expand4_coef4 sv hv _ hsel
    funext p
    show W.coef4 sv _ p.1.1 p.2.1 p.1.2 p.2.2 = _
    rw [op, ex, W.left_expand4, W.coef4_expand4 sv hv _ (supp_left sv _ (W.coef4_supp sv _)), ← ex]
    rfl
  rcases W.lineRow_twisted su sv hv eu ev X g tw rl h b c j₀ k (sel j₀) with h0 | ⟨μ, x, z, hμ⟩
  · left
    funext ⟨⟨b', j⟩, p⟩
    by_cases hq : b' = b
    · subst hq
      simp only [MoritaLines.fullRow, dite_true]
      rw [move j, h0]
      simp
    · simp [MoritaLines.fullRow, hq]
  · right
    refine ⟨μ, j₀, x, z, ?_⟩
    funext ⟨⟨b', j⟩, p⟩
    by_cases hq : b' = b
    · subst hq
      simp only [MoritaLines.fullRow, MoritaLines.fullBankVec, dite_true, Pi.smul_apply, smul_eq_mul]
      rw [move j, hμ]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    · simp [MoritaLines.fullRow, MoritaLines.fullBankVec, hq]

end WordLines

end SymPlGH.Evaluation.Odd.Record
