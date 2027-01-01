module

public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupMoves
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZLineCups

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 17.6, Lemma 17.21: closures as partial traces

In a regular fibre the coordinate space of a word `W` between the face labels `a` and `b` is `R.Idx W a b`, the space
of the maps from `a` to `W ⊗ b`; a word `U ⊗ W` has the coordinates of `U` and of `W` joined over the face label `m`
between them, through the unitary tensor structure `J`. A cup `ω : ∅ → W ⊗ W̄` is standard when every component of it
is unitary (`CupStandard`).

* `closeRight ω T`: a map `T` from `U ⊗ W` to `U' ⊗ W` with `W` closed on the right by `ω` and the adjoint of `ω`;
  `closeLeft ω T`: a map from `W ⊗ U` to `W ⊗ U'` with `W` closed on the left by a cup `ω : ∅ → W̄ ⊗ W` and its
  adjoint.
* `CupStandard.map_closeRight`: for a standard cup, the coordinates of `closeRight ω T` between the face labels `a`
  and `c` are the partial trace of the coordinates of `T` over the coordinate space of `W`, summed over the face labels
  `b` of the face that the closing encloses: the entry at `(i', i)` is
  `∑_b ∑_k (Jᴴ F(T) J)((c, i', k), (c, i, k))`, `k` running over the coordinates of `W` between `c` and `b`.
* `CupStandard.map_closeLeft`: the same on the left.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open scoped Matrix Kronecker BigOperators

variable {L : Type} {F : Alphabet L}

/-- The right unitor of a word, as a generated map. -/
abbrev spanUnitR (X : Word L) : F.homSpan (.tensor X .empty) X :=
  ⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩

/-- **Opening a cup on the right of a word**: `U → U ⊗ ∅ → U ⊗ (W ⊗ W̄) → (U ⊗ W) ⊗ W̄`. -/
abbrev openRight (U : Word L) {W Wb : Word L} (ω : F.homSpan .empty (.tensor W Wb)) :
    F.homSpan U (.tensor (.tensor U W) Wb) :=
  spanComp (spanComp (spanAdj (spanUnitR U)) (spanTensor (spanId U) ω)) (spanAdj (spanAssoc U W Wb))

/-- **A map with `W` closed on the right by its cup and the adjoint of the cup**: for `T : U ⊗ W → U' ⊗ W` and a cup
`ω : ∅ → W ⊗ W̄`, the map `U → (U ⊗ W) ⊗ W̄ → (U' ⊗ W) ⊗ W̄ → U'`. -/
def closeRight {U U' W Wb : Word L} (ω : F.homSpan .empty (.tensor W Wb))
    (T : F.homSpan (.tensor U W) (.tensor U' W)) : F.homSpan U U' :=
  spanComp (openRight U ω) (spanComp (spanTensor T (spanId Wb)) (spanAdj (openRight U' ω)))

/-- **Opening a cup on the left of a word**: `U → ∅ ⊗ U → (W̄ ⊗ W) ⊗ U → W̄ ⊗ (W ⊗ U)`. -/
abbrev openLeft (U : Word L) {W Wb : Word L} (ω : F.homSpan .empty (.tensor Wb W)) :
    F.homSpan U (.tensor Wb (.tensor W U)) :=
  spanComp (spanComp (spanAdj (spanUnitL U)) (spanTensor ω (spanId U))) (spanAssoc Wb W U)

/-- **A map with `W` closed on the left by its cup and the adjoint of the cup**: for `T : W ⊗ U → W ⊗ U'` and a cup
`ω : ∅ → W̄ ⊗ W`, the map `U → W̄ ⊗ (W ⊗ U) → W̄ ⊗ (W ⊗ U') → U'`. -/
def closeLeft {U U' W Wb : Word L} (ω : F.homSpan .empty (.tensor Wb W))
    (T : F.homSpan (.tensor W U) (.tensor W U')) : F.homSpan U U' :=
  spanComp (openLeft U ω) (spanComp (spanTensor (spanId Wb) T) (spanAdj (openLeft U' ω)))

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-! ## Relative tensor vectors -/

theorem relTensorVec_sum_right {ι : Type} {I₁ I₂ : Lab → Type} (b : Lab) (S : Finset ι) (x : I₁ b → ℂ)
    (y : ι → I₂ b → ℂ) : relTensorVec b x (∑ k ∈ S, y k) = ∑ k ∈ S, relTensorVec b x (y k) := by
  funext p
  simp only [relTensorVec, Finset.sum_apply]
  split_ifs with h
  · subst h; simp [Finset.mul_sum]
  · simp

theorem relTensorVec_sum_left' {ι : Type} {I₁ I₂ : Lab → Type} (b : Lab) (S : Finset ι) (x : ι → I₁ b → ℂ)
    (y : I₂ b → ℂ) : relTensorVec b (∑ k ∈ S, x k) y = ∑ k ∈ S, relTensorVec b (x k) y := by
  funext p
  simp only [relTensorVec, Finset.sum_apply]
  split_ifs with h
  · subst h; simp [Finset.sum_mul]
  · simp

theorem relTensorVec_smul_right' {I₁ I₂ : Lab → Type} (b : Lab) (r : ℂ) (x : I₁ b → ℂ) (y : I₂ b → ℂ) :
    relTensorVec b x (r • y) = r • relTensorVec b x y := by
  funext p
  simp only [relTensorVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem relTensorVec_smul_left' {I₁ I₂ : Lab → Type} (b : Lab) (r : ℂ) (x : I₁ b → ℂ) (y : I₂ b → ℂ) :
    relTensorVec b (r • x) y = r • relTensorVec b x y := by
  funext p
  simp only [relTensorVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- A vector is the sum of its coordinates on the standard basis. -/
theorem eq_sum_single' {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) : v = ∑ s, v s • Pi.single s 1 := by
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ## The fibre of an opened cup -/

/-- The inverse right unitor on a fibre vector is the tensor structure on the vector and the unit point. -/
theorem map_unitRInv_mulVec (X : Word L) (k l : Lab) (x : R.Idx X k l → ℂ) :
    R.map (spanAdj (spanUnitR X)) k l *ᵥ x = R.J X .empty k l *ᵥ relTensorVec l x (Pi.single (R.unitPt l) 1) := by
  have h := R.J_unitR X k l x
  have hiso := map_isometry R (spanUnitR X) (ofEquiv_adj_mul _) k l
  conv_lhs => rw [← h]
  rw [R.map_adjoint (spanUnitR X), Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec]

/-- The vector of the cup through the tensor structure, expanded on the components. -/
theorem J_cupVec_eq_sum {W Wb : Word L} (ω : F.homSpan .empty (.tensor W Wb)) (c : Lab) :
    R.J W Wb c c *ᵥ cupVec R ω c =
      ∑ b, ∑ k, ∑ j, cupComp R ω c b k j • (R.J W Wb c c *ᵥ relTensorVec b (Pi.single k 1) (Pi.single j 1)) := by
  conv_lhs => rw [eq_sum_single' (cupVec R ω c)]
  rw [Matrix.mulVec_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, regRelTensorVec_single, cupComp_apply]

/-- **The fibre of the opened cup on the right** at the labels `a, c`: the vector `x` goes to the sum, over the face
labels `b` inside the cup and the coordinates `k, j` of the two legs, of the component of the cup times
`J (J (x ⊗ e_k) ⊗ e_j)`. -/
theorem map_openRight_mulVec (U : Word L) {W Wb : Word L} (ω : F.homSpan .empty (.tensor W Wb)) (a c : Lab)
    (x : R.Idx U a c → ℂ) :
    R.map (openRight U ω) a c *ᵥ x =
      ∑ b, ∑ k, ∑ j, cupComp R ω c b k j • (R.J (.tensor U W) Wb a c *ᵥ
        relTensorVec b (R.J U W a b *ᵥ relTensorVec c x (Pi.single k 1)) (Pi.single j 1)) := by
  have hiso := map_isometry R (spanAssoc U W Wb) (ofEquiv_adj_mul _) a c
  rw [R.map_comp, R.map_comp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, map_unitRInv_mulVec, R.j_natural,
    R.map_one, Matrix.one_mulVec, map_mulVec_unitPt, J_cupVec_eq_sum, relTensorVec_sum_right, Matrix.mulVec_sum,
    Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [relTensorVec_sum_right, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [relTensorVec_sum_right, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [relTensorVec_smul_right', Matrix.mulVec_smul, Matrix.mulVec_smul, ← R.J_assoc U W Wb a c b c x,
    R.map_adjoint (spanAssoc U W Wb), Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec]

/-- `E ⊗ 1` on the vector of a matrix `W`, for a rectangular `E`, is the vector of `E W`. -/
theorem kron_one_mulVec_apply {γ γ' δ : Type} [Fintype γ] [Fintype δ] [DecidableEq δ] (W : Matrix γ δ ℂ)
    (E : Matrix γ' γ ℂ) (i : γ') (j : δ) :
    ((E ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ fun q : γ × δ => W q.1 q.2) (i, j) = (E * W) i j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [ite_true, mul_one]
  · intro j' _ hj'
    simp [Ne.symm hj']
  · simp

/-- `1 ⊗ E` on the vector of a matrix `W`, for a rectangular `E`, is the vector of `W Eᵀ`. -/
theorem one_kron_mulVec_apply {γ δ δ' : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] (W : Matrix γ δ ℂ)
    (E : Matrix δ' δ ℂ) (i : γ) (j : δ') :
    (((1 : Matrix γ γ ℂ) ⊗ₖ E) *ᵥ fun q : γ × δ => W q.1 q.2) (i, j) = (W * Eᵀ) i j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply,
    transpose_apply]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, one_mul]
    exact Finset.sum_congr rfl fun j' _ => mul_comm _ _
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ => by simp [Ne.symm hi']
  · simp

/-! ## Closing on the right -/

/-- **The column of the tensor structure at a coordinate of the left word**: the coordinates of `U ⊗ W` between `a`
and `b` against the coordinates `k` of `W` between `c` and `b`, at the coordinate `i` of `U` between `a` and `c`. -/
def colJ (U W : Word L) (a c b : Lab) (i : R.Idx U a c) : Matrix (R.Idx (.tensor U W) a b) (R.Idx W c b) ℂ :=
  fun p k => R.J U W a b p ⟨c, (i, k)⟩

/-- The tensor structure on `e_i ⊗ e_k` is the column `(c, i, k)`. -/
theorem J_relTensorVec_single (U W : Word L) (a c b : Lab) (i : R.Idx U a c) (k : R.Idx W c b) :
    R.J U W a b *ᵥ relTensorVec c (Pi.single i 1) (Pi.single k 1) = fun p => colJ R U W a c b i p k := by
  rw [regRelTensorVec_single, mulVec_single_one]
  rfl

/-- **The vector of the opened cup on the right** at a coordinate `i` of `U`: on the block of the enclosed label `b`
it is the matrix `colJ · C_b`, with `C_b` the component of the cup. -/
def openVec {U W Wb : Word L} (ω : F.homSpan .empty (.tensor W Wb)) (a c : Lab) (i : R.Idx U a c) :
    (Σ m, R.Idx (.tensor U W) a m × R.Idx Wb m c) → ℂ :=
  fun q => (colJ R U W a c q.1 i * cupComp R ω c q.1) q.2.1 q.2.2

theorem map_openRight_single (U : Word L) {W Wb : Word L} (ω : F.homSpan .empty (.tensor W Wb)) (a c : Lab)
    (i : R.Idx U a c) :
    R.map (openRight U ω) a c *ᵥ Pi.single i 1 = R.J (.tensor U W) Wb a c *ᵥ openVec R ω a c i := by
  rw [map_openRight_mulVec]
  simp only [J_relTensorVec_single, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  congr 1
  funext ⟨b', p, j'⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b']
  · simp only [relTensorVec_apply_same, Pi.single_apply, mul_ite, mul_one, mul_zero, openVec, Matrix.mul_apply]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro b _ hb
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => by
      rw [relTensorVec_apply_ne _ _ (Ne.symm hb), mul_zero]
  · simp

/-- The tensor structure is an isometry for the pairing of two vectors. -/
theorem star_mulVec_dotProduct_mulVec {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ)
    (hA : Aᴴ * A = 1) (v w : n → ℂ) : star (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = star v ⬝ᵥ w := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

/-- An entry of `Aᴴ B` is the pairing of two columns. -/
theorem conjTranspose_mul_apply_eq {m n n' : Type} [Fintype m] [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] (A : Matrix m n ℂ) (B : Matrix m n' ℂ) (i : n) (i' : n') :
    (Aᴴ * B) i i' = star (A *ᵥ Pi.single i 1) ⬝ᵥ (B *ᵥ Pi.single i' 1) := by
  rw [mulVec_single_one, mulVec_single_one, Matrix.mul_apply]
  simp only [dotProduct, Pi.star_apply, conjTranspose_apply]
  rfl

/-- **The trace identity of a unitary pairing**: `∑ (A C)ᴴ ⊙ T (B C) = tr(Aᴴ T B)` when `C Cᴴ = 1`. -/
theorem sum_star_mul_cup {π π' κ ι : Type} [Fintype π] [Fintype π'] [Fintype κ] [Fintype ι] [DecidableEq κ]
    (A : Matrix π κ ℂ) (B : Matrix π' κ ℂ) (T : Matrix π π' ℂ) (C : Matrix κ ι ℂ) (hC : C * Cᴴ = 1) :
    ∑ p, ∑ j, star ((A * C) p j) * (T * (B * C)) p j = (Aᴴ * T * B).trace := by
  have e : ∑ p, ∑ j, star ((A * C) p j) * (T * (B * C)) p j = ((A * C)ᴴ * (T * (B * C))).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
    rw [Finset.sum_comm]
  rw [e, conjTranspose_mul]
  have e2 : Cᴴ * Aᴴ * (T * (B * C)) = Cᴴ * (Aᴴ * T * B * C) := by simp only [Matrix.mul_assoc]
  rw [e2, Matrix.trace_mul_comm, Matrix.mul_assoc (Aᴴ * T * B), hC, Matrix.mul_one]

/-- **Closing on the right is the partial trace** (Section 17.6, Lemma 17.21): for a
standard cup `ω : ∅ → W ⊗ W̄` and a map `T` from `U ⊗ W` to `U' ⊗ W`, the coordinates of `T` with `W` closed on the
right by `ω` and its adjoint, between the face labels `a` and `c`, are the partial trace of the coordinates of `T` over
the coordinate space of `W` between `c` and the face label `b` of the enclosed face, summed over `b`. -/
theorem CupStandard.map_closeRight {U U' W Wb : Word L} {ω : F.homSpan .empty (.tensor W Wb)} (h : CupStandard R ω)
    (T : F.homSpan (.tensor U W) (.tensor U' W)) (a c : Lab) (i' : R.Idx U' a c) (i : R.Idx U a c) :
    R.map (closeRight ω T) a c i' i =
      ∑ b, ∑ k : R.Idx W c b, ((R.J U' W a b)ᴴ * R.map T a b * R.J U W a b) ⟨c, (i', k)⟩ ⟨c, (i, k)⟩ := by
  have hmap : R.map (closeRight ω T) a c =
      (R.map (openRight U' ω) a c)ᴴ * (R.map (spanTensor T (spanId Wb)) a c * R.map (openRight U ω) a c) := by
    rw [closeRight, R.map_comp, R.map_comp, R.map_adjoint, Matrix.mul_assoc]
  rw [hmap, conjTranspose_mul_apply_eq, ← Matrix.mulVec_mulVec, map_openRight_single, map_openRight_single,
    Matrix.mulVec_mulVec, RegularFibre.J_natural_matrix, ← Matrix.mulVec_mulVec,
    star_mulVec_dotProduct_mulVec _ (R.j_unitary _ _ a c).1]
  simp only [R.map_one, regRelKron, dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hblock : ∀ (p : R.Idx (.tensor U' W) a b) (j : R.Idx Wb b c),
      (blockDiagonal' (fun m => R.map T a m ⊗ₖ (1 : Matrix (R.Idx Wb m c) (R.Idx Wb m c) ℂ)) *ᵥ
        openVec R ω a c i) ⟨b, (p, j)⟩ = (R.map T a b * (colJ R U W a c b i * cupComp R ω c b)) p j := by
    intro p j
    rw [blockDiagonal'_mulVec_apply]
    exact kron_one_mulVec_apply (colJ R U W a c b i * cupComp R ω c b) (R.map T a b) p j
  simp only [Pi.star_apply, hblock, openVec]
  rw [sum_star_mul_cup _ _ _ _ (h c b).1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, colJ, conjTranspose_apply]

/-! ## Closing on the left -/

/-- **The fibre of the opened cup on the left** at the labels `a, c`: the vector `x` goes to the sum, over the face
labels `b` inside the cup and the coordinates `k, j` of the two legs, of the component of the cup times
`J (e_k ⊗ J (e_j ⊗ x))`. -/
theorem map_openLeft_mulVec (U : Word L) {W Wb : Word L} (ω : F.homSpan .empty (.tensor Wb W)) (a c : Lab)
    (x : R.Idx U a c → ℂ) :
    R.map (openLeft U ω) a c *ᵥ x =
      ∑ b, ∑ k, ∑ j, cupComp R ω a b k j • (R.J Wb (.tensor W U) a c *ᵥ
        relTensorVec b (Pi.single k 1) (R.J W U b c *ᵥ relTensorVec a (Pi.single j 1) x)) := by
  rw [R.map_comp, R.map_comp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, map_unitLInv_mulVec, R.j_natural,
    R.map_one, Matrix.one_mulVec, map_mulVec_unitPt, J_cupVec_eq_sum, relTensorVec_sum_left', Matrix.mulVec_sum,
    Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [relTensorVec_sum_left', Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [relTensorVec_sum_left', Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [relTensorVec_smul_left', Matrix.mulVec_smul, Matrix.mulVec_smul, R.J_assoc Wb W U a b a c]

/-- **The column of the tensor structure at a coordinate of the right word**: the coordinates of `W ⊗ U` between `b`
and `c` against the coordinates `j` of `W` between `b` and `a`, at the coordinate `i` of `U` between `a` and `c`. -/
def colJL (W U : Word L) (b a c : Lab) (i : R.Idx U a c) : Matrix (R.Idx (.tensor W U) b c) (R.Idx W b a) ℂ :=
  fun p j => R.J W U b c p ⟨a, (j, i)⟩

/-- **The vector of the opened cup on the left** at a coordinate `i` of `U`: on the block of the enclosed label `b`
it is the matrix `C_b · colJLᵀ`. -/
def openVecL {U W Wb : Word L} (ω : F.homSpan .empty (.tensor Wb W)) (a c : Lab) (i : R.Idx U a c) :
    (Σ m, R.Idx Wb a m × R.Idx (.tensor W U) m c) → ℂ :=
  fun q => (cupComp R ω a q.1 * (colJL R W U q.1 a c i)ᵀ) q.2.1 q.2.2

theorem map_openLeft_single (U : Word L) {W Wb : Word L} (ω : F.homSpan .empty (.tensor Wb W)) (a c : Lab)
    (i : R.Idx U a c) :
    R.map (openLeft U ω) a c *ᵥ Pi.single i 1 = R.J Wb (.tensor W U) a c *ᵥ openVecL R ω a c i := by
  rw [map_openLeft_mulVec]
  have hc : ∀ b (j : R.Idx W b a), R.J W U b c *ᵥ relTensorVec a (Pi.single j 1) (Pi.single i 1) =
      fun p => colJL R W U b a c i p j := by
    intro b j
    rw [regRelTensorVec_single, mulVec_single_one]
    rfl
  simp only [hc, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  congr 1
  funext ⟨b', k', p⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b']
  · simp only [relTensorVec_apply_same, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, openVecL,
      Matrix.mul_apply, transpose_apply]
    rw [Fintype.sum_eq_single k' fun x hx => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]]
    simp only [ite_true]
  · intro b _ hb
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => by
      rw [relTensorVec_apply_ne _ _ (Ne.symm hb), mul_zero]
  · simp

/-- **The trace identity of a unitary pairing, on the left**: `∑ (C Aᵀ)ᴴ ⊙ (C Bᵀ Tᵀ) = tr(Aᴴ T B)` when `Cᴴ C = 1`. -/
theorem sum_star_mul_cup_left {π π' κ ι : Type} [Fintype π] [Fintype π'] [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : Matrix π ι ℂ) (B : Matrix π' ι ℂ) (T : Matrix π π' ℂ) (C : Matrix κ ι ℂ) (hC : Cᴴ * C = 1) :
    ∑ k, ∑ p, star ((C * Aᵀ) k p) * (C * Bᵀ * Tᵀ) k p = (Aᴴ * T * B).trace := by
  have e : ∑ k, ∑ p, star ((C * Aᵀ) k p) * (C * Bᵀ * Tᵀ) k p = ((C * Aᵀ)ᴴ * (C * Bᵀ * Tᵀ)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
    rw [Finset.sum_comm]
  rw [e, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hC, Matrix.one_mul,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, ← transpose_mul, Matrix.trace_transpose,
    Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- **Closing on the left is the partial trace** (Section 17.6, Lemma 17.21): for a
standard cup `ω : ∅ → W̄ ⊗ W` and a map `T` from `W ⊗ U` to `W ⊗ U'`, the coordinates of `T` with `W` closed on the
left by `ω` and its adjoint, between the face labels `a` and `c`, are the partial trace of the coordinates of `T` over
the coordinate space of `W` between the face label `b` of the enclosed face and `a`, summed over `b`. -/
theorem CupStandard.map_closeLeft {U U' W Wb : Word L} {ω : F.homSpan .empty (.tensor Wb W)} (h : CupStandard R ω)
    (T : F.homSpan (.tensor W U) (.tensor W U')) (a c : Lab) (i' : R.Idx U' a c) (i : R.Idx U a c) :
    R.map (closeLeft ω T) a c i' i =
      ∑ b, ∑ j : R.Idx W b a, ((R.J W U' b c)ᴴ * R.map T b c * R.J W U b c) ⟨a, (j, i')⟩ ⟨a, (j, i)⟩ := by
  have hmap : R.map (closeLeft ω T) a c =
      (R.map (openLeft U' ω) a c)ᴴ * (R.map (spanTensor (spanId Wb) T) a c * R.map (openLeft U ω) a c) := by
    rw [closeLeft, R.map_comp, R.map_comp, R.map_adjoint, Matrix.mul_assoc]
  rw [hmap, conjTranspose_mul_apply_eq, ← Matrix.mulVec_mulVec, map_openLeft_single, map_openLeft_single,
    Matrix.mulVec_mulVec, RegularFibre.J_natural_matrix, ← Matrix.mulVec_mulVec,
    star_mulVec_dotProduct_mulVec _ (R.j_unitary _ _ a c).1]
  simp only [R.map_one, regRelKron, dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hblock : ∀ (k : R.Idx Wb a b) (p : R.Idx (.tensor W U') b c),
      (blockDiagonal' (fun m => (1 : Matrix (R.Idx Wb a m) (R.Idx Wb a m) ℂ) ⊗ₖ R.map T m c) *ᵥ
        openVecL R ω a c i) ⟨b, (k, p)⟩ = (cupComp R ω a b * (colJL R W U b a c i)ᵀ * (R.map T b c)ᵀ) k p := by
    intro k p
    rw [blockDiagonal'_mulVec_apply]
    exact one_kron_mulVec_apply (cupComp R ω a b * (colJL R W U b a c i)ᵀ) (R.map T b c) k p
  simp only [Pi.star_apply, hblock, openVecL]
  rw [sum_star_mul_cup_left _ _ _ _ (h a b).2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, colJL, conjTranspose_apply]

end SymPlGH.Paper.Section17
