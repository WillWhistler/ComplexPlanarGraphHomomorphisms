module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules
public import SymPlGH.Evaluation.Odd.Codes.BundleCode
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnitCoherence
public import SymPlGH.Evaluation.Frames.CarrierRightUnit
public import SymPlGH.Evaluation.Odd.Fine.BankTransport
public import SymPlGH.Core.Native.NativeOccupiedPairingMatrix
public import SymPlGH.Evaluation.Frames.LeftTensorOneKron
public import SymPlGH.Evaluation.Frames.FrameCutMaps
public import SymPlGH.Evaluation.Odd.Structure.ShoreSide

@[expose] public section

attribute [local simp] Function.swap

/-!
# The half-passage of an opened word through a letter, from the reading of the passage of its word

Lemma 15.17 (the half-passages through `V` and `Vᵛ`, natural for products and units), Section 13 (the passages
of the codes: the passage through a product is the successive passage; the tensor rule carries the second branch
past `F(Y)` by the passage, the multiplication map).

A word `X` opened at the points `A` of a pair of slots has coordinates `A × X`. A passage of the word through a letter
`Y`, read at the points (`R`, on `A × (X × Y)` to `A × (Y × X)`), followed by the passage `c` of the points past the
letter, is the half-passage of the opened word through the letter (`letterMat`). It is natural for every map whose
reading the passage carries across the letter (`letterMat_natural`), isometric and coisometric where the reading is,
natural for the unit read on the unit of the COPY algebra of the points (`letterMat_unit`), and natural for the product
read through the multiplication map (`letterMat_mul`): the passage of the cable of the word over two copies, read
through the multiplication map, is the successive passage of the two openings (`letterMat_pair_jt`). The passage of
the points past the letter is a unitary magic array: its blocks are orthogonal projections resolving the identity in
rows and columns.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Codes SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames.CodeFamily.Carrier
open scoped Kronecker

/-! ### The half-passage of an opened word through a letter -/

section LetterMat

variable {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The half-passage of an opened word through a letter, from the reading of the passage of its word**: the reading
`R` of the passage of the word through the letter, the points of the pair at their place, followed by the passage `c`
of the points past the letter. -/
def letterMat (c : Matrix (Y × A) (A × Y) ℂ) (R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ) :
    Matrix (Y × (A × X)) ((A × X) × Y) ℂ :=
  (passInMat c X * R).submatrix id (Equiv.prodAssoc A X Y)

/-- `E ⊗ 1` is the right tensor matrix of `E` reindexed by associativity. -/
theorem kron_one_eq_rtensorMat {X' : Type} [Fintype X'] [DecidableEq X'] (E : Matrix (A × X) (A × X') ℂ) :
    E ⊗ₖ (1 : Matrix Y Y ℂ) =
      (rtensorMat E Y).submatrix (Equiv.prodAssoc A X Y) (Equiv.prodAssoc A X' Y) := by
  ext ⟨⟨a, x⟩, y⟩ ⟨⟨a', x'⟩, y'⟩
  simp [rtensorMat, kroneckerMap_apply]

/-- A product with a column-reindexed matrix is the column-reindexed product. -/
theorem letterMat_mul_submatrix {l m n o : Type} [Fintype m] (M : Matrix l m ℂ) (N : Matrix m n ℂ) (e : o → n) :
    M * N.submatrix id e = (M * N).submatrix id e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

/-- Reindexing the columns of `M` along `e` before multiplying by `N` is reindexing the rows of `N`
    along `e⁻¹`. -/
theorem submatrix_id_equiv_mul {l m n o : Type} [Fintype m] [Fintype o] (M : Matrix l m ℂ) (N : Matrix o n ℂ)
    (e : o ≃ m) : M.submatrix id e * N = M * N.submatrix e.symm id := by
  calc M.submatrix id e * N = M.submatrix id e * (N.submatrix e.symm id).submatrix e id := by
        rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Function.comp_id, Matrix.submatrix_id_id]
    _ = M * N.submatrix e.symm id := by rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- The letter matrix followed by a Kronecker factor. -/
theorem letterMat_mul_kron {X' : Type} [Fintype X'] [DecidableEq X'] (c : Matrix (Y × A) (A × Y) ℂ)
    (R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ) (E : Matrix (A × X) (A × X') ℂ) :
    letterMat c R * (E ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (passInMat c X * R * rtensorMat E Y).submatrix id (Equiv.prodAssoc A X' Y) := by
  rw [letterMat, kron_one_eq_rtensorMat, Matrix.submatrix_mul_equiv]

/-- **The half-passage is natural for a map read through the passage of the points**: if the reading of the passage
of the word carries a map `M` on its source to `M` carried past the letter by the points, the half-passage carries
`M ⊗ 1` to `1 ⊗ M`. -/
theorem letterMat_natural {X' : Type} [Fintype X'] [DecidableEq X'] {c : Matrix (Y × A) (A × Y) ℂ}
    {R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ} {R' : Matrix (A × (Y × X')) (A × (X' × Y)) ℂ}
    {M : Matrix (A × X) (A × X') ℂ} (hc : c * cᴴ = 1) (hN : R * rtensorMat M Y = ltensorMat c M * R') :
    letterMat c R * (M ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ M) * letterMat c R' := by
  rw [letterMat_mul_kron, letterMat, letterMat_mul_submatrix, Matrix.mul_assoc, hN, ltensorMat]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp only [← Matrix.mul_assoc]
  rw [passInMat_mul_adj c hc, Matrix.one_mul]

/-- **The half-passage keeps a range read through the passage of the points.** -/
theorem letterMat_range {c : Matrix (Y × A) (A × Y) ℂ} {R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ}
    {E : Matrix (A × X) (A × X) ℂ} (hc : c * cᴴ = 1) (hN : R * rtensorMat E Y = ltensorMat c E * R) :
    letterMat c R * (E ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ E) * letterMat c R :=
  letterMat_natural hc hN

/-- For an isometric passage `c`, the adjoint of the letter matrix times the letter matrix is `Rᴴ
    R`, reindexed by associativity. -/
theorem letterMat_adj_mul (c : Matrix (Y × A) (A × Y) ℂ) (R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ)
    (hc' : cᴴ * c = 1) :
    (letterMat c R)ᴴ * letterMat c R = (Rᴴ * R).submatrix (Equiv.prodAssoc A X Y) (Equiv.prodAssoc A X Y) := by
  rw [letterMat, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (passInMat c X)ᴴ, passInMat_adj_mul c hc',
    Matrix.one_mul]

/-- The letter matrix times its adjoint is `P R Rᴴ Pᴴ` with `P` the passage-in matrix of `c`. -/
theorem letterMat_mul_adj (c : Matrix (Y × A) (A × Y) ℂ) (R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ) :
    letterMat c R * (letterMat c R)ᴴ = passInMat c X * R * Rᴴ * (passInMat c X)ᴴ := by
  rw [letterMat, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **The half-passage is an isometry on the range**: from `Rᴴ R (E ⊗ 1) = E ⊗ 1` for the reading. -/
theorem letterMat_iso {c : Matrix (Y × A) (A × Y) ℂ} {R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ}
    {E : Matrix (A × X) (A × X) ℂ} (hc' : cᴴ * c = 1) (hU : Rᴴ * R * rtensorMat E Y = rtensorMat E Y) :
    (letterMat c R)ᴴ * letterMat c R * (E ⊗ₖ (1 : Matrix Y Y ℂ)) = E ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [letterMat_adj_mul c R hc', kron_one_eq_rtensorMat, Matrix.submatrix_mul_equiv, hU]

/-- **The half-passage is a coisometry on the range**: from `R Rᴴ (E carried past the letter) = E carried past the
letter` for the reading. -/
theorem letterMat_coiso {c : Matrix (Y × A) (A × Y) ℂ} {R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ}
    {E : Matrix (A × X) (A × X) ℂ} (hc : c * cᴴ = 1) (hU : R * Rᴴ * ltensorMat c E = ltensorMat c E) :
    letterMat c R * (letterMat c R)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ E) = (1 : Matrix Y Y ℂ) ⊗ₖ E := by
  have hP := passInMat_mul_adj c hc (Y := X)
  rw [letterMat_mul_adj]
  calc passInMat c X * R * Rᴴ * (passInMat c X)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ E)
      = passInMat c X * (R * Rᴴ * ltensorMat c E) * (passInMat c X)ᴴ := by
        rw [ltensorMat]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc _ (passInMat c X) (passInMat c X)ᴴ, hP, Matrix.mul_one]
    _ = (1 : Matrix Y Y ℂ) ⊗ₖ E := by
        rw [hU, ltensorMat]
        simp only [← Matrix.mul_assoc]
        rw [hP, Matrix.one_mul, Matrix.mul_assoc, hP, Matrix.mul_one]

/-- The tensor rule of a map beside a word whose identity reads as `1`: the map tensored with the identity. -/
theorem ltensorMat_one_mul_rtensorMat {Z W Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
    [Fintype Z'] [DecidableEq Z'] {c : Matrix (W × A) (A × W) ℂ} (hc : cᴴ * c = 1) {Mid : Matrix (A × Z) (A × Z) ℂ}
    (hMid : Mid = 1) (M : Matrix (A × W) (A × Z') ℂ) : ltensorMat c Mid * rtensorMat M Z = rtensorMat M Z := by
  rw [hMid, ltensorMat_one c hc, Matrix.one_mul]

end LetterMat

/-! ### The unit law -/

section LetterUnit

variable {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The left unitor matrix beside an identity is an isometry. -/
theorem one_kron_leftUnitorMat_adj_mul :
    ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y)ᴴ * ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    leftUnitorMat_conjTranspose_mul, one_kronecker_one]

/-- **The unit column of the COPY algebra carried past the letter by the points**, through the unitors, is the passage
across the empty cable: the rows of the blocks of the magic passage sum to the identity. -/
theorem passInMat_unitors_colA {c : Matrix (Y × A) (A × Y) ℂ} (hrow : ∀ a, ∑ t, passageBlock c a t = 1) :
    (passInMat c Unit * ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat Y)ᴴ *
        ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y)).submatrix id (Equiv.prodAssoc A Unit Y) *
      (BundleCodeReads.colA A ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ BundleCodeReads.colA A) * unitCarrierPassage (H := Y) := by
  ext ⟨y, a, ⟨⟩⟩ ⟨⟨⟩, y'⟩
  have h := congrFun (congrFun (hrow a) y) y'
  rw [Matrix.sum_apply] at h
  simp only [passageBlock] at h
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passInMat, Matrix.of_apply, kroneckerMap_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, conjTranspose_apply, Matrix.one_apply, leftUnitorMat,
    rightUnitorMat, unitCarrierPassage, BundleCodeReads.colA, Fintype.univ_punit, Finset.sum_singleton]
  have hs : ∀ (p : Prop) [Decidable p] (z w : ℂ), star (if p then z else w) = if p then star z else star w :=
    fun p _ z w => by split_ifs <;> rfl
  simp only [hs, star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [h, Matrix.one_apply]

/-- **The half-passage passes the unit read on the unit of the COPY algebra** (the unit law): if the reading of the
passage carries the unit `u` on its source to `u` carried past the letter, through the unitors, the half-passage passes
`u η` across the letter, for a unitary passage of the points whose block rows sum to the identity. -/
theorem letterMat_unit {c : Matrix (Y × A) (A × Y) ℂ} {R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ}
    {u : Matrix (A × X) (A × Unit) ℂ} (hc : c * cᴴ = 1) (hrow : ∀ a, ∑ t, passageBlock c a t = 1)
    (hU : R * rtensorMat u Y * ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y)ᴴ =
      ltensorMat c u * ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat Y)ᴴ) :
    MatrixPassNatural (unitCarrierPassage (H := Y)) (letterMat c R) (u * BundleCodeReads.colA A) := by
  unfold MatrixPassNatural
  have h1 : (u * BundleCodeReads.colA A) ⊗ₖ (1 : Matrix Y Y ℂ) =
      (u ⊗ₖ (1 : Matrix Y Y ℂ)) * (BundleCodeReads.colA A ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have h3 : passInMat c X * R * rtensorMat u Y =
      ((1 : Matrix Y Y ℂ) ⊗ₖ u) * (passInMat c Unit * ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat Y)ᴴ *
        ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y)) := by
    calc passInMat c X * R * rtensorMat u Y
        = passInMat c X * (R * rtensorMat u Y * ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y)ᴴ) *
            ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y) := by
          simp only [Matrix.mul_assoc, one_kron_leftUnitorMat_adj_mul, Matrix.mul_one]
      _ = ((1 : Matrix Y Y ℂ) ⊗ₖ u) * (passInMat c Unit * ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat Y)ᴴ *
            ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y)) := by
          rw [hU, ltensorMat]
          simp only [← Matrix.mul_assoc]
          rw [passInMat_mul_adj c hc, Matrix.one_mul]
  rw [h1, ← Matrix.mul_assoc, letterMat_mul_kron, h3, ← letterMat_mul_submatrix, Matrix.mul_assoc,
    passInMat_unitors_colA hrow, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

/-- **The unit law of the half-passage from the readings of the unit law of the passage**: the reading `G₀` of the
unit passed through the letter after the inverse left unitor, and the reading `G₂` of the unit beside the letter after
the inverse right unitor, through the readings of the unitors and of the whiskerings. -/
theorem letterMat_unit_of_reads {c : Matrix (Y × A) (A × Y) ℂ} {R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ}
    {u : Matrix (A × X) (A × Unit) ℂ} (hc : c * cᴴ = 1) (hrow : ∀ a, ∑ t, passageBlock c a t = 1)
    {G₀ G₂ : Matrix (A × (Y × X)) (A × Y) ℂ} {G₁ : Matrix (A × (Y × X)) (A × (Unit × Y)) ℂ}
    {G₃ : Matrix (A × (Y × X)) (A × (Y × Unit)) ℂ} {G₄ : Matrix (A × (X × Y)) (A × (Unit × Y)) ℂ}
    (h₀ : G₀ = G₁ * ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y)ᴴ) (h₁ : G₁ = R * G₄) (h₄ : G₄ = rtensorMat u Y)
    (h₂ : G₂ = G₃ * ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat Y)ᴴ) (h₃ : G₃ = ltensorMat c u) (h : G₀ = G₂) :
    MatrixPassNatural (unitCarrierPassage (H := Y)) (letterMat c R) (u * BundleCodeReads.colA A) :=
  letterMat_unit hc hrow (by rw [← h₄, ← h₁, ← h₀, h, h₂, h₃])

/-- **The passage of the points past the letter, through the unitors of the empty word**, carries each point to its
column: on the columns of the points it is the passage `c`. -/
theorem passInMat_unitors_pin (c : Matrix (Y × A) (A × Y) ℂ) :
    (passInMat c Unit * ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat Y)ᴴ *
        ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y)).submatrix id (Equiv.prodAssoc A Unit Y) *
      ((rightUnitorMat A)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (rightUnitorMat A)ᴴ) * c := by
  ext ⟨y, a, ⟨⟩⟩ ⟨a', y'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passInMat, Matrix.of_apply, kroneckerMap_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, conjTranspose_apply, Matrix.one_apply, leftUnitorMat,
    rightUnitorMat, Fintype.univ_punit, Finset.sum_singleton]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]

/-- **The relative unit is natural for the half-passage through a letter** (Lemma 15.17, the passage equation on the
common slot): if the reading `R` of the passage of the word carries the unit `u` across the letter through the unitors,
the half-passage carries the unit read at each pair of points, `u` as a map from the points, as the points pass the
letter. -/
theorem letterMat_rel {c : Matrix (Y × A) (A × Y) ℂ} {R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ}
    {u : Matrix (A × X) (A × Unit) ℂ} (hc : c * cᴴ = 1)
    (hU : R * rtensorMat u Y * ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y)ᴴ =
      ltensorMat c u * ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat Y)ᴴ) :
    MatrixPassNatural c (letterMat c R) (u * (rightUnitorMat A)ᴴ) := by
  unfold MatrixPassNatural letterMat
  have hk : (u * (rightUnitorMat A)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) =
      (u ⊗ₖ (1 : Matrix Y Y ℂ)) * ((rightUnitorMat A)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have h3 : passInMat c X * R * rtensorMat u Y =
      ((1 : Matrix Y Y ℂ) ⊗ₖ u) * (passInMat c Unit * ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat Y)ᴴ *
        ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y)) := by
    calc passInMat c X * R * rtensorMat u Y
        = passInMat c X * (R * rtensorMat u Y * ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y)ᴴ) *
            ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y) := by
          simp only [Matrix.mul_assoc, one_kron_leftUnitorMat_adj_mul, Matrix.mul_one]
      _ = ((1 : Matrix Y Y ℂ) ⊗ₖ u) * (passInMat c Unit * ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat Y)ᴴ *
            ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y)) := by
          rw [hU, ltensorMat]
          simp only [← Matrix.mul_assoc]
          rw [passInMat_mul_adj c hc, Matrix.one_mul]
  rw [hk, ← Matrix.mul_assoc, kron_one_eq_rtensorMat u, Matrix.submatrix_mul_equiv, h3, ← letterMat_mul_submatrix,
    Matrix.mul_assoc, passInMat_unitors_pin, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **The relative unit law from the readings of the unit law** (the reads of `letterMat_unit_of_reads`). -/
theorem letterMat_rel_of_reads {c : Matrix (Y × A) (A × Y) ℂ} {R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ}
    {u : Matrix (A × X) (A × Unit) ℂ} (hc : c * cᴴ = 1)
    {G₀ G₂ : Matrix (A × (Y × X)) (A × Y) ℂ} {G₁ : Matrix (A × (Y × X)) (A × (Unit × Y)) ℂ}
    {G₃ : Matrix (A × (Y × X)) (A × (Y × Unit)) ℂ} {G₄ : Matrix (A × (X × Y)) (A × (Unit × Y)) ℂ}
    (h₀ : G₀ = G₁ * ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat Y)ᴴ) (h₁ : G₁ = R * G₄) (h₄ : G₄ = rtensorMat u Y)
    (h₂ : G₂ = G₃ * ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat Y)ᴴ) (h₃ : G₃ = ltensorMat c u) (h : G₀ = G₂) :
    MatrixPassNatural c (letterMat c R) (u * (rightUnitorMat A)ᴴ) :=
  letterMat_rel hc (by rw [← h₄, ← h₁, ← h₀, h, h₂, h₃])

end LetterUnit

/-! ### The product law -/

section LetterMul

variable {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The right action of a point of the COPY algebra through a passage**, entrywise: move the points across the
word, keep the point `t`, move back. -/
theorem passRightAct_copy_single_apply (Q : RefPassage A X ℂ) (t : A) (i j : A) (u u' : X) :
    passRightAct (copyReg A) Q (Pi.single t 1) (i, u) (j, u') = ∑ w, Q.cinv (i, u) (w, t) * Q.c (w, t) (j, u') := by
  simp only [passRightAct, rightMulR_copyReg, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, Matrix.diagonal_apply, Pi.single_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single t]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The blocks of a magic passage multiply as orthogonal projections, entrywise. -/
theorem magic_block_mul_apply {c : Matrix (Y × A) (A × Y) ℂ} (hm : CheckerboardBlockProjections c) (s a b : A)
    (y y' : Y) : ∑ y₁, c (y, s) (a, y₁) * c (y₁, s) (b, y') = if a = b then c (y, s) (a, y') else 0 := by
  have h := congrFun (congrFun (hm.rowProduct s a b) y) y'
  rw [Matrix.mul_apply] at h
  simp only [passageBlock] at h
  rw [h]
  split_ifs <;> rfl

/-- **The right action of a point through the cable of a word and a letter**: the right actions through the word,
weighted by the blocks of the magic passage of the letter. -/
theorem rho_cable_apply (P : RefPassage A X ℂ) {c : Matrix (Y × A) (A × Y) ℂ} (hc : c * cᴴ = 1) (hc' : cᴴ * c = 1)
    (hm : CheckerboardBlockProjections c) (s t t₁ : A) (x x' : X) (y y' : Y) :
    passRightAct (copyReg A) (P.cable (unitaryPass c hc hc')) (Pi.single s 1) (t, (x, y)) (t₁, (x', y')) =
      ∑ s₁, c (y, s) (s₁, y') * passRightAct (copyReg A) P (Pi.single s₁ 1) (t, x) (t₁, x') := by
  rw [passRightAct_copy_single_apply, Fintype.sum_prod_type]
  simp only [RefPassage.cable_cinv_apply, RefPassage.cable_c_apply, passRightAct_copy_single_apply]
  have hh : ∀ s₂ y₄, (unitaryPass c hc hc').cinv (s₂, y) (y₄, s) = c (y, s) (s₂, y₄) :=
    fun s₂ y₄ => (hm.hermitian s s₂).apply y y₄
  have hc1 : ∀ i j, (unitaryPass c hc hc').c i j = c i j := fun _ _ => rfl
  simp only [hh, hc1]
  calc ∑ x₄, ∑ y₄, (∑ s₂, P.cinv (t, x) (x₄, s₂) * c (y, s) (s₂, y₄)) *
        ∑ s₁, P.c (x₄, s₁) (t₁, x') * c (y₄, s) (s₁, y')
      = ∑ x₄, ∑ s₂, ∑ s₁, P.cinv (t, x) (x₄, s₂) * P.c (x₄, s₁) (t₁, x') *
          ∑ y₄, c (y, s) (s₂, y₄) * c (y₄, s) (s₁, y') := by
        refine Finset.sum_congr rfl fun x₄ _ => ?_
        calc ∑ y₄, (∑ s₂, P.cinv (t, x) (x₄, s₂) * c (y, s) (s₂, y₄)) *
              ∑ s₁, P.c (x₄, s₁) (t₁, x') * c (y₄, s) (s₁, y')
            = ∑ y₄, ∑ s₂, ∑ s₁, P.cinv (t, x) (x₄, s₂) * P.c (x₄, s₁) (t₁, x') *
                (c (y, s) (s₂, y₄) * c (y₄, s) (s₁, y')) := by
              refine Finset.sum_congr rfl fun y₄ _ => ?_
              rw [Finset.sum_mul_sum]
              exact Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₁ _ => by ring
          _ = ∑ s₂, ∑ s₁, ∑ y₄, P.cinv (t, x) (x₄, s₂) * P.c (x₄, s₁) (t₁, x') *
                (c (y, s) (s₂, y₄) * c (y₄, s) (s₁, y')) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s₂ _ => Finset.sum_comm
          _ = _ := by
              simp only [Finset.mul_sum]
    _ = ∑ x₄, ∑ s₁, P.cinv (t, x) (x₄, s₁) * P.c (x₄, s₁) (t₁, x') * c (y, s) (s₁, y') := by
        refine Finset.sum_congr rfl fun x₄ _ => ?_
        simp only [magic_block_mul_apply hm, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ s₁, c (y, s) (s₁, y') * ∑ w, P.cinv (t, x) (w, s₁) * P.c (w, s₁) (t₁, x') := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun w _ => by ring

section Reassoc

variable {X₁ X₂ X₃ V : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype X₃]
  [DecidableEq X₃]

/-- The reassociation of the coordinates of a word, beside the points, is the identity reindexed. -/
theorem one_kron_assocMat_eq :
    (1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X₁ X₂ X₃ =
      (1 : Matrix (A × (X₁ × (X₂ × X₃))) (A × (X₁ × (X₂ × X₃))) ℂ).submatrix
        (Equiv.prodCongr (Equiv.refl A) (Equiv.prodAssoc X₁ X₂ X₃)) id := by
  ext ⟨t, ⟨x₁, x₂⟩, x₃⟩ ⟨t', x₁', x₂', x₃'⟩
  simp only [kroneckerMap_apply, Frames.CodeFamily.Carrier.assocMat, of_apply, Matrix.one_apply, submatrix_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_apply, Prod.mk.injEq]
  by_cases h1 : t = t' <;> by_cases h2 : x₁ = x₁' ∧ x₂ = x₂' ∧ x₃ = x₃' <;> simp [h1, h2]

/-- The associator matrix beside an identity, followed by `N`, reindexes the rows of `N` by
    associativity. -/
theorem one_kron_assocMat_mul (N : Matrix (A × (X₁ × (X₂ × X₃))) V ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X₁ X₂ X₃) * N =
      N.submatrix (Equiv.prodCongr (Equiv.refl A) (Equiv.prodAssoc X₁ X₂ X₃)) id := by
  rw [one_kron_assocMat_eq, ← Matrix.submatrix_id_id N, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.one_mul, Matrix.submatrix_id_id]

/-- The adjoint associator matrix beside an identity, followed by `N`, reindexes the rows of `N` by
    the inverse associativity. -/
theorem one_kron_assocMat_adj_mul (N : Matrix (A × ((X₁ × X₂) × X₃)) V ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X₁ X₂ X₃)ᴴ * N =
      N.submatrix (Equiv.prodCongr (Equiv.refl A) (Equiv.prodAssoc X₁ X₂ X₃)).symm id := by
  rw [one_kron_assocMat_eq, conjTranspose_submatrix, conjTranspose_one, submatrix_id_equiv_mul, Matrix.one_mul]

end Reassoc

/-- **The multiplication map with the letter carried by the points of the second factor**: the passage of the points of
the pair past the letter turns the multiplication map with the letter in the second factor into the multiplication map
through the cable of the word and the letter. -/
theorem jt_cable_letter (P : RefPassage A X ℂ) {c : Matrix (Y × A) (A × Y) ℂ} (hc : c * cᴴ = 1) (hc' : cᴴ * c = 1)
    (hm : CheckerboardBlockProjections c) :
    ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X Y X) * jt (copyReg A) P (Y × X) =
      (jt (copyReg A) (P.cable (unitaryPass c hc hc')) X).submatrix id
          (fun q : (A × X) × (Y × (A × X)) => ((q.1.1, (q.1.2, q.2.1)), q.2.2)) *
        ((1 : Matrix (A × X) (A × X) ℂ) ⊗ₖ passInMat c X) := by
  rw [one_kron_assocMat_mul]
  ext ⟨t, ⟨x₁, y⟩, x₂⟩ ⟨⟨t₁, x₁'⟩, t₂, y', x₂'⟩
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.prodAssoc_apply, jt, of_apply, kroneckerMap_apply, Matrix.one_apply, passInMat, Prod.mk.injEq,
    rho_cable_apply P hc hc' hm]
  set ρ : A → ℂ := fun s => passRightAct (copyReg A) P (Pi.single s 1) (t, x₁) (t₁, x₁') with hρ
  have hcol : ∑ a, c (y, a) (t₂, y') = if y = y' then 1 else 0 := by
    have h := congrFun (congrFun (hm.columnSum t₂) y) y'
    rw [Matrix.sum_apply] at h
    simpa only [passageBlock, Matrix.one_apply] using h
  have key : ∑ y₁, ∑ a₂, (∑ s, c (y, a₂) (s, y₁) * ρ s) * c (y₁, a₂) (t₂, y') =
      ρ t₂ * if y = y' then 1 else 0 := by
    calc ∑ y₁, ∑ a₂, (∑ s, c (y, a₂) (s, y₁) * ρ s) * c (y₁, a₂) (t₂, y')
        = ∑ a₂, ∑ s, ρ s * ∑ y₁, c (y, a₂) (s, y₁) * c (y₁, a₂) (t₂, y') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y₁ _ => by ring
      _ = ∑ a₂, ρ t₂ * c (y, a₂) (t₂, y') := by
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          simp only [magic_block_mul_apply hm, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ρ t₂ * if y = y' then 1 else 0 := by rw [← Finset.mul_sum, hcol]
  rw [Finset.sum_eq_single t₁ (fun a _ ha => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y₁ _ =>
      Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun x₄ _ => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single x₁' (fun x _ hx => Finset.sum_eq_zero fun y₁ _ =>
      Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun x₄ _ => by simp [hx]) (by simp)]
  by_cases hx : x₂ = x₂'
  · subst hx
    simp only [and_true, and_self, ite_true, one_mul]
    rw [← key]
    refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_eq_single x₂ (fun x₄ _ h4 => by simp [Ne.symm h4]) (by simp)]
    simp [hρ]
  · simp only [hx, and_false, ite_false, mul_zero]
    refine (Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun x₄ _ => ?_).symm
    by_cases h4 : x₂ = x₄
    · subst h4; simp [hx]
    · simp [h4]

/-- The passage of the points past a letter, beside a word, as the passage tensored with the identity. -/
theorem passInMat_eq_kron (c : Matrix (Y × A) (A × Y) ℂ) :
    passInMat c X = (c ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc Y A X).symm (Equiv.prodAssoc A Y X).symm := by
  ext ⟨y, a, x⟩ ⟨a', y', x'⟩
  simp [passInMat, kroneckerMap_apply]

/-- **Moving the points forward across a letter turns the right action through the cable of the letter and a word
into the right action through the word** (Lemma 13.19: the passage through `Y × X` is the passage through `Y` followed
by the passage through `X`). -/
theorem passInMat_passRightAct_cable (Pc : RefPassage A Y ℂ) (P : RefPassage A X ℂ) (z : A → ℂ) :
    passInMat Pc.c X * passRightAct (copyReg A) (Pc.cable P) z =
      ((1 : Matrix Y Y ℂ) ⊗ₖ passRightAct (copyReg A) P z) * passInMat Pc.c X := by
  have e2 : passInMat Pc.c X * (Pc.cinv ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc A Y X).symm
      (Equiv.prodAssoc Y A X).symm = 1 := by
    rw [passInMat_eq_kron, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, Pc.c_cinv, Matrix.mul_one,
      one_kronecker_one, Matrix.submatrix_one_equiv]
  have e3 : (1 : Matrix (Y × X) (Y × X) ℂ) ⊗ₖ rightMulR (copyReg A) z =
      ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ rightMulR (copyReg A) z)).submatrix (Equiv.prodAssoc Y X A)
        (Equiv.prodAssoc Y X A) := by
    ext ⟨⟨y, x⟩, a⟩ ⟨⟨y', x'⟩, a'⟩
    simp only [kroneckerMap_apply, submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hy : y = y' <;> by_cases hx : x = x' <;> simp [hy, hx]
  unfold passRightAct
  calc passInMat Pc.c X * ((Pc.cable P).cinv * ((1 : Matrix (Y × X) (Y × X) ℂ) ⊗ₖ rightMulR (copyReg A) z) *
        (Pc.cable P).c)
      = passInMat Pc.c X * ((Pc.cinv ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc A Y X).symm
          (Equiv.prodAssoc Y A X).symm * ((1 : Matrix Y Y ℂ) ⊗ₖ P.cinv).submatrix id (Equiv.prodAssoc Y X A)) *
          ((1 : Matrix (Y × X) (Y × X) ℂ) ⊗ₖ rightMulR (copyReg A) z) *
          (((1 : Matrix Y Y ℂ) ⊗ₖ P.c).submatrix (Equiv.prodAssoc Y X A) id * passInMat Pc.c X) := by
        rw [passInMat_eq_kron]
        simp only [RefPassage.cable, Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ P.cinv).submatrix id (Equiv.prodAssoc Y X A) *
          ((1 : Matrix (Y × X) (Y × X) ℂ) ⊗ₖ rightMulR (copyReg A) z) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ P.c).submatrix (Equiv.prodAssoc Y X A) id * passInMat Pc.c X := by
        simp only [← Matrix.mul_assoc]
        rw [e2, Matrix.one_mul]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (P.cinv * ((1 : Matrix X X ℂ) ⊗ₖ rightMulR (copyReg A) z) * P.c)) *
          passInMat Pc.c X := by
        rw [e3, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, ← mul_kronecker_mul,
          ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

/-- **The points of the first factor passed forward across the letter, before the multiplication map**: the
multiplication map through the cable of the letter and the word, followed by the passage of the points past the letter,
is the passage of the points of the first factor past the letter followed by the multiplication map. -/
theorem jt_cable_pass {c : Matrix (Y × A) (A × Y) ℂ} (hc : c * cᴴ = 1) (hc' : cᴴ * c = 1) (P : RefPassage A X ℂ) :
    passInMat c (X × X) * (((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat Y X X)ᴴ *
        jt (copyReg A) ((unitaryPass c hc hc').cable P) X) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ jt (copyReg A) P X).submatrix id (Equiv.prodAssoc Y (A × X) (A × X)) *
        (passInMat c X ⊗ₖ (1 : Matrix (A × X) (A × X) ℂ)) := by
  rw [one_kron_assocMat_adj_mul]
  ext ⟨y₀, a, x, x₂⟩ ⟨⟨t₁, y, x₁⟩, t, x₂'⟩
  have h5 : (passInMat c X * passRightAct (copyReg A) ((unitaryPass c hc hc').cable P) (Pi.single t 1))
      (y₀, (a, x)) (t₁, (y, x₁)) =
      (((1 : Matrix Y Y ℂ) ⊗ₖ passRightAct (copyReg A) P (Pi.single t 1)) * passInMat c X) (y₀, (a, x))
        (t₁, (y, x₁)) :=
    congrFun (congrFun (passInMat_passRightAct_cable (unitaryPass c hc hc') P (Pi.single t 1)) _) _
  rw [Matrix.mul_apply, Matrix.mul_apply] at h5
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
    Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, jt, of_apply, kroneckerMap_apply,
    Matrix.one_apply, passInMat] at h5 ⊢
  calc _ = ∑ a', ∑ y', ∑ x₃, (c (y₀, a) (a', y') * if x = x₃ then 1 else 0) *
          passRightAct (copyReg A) ((unitaryPass c hc hc').cable P) (Pi.single t 1) (a', y', x₃) (t₁, y, x₁) *
            (if x₂ = x₂' then 1 else 0) := by
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x₃ _ => ?_
        rw [Finset.sum_eq_single x₂ (fun x₄ _ h4 => by simp [Ne.symm h4]) (by simp)]
        simp only [Prod.mk.injEq, and_true]
        ring
    _ = (∑ y₃, ∑ a₃, ∑ x₃, (if y₀ = y₃ then 1 else 0) * passRightAct (copyReg A) P (Pi.single t 1) (a, x) (a₃, x₃) *
          (c (y₃, a₃) (t₁, y) * if x₃ = x₁ then 1 else 0)) * (if x₂ = x₂' then 1 else 0) := by
        rw [← h5]
        simp only [Finset.sum_mul]
    _ = _ := by
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₃ _ => Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun x₃ _ => ?_
        rw [Finset.sum_eq_single t (fun t₄ _ h4 => Finset.sum_eq_zero fun x₅ _ => by simp [h4]) (by simp)]
        rw [Finset.sum_eq_single x₂' (fun x₅ _ h5 => by simp [h5]) (by simp)]
        simp only [ite_true, mul_one]
        ring

/-- The multiplication map with a spectator letter on the right, read through the reassociation. -/
theorem jt_letter_right (P : RefPassage A X ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X X Y)ᴴ *
        (jt (copyReg A) P X ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc A (X × X) Y).symm id =
      (jt (copyReg A) P (X × Y)).submatrix id
        (fun q : ((A × X) × (A × X)) × Y => (q.1.1, (q.1.2.1, (q.1.2.2, q.2)))) := by
  rw [one_kron_assocMat_adj_mul]
  ext ⟨t, x₁, x₂, y⟩ ⟨⟨⟨t₁, x₁'⟩, t₂, x₂'⟩, y'⟩
  simp only [submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Prod.map, id, Equiv.prodAssoc_symm_apply, jt, of_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h2 : x₂ = x₂' <;> by_cases hy : y = y' <;> simp [h2, hy]

/-- **The successive passage of two half-passages of an opened word through a letter**
(Lemma 13.19), from the passage of
the points past the letter after the reading, on each factor in turn. -/
theorem successive_letterMat_eq (S : Matrix (Y × (A × X)) (A × (X × Y)) ℂ) :
    (((S ⊗ₖ (1 : Matrix (A × X) (A × X) ℂ)).submatrix (Equiv.prodAssoc Y (A × X) (A × X)).symm id).submatrix id
          (fun q : (A × X) × (Y × (A × X)) => ((q.1.1, (q.1.2, q.2.1)), q.2.2)) *
        ((1 : Matrix (A × X) (A × X) ℂ) ⊗ₖ S)).submatrix id
          (fun q : ((A × X) × (A × X)) × Y => (q.1.1, (q.1.2.1, (q.1.2.2, q.2)))) =
      successiveCablePassage (S.submatrix id (Equiv.prodAssoc A X Y)) (S.submatrix id (Equiv.prodAssoc A X Y)) := by
  ext ⟨y₀, ⟨a₁, x₁'⟩, a₂, x₂'⟩ ⟨⟨⟨t₁, x₁⟩, t₂, x₂⟩, y⟩
  simp only [Matrix.mul_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, successiveCablePassage,
    passageBlock, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id]
  rw [Finset.sum_eq_single t₁ (fun a _ ha => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y₁ _ =>
      Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun x' _ => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single x₁ (fun x _ hx => Finset.sum_eq_zero fun y₁ _ =>
      Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun x' _ => by simp [hx]) (by simp)]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_eq_single a₂ (fun a' _ ha => Finset.sum_eq_zero fun x' _ => by simp [Ne.symm ha]) (by simp)]
  rw [Finset.sum_eq_single x₂' (fun x' _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

/-- **The reading of the cable of a passage through a letter over two copies of a word**, from the reading `R` of the
passage: the letter passes the second copy, carried past the first by the passage `P` of the points past the word,
then the first copy. -/
def pairLetterRead (P : RefPassage A X ℂ) (R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ) :
    Matrix (A × (Y × (X × X))) (A × ((X × X) × Y)) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat Y X X)ᴴ * rtensorMat R X *
    ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X Y X) * ltensorMat P.c R *
    ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X X Y)ᴴ

/-- **The half-passage of the opened pair through a letter, after the multiplication map, is the successive passage of
the two openings** (Lemma 13.25 with the passage of the points; Lemma 15.17): for a reading `R` of a passage through the
letter that commutes with the left multiplications and the right actions of the points, and a unitary magic passage
`c` of the points past the letter. -/
theorem letterMat_pair_jt {c : Matrix (Y × A) (A × Y) ℂ} (hc : c * cᴴ = 1) (hc' : cᴴ * c = 1)
    (hm : CheckerboardBlockProjections c) (P : RefPassage A X ℂ) (hP : P.cᴴ * P.c = 1)
    {R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ}
    (hl : ∀ s, R * (leftMulR (copyReg A) (Pi.single s 1) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      (leftMulR (copyReg A) (Pi.single s 1) ⊗ₖ (1 : Matrix (Y × X) (Y × X) ℂ)) * R)
    (hr : ∀ z, R * passRightAct (copyReg A) (P.cable (unitaryPass c hc hc')) z =
      passRightAct (copyReg A) ((unitaryPass c hc hc').cable P) z * R) :
    MatrixPassNatural (successiveCablePassage (letterMat c R) (letterMat c R)) (letterMat c (pairLetterRead P R))
      (jt (copyReg A) P X) := by
  unfold MatrixPassNatural
  rw [letterMat, submatrix_id_equiv_mul, pairLetterRead]
  simp only [Matrix.mul_assoc]
  rw [jt_letter_right, letterMat_mul_submatrix (ltensorMat P.c R), jt_ltensor (copyReg A) P hP R hl,
    letterMat_mul_submatrix ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X Y X),
    ← Matrix.mul_assoc ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X Y X), jt_cable_letter P hc hc' hm,
    Matrix.mul_assoc _ ((1 : Matrix (A × X) (A × X) ℂ) ⊗ₖ passInMat c X),
    ← Matrix.mul_kronecker_mul (1 : Matrix (A × X) (A × X) ℂ) (1 : Matrix (A × X) (A × X) ℂ) (passInMat c X) R,
    Matrix.one_mul, letterMat_mul_submatrix (rtensorMat R X), ← Matrix.mul_assoc (rtensorMat R X),
    letterMat_mul_submatrix (rtensorMat R X), jt_rtensor (copyReg A) _ _ R hr,
    letterMat_mul_submatrix ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat Y X X)ᴴ,
    ← Matrix.mul_assoc ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat Y X X)ᴴ,
    letterMat_mul_submatrix ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat Y X X)ᴴ,
    ← Matrix.mul_assoc ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat Y X X)ᴴ,
    letterMat_mul_submatrix (passInMat c (X × X)), ← Matrix.mul_assoc (passInMat c (X × X)),
    letterMat_mul_submatrix (passInMat c (X × X)), ← Matrix.mul_assoc (passInMat c (X × X)),
    jt_cable_pass hc hc' P, Matrix.mul_assoc _ (passInMat c X ⊗ₖ (1 : Matrix (A × X) (A × X) ℂ)),
    ← Matrix.mul_kronecker_mul (passInMat c X) R (1 : Matrix (A × X) (A × X) ℂ) 1,
    Matrix.mul_one (1 : Matrix (A × X) (A × X) ℂ), submatrix_id_equiv_mul,
    ← letterMat_mul_submatrix ((1 : Matrix Y Y ℂ) ⊗ₖ jt (copyReg A) P X),
    Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ jt (copyReg A) P X),
    ← letterMat_mul_submatrix ((1 : Matrix Y Y ℂ) ⊗ₖ jt (copyReg A) P X), successive_letterMat_eq]
  rfl

/-- **The half-passage of an opened word through a letter is natural for the product through the multiplication map**
(Lemma 15.17, the product law of the passage): from the reading of the product law of the passage of the word. -/
theorem letterMat_mul {c : Matrix (Y × A) (A × Y) ℂ} (hc : c * cᴴ = 1) (hc' : cᴴ * c = 1)
    (hm : CheckerboardBlockProjections c) {T : Matrix (X × A) (A × X) ℂ} (hT : T * Tᴴ = 1) (hT' : Tᴴ * T = 1)
    {R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ} {Mμ : Matrix (A × X) (A × (X × X)) ℂ}
    (hl : ∀ s, R * (leftMulR (copyReg A) (Pi.single s 1) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      (leftMulR (copyReg A) (Pi.single s 1) ⊗ₖ (1 : Matrix (Y × X) (Y × X) ℂ)) * R)
    (hr : ∀ z, R * passRightAct (copyReg A) ((unitaryPass T hT hT').cable (unitaryPass c hc hc')) z =
      passRightAct (copyReg A) ((unitaryPass c hc hc').cable (unitaryPass T hT hT')) z * R)
    (hN : R * rtensorMat Mμ Y = ltensorMat c Mμ * pairLetterRead (unitaryPass T hT hT') R) :
    MatrixPassNatural (successiveCablePassage (letterMat c R) (letterMat c R)) (letterMat c R)
      (Mμ * jt (copyReg A) (unitaryPass T hT hT') X) :=
  MatrixPassNatural.mul (letterMat_natural hc hN) (letterMat_pair_jt hc hc' hm (unitaryPass T hT hT') hT' hl hr)

/-- **The reading of the product law of a passage through a letter in the form of the half-passage**: from the
reading `G₅` of the product passed through the letter and the reading `G₀` of the cable of the passage over two copies
followed by the product beside the letter, through the readings of the associators and of the whiskerings. -/
theorem pairLetterRead_of_reads {c : Matrix (Y × A) (A × Y) ℂ} {T : Matrix (X × A) (A × X) ℂ} (hT : T * Tᴴ = 1)
    (hT' : Tᴴ * T = 1) {R : Matrix (A × (Y × X)) (A × (X × Y)) ℂ} {Mμ : Matrix (A × X) (A × (X × X)) ℂ}
    {G₀ G₅ : Matrix (A × (Y × X)) (A × ((X × X) × Y)) ℂ} {G₁ : Matrix (A × (Y × X)) (A × (X × (X × Y))) ℂ}
    {G₂ : Matrix (A × (Y × X)) (A × (X × (Y × X))) ℂ} {G₃ : Matrix (A × (Y × X)) (A × ((X × Y) × X)) ℂ}
    {G₄ : Matrix (A × (Y × X)) (A × ((Y × X) × X)) ℂ} {G₆ : Matrix (A × (Y × X)) (A × (Y × (X × X))) ℂ}
    {G₇ : Matrix (A × (X × (Y × X))) (A × (X × (X × Y))) ℂ} {G₈ : Matrix (A × ((Y × X) × X)) (A × ((X × Y) × X)) ℂ}
    {G₉ : Matrix (A × (X × Y)) (A × ((X × X) × Y)) ℂ}
    (h₅ : G₅ = R * G₉) (h₉ : G₉ = rtensorMat Mμ Y) (h : G₅ = G₀)
    (h₀ : G₀ = G₁ * ((1 : Matrix A A ℂ) ⊗ₖ (Frames.CodeFamily.Carrier.assocMat X X Y)ᴴ))
    (h₁ : G₁ = G₂ * G₇) (h₇ : G₇ = ltensorMat T R)
    (h₂ : G₂ = G₃ * ((1 : Matrix A A ℂ) ⊗ₖ (Frames.CodeFamily.Carrier.assocMat X Y X)ᴴ)ᴴ)
    (h₃ : G₃ = G₄ * G₈) (h₈ : G₈ = rtensorMat R X)
    (h₄ : G₄ = G₆ * ((1 : Matrix A A ℂ) ⊗ₖ (Frames.CodeFamily.Carrier.assocMat Y X X)ᴴ))
    (h₆ : G₆ = ltensorMat c Mμ) :
    R * rtensorMat Mμ Y = ltensorMat c Mμ * pairLetterRead (unitaryPass T hT hT') R := by
  rw [← h₉, ← h₅, h, h₀, h₁, h₇, h₂, h₃, h₈, h₄, h₆, pairLetterRead, show (unitaryPass T hT hT').c = T from rfl]
  simp only [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, Matrix.mul_assoc]

end LetterMul

/-! ### The mates -/

section LetterMate

variable {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]

/-- **The half-passage with the code indices of its source and target exchanged**: the cup law of two half-passages
through a letter and its dual is `mateShape Td * Tᵀ = 1`. -/
def mateShape (T : Matrix (Y × H) (H × Y) ℂ) : Matrix (Y × H) (H × Y) ℂ :=
  Matrix.of fun p r => T (p.1, r.1) (p.2, r.2)

/-- **The mate of an isometric half-passage is determined by the cup law** (for Lemma 15.17): if `T`
is isometric and the
half-passage `Td` through the dual letter satisfies the cup law with `T`, then `Td` is the conjugate of `T` with the
code indices exchanged. -/
theorem mate_of_cup {T Td : Matrix (Y × H) (H × Y) ℂ} (hiso : Tᴴ * T = 1) (hcup : mateShape Td * Tᵀ = 1)
    (y : Y) (h' h : H) (y₁ : Y) : Td (y, h') (h, y₁) = starRingEnd ℂ (T (y, h) (h', y₁)) := by
  have h2 : Tᵀ * T.map star = 1 := by
    have e := congrArg Matrix.transpose hiso
    rw [Matrix.transpose_mul, Matrix.transpose_one, Matrix.conjTranspose_transpose] at e
    exact e
  have e : mateShape Td = T.map star := by
    calc mateShape Td = mateShape Td * (Tᵀ * T.map star) := by rw [h2, Matrix.mul_one]
      _ = T.map star := by rw [← Matrix.mul_assoc, hcup, Matrix.one_mul]
  have := congrFun (congrFun e (y, h)) (h', y₁)
  simpa only [mateShape, Matrix.of_apply, Matrix.map_apply, starRingEnd_apply] using this

/-- The mate shape of the passage compressed by `v` is the mate shape compressed by `vᵀ` and the
    conjugate of `v`. -/
theorem mateShape_compress {k : ℕ} (v : Matrix H (Fin k) ℂ) (T : Matrix (Y × H) (H × Y) ℂ) :
    mateShape (((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * T * (v ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ vᵀ) * mateShape T * (v.map star ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨y, a⟩ ⟨a', y₁⟩
  simp only [mateShape, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, conjTranspose_apply, transpose_apply, Matrix.map_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  have key : ∀ f : Y → H → ℂ, (∑ x₁, ∑ x₂, if y = x₁ then f x₁ x₂ else 0) = ∑ x₂, f y x₂ := by
    intro f
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
    simp
  simp only [key, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The cup law of the compressions of two half-passages** (Section 13, the passages of the compressed code): the cup
law up to a projection `Π` above the range `P = v vᴴ` of the code, for a half-passage keeping `P`, gives the cup law
of the compressions `(1 ⊗ vᴴ) T (v ⊗ 1)`. -/
theorem mateShape_compress_cup {k : ℕ} {v : Matrix H (Fin k) ℂ} {P Pi : Matrix H H ℂ} (iso : vᴴ * v = 1)
    (range : v * vᴴ = P) (hP : P * Pi = P) {T Td : Matrix (Y × H) (H × Y) ℂ}
    (support : T * (P ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ P) * T)
    (hcup : mateShape Td * Tᵀ = (1 : Matrix Y Y ℂ) ⊗ₖ Piᵀ) :
    mateShape (((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * Td * (v ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * T * (v ⊗ₖ (1 : Matrix Y Y ℂ)))ᵀ = 1 := by
  have hvP : vᴴ * P = vᴴ := by rw [← range, ← Matrix.mul_assoc, iso, Matrix.one_mul]
  have hPv : v.map star * vᵀ = Pᵀ := by
    rw [← range, Matrix.transpose_mul, Matrix.conjTranspose_transpose]
  have hsuppT : (Pᵀ ⊗ₖ (1 : Matrix Y Y ℂ)) * Tᵀ = Tᵀ * ((1 : Matrix Y Y ℂ) ⊗ₖ Pᵀ) := by
    have e := congrArg Matrix.transpose support
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ← kroneckerMap_transpose, ← kroneckerMap_transpose,
      Matrix.transpose_one] at e
    exact e
  have hfin : vᵀ * Piᵀ * Pᵀ * v.map star = 1 := by
    have e : (vᴴ * P * Pi * v)ᵀ = vᵀ * Piᵀ * Pᵀ * v.map star := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.conjTranspose_transpose]
      simp only [Matrix.mul_assoc]
    rw [← e, Matrix.mul_assoc vᴴ P Pi, hP, hvP, iso, Matrix.transpose_one]
  rw [mateShape_compress, Matrix.transpose_mul, Matrix.transpose_mul, ← kroneckerMap_transpose,
    ← kroneckerMap_transpose, Matrix.transpose_one, Matrix.conjTranspose_transpose]
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ vᵀ) * mateShape Td * (v.map star ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((vᵀ ⊗ₖ (1 : Matrix Y Y ℂ)) * (Tᵀ * ((1 : Matrix Y Y ℂ) ⊗ₖ v.map star)))
      = ((1 : Matrix Y Y ℂ) ⊗ₖ vᵀ) * mateShape Td * ((Pᵀ ⊗ₖ (1 : Matrix Y Y ℂ)) * Tᵀ) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ v.map star) := by
        rw [← hPv, ← Matrix.one_mul (1 : Matrix Y Y ℂ), Matrix.mul_kronecker_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ vᵀ) * (mateShape Td * Tᵀ) * ((1 : Matrix Y Y ℂ) ⊗ₖ (Pᵀ * v.map star)) := by
        rw [hsuppT, ← Matrix.one_mul (1 : Matrix Y Y ℂ), Matrix.mul_kronecker_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hcup, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          ← Matrix.mul_assoc (vᵀ * Piᵀ), hfin, one_kronecker_one]

end LetterMate

/-! ### The cup law of the half-passages -/

section LetterCup

variable {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The cable passage of the points past `Wᵛ W` passes the copairing** (Theorem 15.11, the transposed blocks): when
the passage of the points past `Wᵛ` is the mate of the magic passage past `W`. -/
theorem cable_copairing_apply {cd cf : Matrix (Y × A) (A × Y) ℂ} (hm : CheckerboardBlockProjections cf)
    (hmate : ∀ y a₁ a₀ y', cd (y, a₁) (a₀, y') = cf (y', a₀) (a₁, y)) (yd y : Y) (a'' a₀ : A) :
    ∑ a₄, ∑ y₄, cd (yd, a₄) (a₀, y₄) * cf (y, a'') (a₄, y₄) = if yd = y ∧ a'' = a₀ then 1 else 0 := by
  have e : ∀ a₄, ∑ y₄, cd (yd, a₄) (a₀, y₄) * cf (y, a'') (a₄, y₄) =
      if a'' = a₀ then cf (y, a'') (a₄, yd) else 0 := by
    intro a₄
    have h := congrFun (congrFun (hm.columnProduct a₄ a'' a₀) y) yd
    rw [Matrix.mul_apply] at h
    simp only [passageBlock] at h
    have h' : (if a'' = a₀ then passageBlock cf a'' a₄ else 0) y yd = if a'' = a₀ then cf (y, a'') (a₄, yd) else 0 := by
      split_ifs <;> rfl
    rw [← h', ← h]
    refine Finset.sum_congr rfl fun y₄ _ => ?_
    rw [hmate, mul_comm]
  have hrow := congrFun (congrFun (hm.rowSum a'') y) yd
  rw [Matrix.sum_apply] at hrow
  simp only [passageBlock] at hrow
  simp only [e]
  by_cases h₀ : a'' = a₀
  · subst h₀
    simp only [ite_true, and_true]
    rw [hrow, Matrix.one_apply]
    by_cases hy : y = yd
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  · simp [h₀]

/-- The associator matrix beside an identity cancels against its adjoint. -/
theorem one_kron_assocMat_adj_mul_cancel {X₁ X₂ X₃ V : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
    [DecidableEq X₂] [Fintype X₃] [DecidableEq X₃] (N : Matrix (A × (X₁ × (X₂ × X₃))) V ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X₁ X₂ X₃)ᴴ *
      (((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X₁ X₂ X₃) * N) = N := by
  rw [one_kron_assocMat_mul, one_kron_assocMat_adj_mul, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
    Function.comp_id, Matrix.submatrix_id_id]

/-- The copairing beside the word, read after the reassociation and the right unitor, on entries. -/
theorem cup_left_apply (Rt : Matrix (A × (Y × X)) (A × (X × Y)) ℂ) (a₆ : A) (yd₂ : Y) (x₆ : X) (y₁ : Y) (a : A)
    (x : X) :
    (((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat Y X Y)ᴴ * rtensorMat Rt Y *
        (((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X Y Y)ᴴᴴ *
          ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ NativeOwner.copairingColumn (1 : Matrix Y Y ℂ))) *
          ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat X)ᴴ)) (a₆, (yd₂, (x₆, y₁))) (a, x) =
      Rt (a₆, (yd₂, x₆)) (a, (x, y₁)) := by
  rw [Matrix.mul_assoc, one_kron_assocMat_adj_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    one_kron_assocMat_mul]
  simp only [submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Prod.map, id, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    rtensorMat, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, rightUnitorMat,
    NativeOwner.copairingColumn, Fintype.univ_punit, Finset.sum_singleton]
  have hs : ∀ (p : Prop) [Decidable p] (z w : ℂ), star (if p then z else w) = if p then star z else star w :=
    fun p _ z w => by split_ifs <;> rfl
  simp only [hs, star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb])
    (by simp)]
  rw [Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single y₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- The copairing before the word, read after the left unitor and the reassociation, on entries. -/
theorem cup_right_apply (Pi : Matrix (A × X) (A × X) ℂ) (a₀ : A) (yd y : Y) (x₀ : X) (a : A) (x : X) :
    (((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat Y Y X)ᴴ *
        (((1 : Matrix A A ℂ) ⊗ₖ (NativeOwner.copairingColumn (1 : Matrix Y Y ℂ) ⊗ₖ (1 : Matrix X X ℂ))) *
          ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat X)ᴴ * Pi)) (a₀, (yd, (y, x₀))) (a, x) =
      if yd = y then Pi (a₀, x₀) (a, x) else 0 := by
  rw [one_kron_assocMat_adj_mul]
  simp only [submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Prod.map, id, Equiv.prodAssoc_symm_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, conjTranspose_apply, leftUnitorMat, Matrix.of_apply, NativeOwner.copairingColumn,
    Fintype.univ_punit, Finset.sum_singleton]
  have hs : ∀ (p : Prop) [Decidable p] (z w : ℂ), star (if p then z else w) = if p then star z else star w :=
    fun p _ z w => by split_ifs <;> rfl
  simp only [hs, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : yd = y
  · simp [h]
  · simp [h]

/-- Entrywise formula for the passage matrix followed by a matrix. -/
theorem passInMat_mul_apply' {Z X' V : Type} [Fintype Z] [DecidableEq Z] [Fintype X'] [DecidableEq X']
    (c : Matrix (Z × A) (A × Z) ℂ) (N : Matrix (A × (Z × X')) V ℂ) (z : Z) (a : A) (x' : X') (v : V) :
    (passInMat c X' * N) (z, (a, x')) v = ∑ a₆, ∑ z₆, c (z, a) (a₆, z₆) * N (a₆, (z₆, x')) v := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₆ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z₆ _ => ?_
  rw [Finset.sum_eq_single x' (fun b _ hb => by simp [passInMat, Matrix.one_apply, Ne.symm hb]) (by simp)]
  simp [passInMat]

/-- **The cup law of the half-passages through `Wᵛ` and `W`** (Lemma 15.17, the cup passes the two passages): from the
reading of the cup law of the passages at the pair of slots, the passage of the points past `Wᵛ` the mate of their
magic passage past `W`. -/
theorem letterMat_cup {cd cf : Matrix (Y × A) (A × Y) ℂ} (hd : cd * cdᴴ = 1) (hm : CheckerboardBlockProjections cf)
    (hmate : ∀ y a₁ a₀ y', cd (y, a₁) (a₀, y') = cf (y', a₀) (a₁, y)) {Rt Rf : Matrix (A × (Y × X)) (A × (X × Y)) ℂ}
    {Pi : Matrix (A × X) (A × X) ℂ}
    (h : ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat Y Y X)ᴴᴴ * (ltensorMat cd Rf *
        (((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat Y X Y)ᴴ * rtensorMat Rt Y *
          (((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X Y Y)ᴴᴴ *
            ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ NativeOwner.copairingColumn (1 : Matrix Y Y ℂ))) *
            ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat X)ᴴ))) =
      ((1 : Matrix A A ℂ) ⊗ₖ (NativeOwner.copairingColumn (1 : Matrix Y Y ℂ) ⊗ₖ (1 : Matrix X X ℂ))) *
        ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat X)ᴴ * Pi) :
    mateShape (letterMat cd Rt) * (letterMat cf Rf)ᵀ = (1 : Matrix Y Y ℂ) ⊗ₖ Piᵀ := by
  set W := ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat Y X Y)ᴴ * rtensorMat Rt Y *
    (((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat X Y Y)ᴴᴴ *
      ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ NativeOwner.copairingColumn (1 : Matrix Y Y ℂ))) *
      ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat X)ᴴ) with hW
  set V := ((1 : Matrix A A ℂ) ⊗ₖ Frames.CodeFamily.Carrier.assocMat Y Y X)ᴴ *
    (((1 : Matrix A A ℂ) ⊗ₖ (NativeOwner.copairingColumn (1 : Matrix Y Y ℂ) ⊗ₖ (1 : Matrix X X ℂ))) *
      ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat X)ᴴ * Pi) with hV
  have hM : ltensorMat cd Rf * W = V := by
    rw [hV, ← h, conjTranspose_conjTranspose, one_kron_assocMat_adj_mul_cancel]
  have claim : ((1 : Matrix Y Y ℂ) ⊗ₖ (passInMat cf X * Rf)) * (passInMat cd (X × Y) * W) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ passInMat cf X) * (passInMat cd (Y × X) * V) := by
    rw [← hM, ltensorMat]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ passInMat cf X) (passInMat cd (Y × X)), passInMat_mul_adj cd hd,
      Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  ext ⟨yd, a, x⟩ ⟨y, a'', x''⟩
  have eL := congrFun (congrFun claim (yd, (y, (a'', x'')))) (a, x)
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type] at eL
  rw [Finset.sum_eq_single yd (fun b _ hb => Finset.sum_eq_zero fun _ _ => by
      simp [kroneckerMap_apply, Ne.symm hb]) (by simp)] at eL
  rw [Finset.sum_eq_single yd (fun b _ hb => Finset.sum_eq_zero fun _ _ => by
      simp [kroneckerMap_apply, Ne.symm hb]) (by simp)] at eL
  simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, Fintype.sum_prod_type, passInMat_mul_apply',
    hW, hV, cup_left_apply, cup_right_apply] at eL
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mateShape, Matrix.of_apply, transpose_apply, letterMat, submatrix_apply, id, Equiv.prodAssoc_apply,
    passInMat_mul_apply', kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Eq.trans ?_ (eL.trans ?_)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · simp only [passInMat, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have key := cable_copairing_apply hm hmate yd y a''
    calc (∑ x₁, ∑ x₂, cf (y, a'') (x₁, x₂) * ∑ x₄, cd (yd, x₁) (x₄, x₂) * Pi (x₄, x'') (a, x))
        = ∑ x₁, ∑ x₄, ∑ x₂, cf (y, a'') (x₁, x₂) * (cd (yd, x₁) (x₄, x₂) * Pi (x₄, x'') (a, x)) := by
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ x₄, ∑ x₁, ∑ x₂, cf (y, a'') (x₁, x₂) * (cd (yd, x₁) (x₄, x₂) * Pi (x₄, x'') (a, x)) :=
          Finset.sum_comm
      _ = ∑ x₄, (∑ x₁, ∑ x₂, cd (yd, x₁) (x₄, x₂) * cf (y, a'') (x₁, x₂)) * Pi (x₄, x'') (a, x) := by
          refine Finset.sum_congr rfl fun x₄ _ => ?_
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = if yd = y then 1 * Pi (a'', x'') (a, x) else 0 := by
          simp only [key]
          by_cases h : yd = y
          · simp [h]
          · simp [h]

/-- **The reading of a cup from the reading of its composite with the inverse right unitor** (Lemma 15.17): if the cup
followed by the inverse right unitor on its second letter reads as `1 ⊗ ((1 ⊗ ρᴴ) κ)`, through a unitary passage of
the points past the first letter, the cup reads as `1 ⊗ κ`. -/
theorem cup_of_reads {Z : Type} [Fintype Z] [DecidableEq Z] {c : Matrix (Y × A) (A × Y) ℂ} (hc : cᴴ * c = 1)
    {κ : Matrix (Y × Z) Unit ℂ} {G₀ : Matrix (A × (Y × (Z × Unit))) (A × Unit) ℂ}
    {G₁ : Matrix (A × (Y × (Z × Unit))) (A × (Y × Z)) ℂ} {G₂ : Matrix (A × (Z × Unit)) (A × Z) ℂ}
    {K : Matrix (A × (Y × Z)) (A × Unit) ℂ}
    (h₀ : G₀ = (1 : Matrix A A ℂ) ⊗ₖ (((1 : Matrix Y Y ℂ) ⊗ₖ (rightUnitorMat Z)ᴴ) * κ)) (h₁ : G₀ = G₁ * K)
    (h₂ : G₁ = ltensorMat c G₂) (h₃ : G₂ = ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat Z)ᴴ) :
    K = (1 : Matrix A A ℂ) ⊗ₖ κ := by
  have hu : rightUnitorMat Z * (rightUnitorMat Z)ᴴ = 1 := Odd.rightUnitorMat_mul_adj
  have e : ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ rightUnitorMat Z)) *
      ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ (rightUnitorMat Z)ᴴ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hu, Matrix.one_mul, Matrix.one_mul,
      one_kronecker_one, one_kronecker_one]
  have hK : ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ (rightUnitorMat Z)ᴴ)) * K =
      (1 : Matrix A A ℂ) ⊗ₖ (((1 : Matrix Y Y ℂ) ⊗ₖ (rightUnitorMat Z)ᴴ) * κ) := by
    rw [← h₀, h₁, h₂, h₃, conjTranspose_kronecker, conjTranspose_one, Frames.ltensorMat_one_kron c hc]
  calc K = ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ rightUnitorMat Z)) *
        (((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ (rightUnitorMat Z)ᴴ)) * K) := by
        rw [← Matrix.mul_assoc, e, Matrix.one_mul]
    _ = (1 : Matrix A A ℂ) ⊗ₖ κ := by
        rw [hK, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, hu, one_kronecker_one, Matrix.one_mul]

/-- **The cup law of the half-passages from the readings of the cup law of the passages** (Lemma 15.17): the reading of
the cup passing the two passages, through the readings of the unitors, the associators and the whiskerings, with the
cup read as the copairing beside the points. -/
theorem letterMat_cup_of_reads {cd cf : Matrix (Y × A) (A × Y) ℂ} {cX : Matrix (X × A) (A × X) ℂ}
    (hd : cd * cdᴴ = 1) (hX : cXᴴ * cX = 1) (hm : CheckerboardBlockProjections cf)
    (hmate : ∀ y a₁ a₀ y', cd (y, a₁) (a₀, y') = cf (y', a₀) (a₁, y)) {Rt Rf : Matrix (A × (Y × X)) (A × (X × Y)) ℂ}
    {Pi : Matrix (A × X) (A × X) ℂ} {K : Matrix (A × (Y × Y)) (A × Unit) ℂ}
    {G₀ G₁₀ : Matrix (A × ((Y × Y) × X)) (A × X) ℂ} {G₁ : Matrix (A × ((Y × Y) × X)) (A × (X × Unit)) ℂ}
    {G₂ : Matrix (A × ((Y × Y) × X)) (A × (X × (Y × Y))) ℂ} {G₃ : Matrix (A × (X × (Y × Y))) (A × (X × Unit)) ℂ}
    {G₄ : Matrix (A × ((Y × Y) × X)) (A × ((X × Y) × Y)) ℂ} {G₅ : Matrix (A × ((Y × Y) × X)) (A × ((Y × X) × Y)) ℂ}
    {G₆ : Matrix (A × ((Y × X) × Y)) (A × ((X × Y) × Y)) ℂ} {G₇ : Matrix (A × ((Y × Y) × X)) (A × (Y × (X × Y))) ℂ}
    {G₈ : Matrix (A × ((Y × Y) × X)) (A × (Y × (Y × X))) ℂ} {G₉ : Matrix (A × (Y × (Y × X))) (A × (Y × (X × Y))) ℂ}
    {G₁₁ : Matrix (A × ((Y × Y) × X)) (A × X) ℂ} {G₁₂ : Matrix (A × ((Y × Y) × X)) (A × (Unit × X)) ℂ}
    (hK : K = (1 : Matrix A A ℂ) ⊗ₖ NativeOwner.copairingColumn (1 : Matrix Y Y ℂ))
    (h₀ : G₀ = G₁ * ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat X)ᴴ) (h₁ : G₁ = G₂ * G₃) (h₃ : G₃ = ltensorMat cX K)
    (h₂ : G₂ = G₄ * ((1 : Matrix A A ℂ) ⊗ₖ (Frames.CodeFamily.Carrier.assocMat X Y Y)ᴴ)ᴴ) (h₄ : G₄ = G₅ * G₆)
    (h₆ : G₆ = rtensorMat Rt Y)
    (h₅ : G₅ = G₇ * ((1 : Matrix A A ℂ) ⊗ₖ (Frames.CodeFamily.Carrier.assocMat Y X Y)ᴴ))
    (h₇ : G₇ = G₈ * G₉) (h₉ : G₉ = ltensorMat cd Rf)
    (h₈ : G₈ = ((1 : Matrix A A ℂ) ⊗ₖ (Frames.CodeFamily.Carrier.assocMat Y Y X)ᴴ)ᴴ) (h : G₀ = G₁₀)
    (h₁₀ : G₁₀ = G₁₁ * Pi) (h₁₁ : G₁₁ = G₁₂ * ((1 : Matrix A A ℂ) ⊗ₖ leftUnitorMat X)ᴴ)
    (h₁₂ : G₁₂ = rtensorMat K X) :
    mateShape (letterMat cd Rt) * (letterMat cf Rf)ᵀ = (1 : Matrix Y Y ℂ) ⊗ₖ Piᵀ := by
  refine letterMat_cup hd hm hmate ?_
  have e := h₀.symm.trans (h.trans h₁₀)
  rw [h₁, h₃, h₂, h₄, h₆, h₅, h₇, h₉, h₈, h₁₁, h₁₂, hK, Frames.ltensorMat_one_kron cX hX,
    Frames.rtensorMat_one_kron] at e
  simp only [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, Matrix.mul_assoc] at e ⊢
  exact e

end LetterCup

end SymPlGH.Evaluation.Odd.Record
