module

public import SymPlGH.Evaluation.Odd.Record.ComplexLetterLines

/-!
# Orthonormal matrix-unit lines spanning every reader range

Lemma 13.23: the range `Θ_i F(Y_a)` of a reader is a
bimodule over the reference `R = ⊕_b M_(n_b)`, and `z_b Θ_i F(Y_a) z_c ≅ M_(n_b × n_c) ⊗ ℂ^mult`
in fixed unitary identifications. See Lemma 13.19.

For complex record data `C` with its laws, algebraic entries and matrix units `U` of the
reference, `exists_letterLines` gives, for every letter `a`, reader `i` and pair of blocks `(b, c)`:

* `mult a i b c`, the dimension of the corner `N_(b,c) = e_(b,0,0) Θ_i F(Y_a) e_(c,0,0)`, the range of
  the Hermitian projection `Q = Θ_i λ(e_(b,0,0)) ρ(e_(c,0,0))`;
* an orthonormal basis `ξ_μ` of `N_(b,c)` with algebraic entries
  (`exists_algebraicHermitianProjectionCoordinates` over `Qbar`), and the lines
  `w_(μ,j,k) = λ(e_(b,j,0)) ρ(e_(c,0,k)) ξ_μ`;
* the laws: the lines lie in the range of `Θ_i`, the reference acts on them on both sides as on
  the matrix units of `M_(n_b × n_c)`, they are orthonormal, and they expand `Θ_i v` for every `v`
  (`e_(b,j,j) v e_(c,k,k) = λ(e_(b,j,0)) ρ(e_(c,0,k)) u` with `u = λ(e_(b,0,j)) ρ(e_(c,k,0)) v ∈ N_(b,c)`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Frames
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarConj qbarConj_embed)
open PlanarCounting.Statement (Qbar)
open scoped Kronecker Matrix

variable {C : ComplexRecordData}

namespace ReferenceUnits

variable (U : C.ReferenceUnits)

/-- The first index of a block. -/
def first (b : Fin U.blocks) : Fin (U.size b) := ⟨0, U.size_pos b⟩

/-- Matrix units multiply as `e_jk e_kl = e_jl`. -/
theorem unit_mul_self (b : Fin U.blocks) (j k l : Fin (U.size b)) :
    C.prod (U.unit b j k) (U.unit b k l) = U.unit b j l := by
  rw [U.unit_mul]; simp

/-- Matrix units with mismatched middle indices multiply to zero. -/
theorem unit_mul_mid (b : Fin U.blocks) (j k k' l : Fin (U.size b)) (h : k ≠ k') :
    C.prod (U.unit b j k) (U.unit b k' l) = 0 := by
  rw [U.unit_mul]; simp [h]

/-- Matrix units in distinct blocks multiply to zero. -/
theorem unit_mul_block (b b' : Fin U.blocks) (h : b ≠ b') (j k : Fin (U.size b))
    (j' k' : Fin (U.size b')) : C.prod (U.unit b j k) (U.unit b' j' k') = 0 := by
  rw [U.unit_mul]; simp [h]

end ReferenceUnits

/-- The left action of zero is zero. -/
theorem lam_zero (a : Fin C.letters) : C.lam a 0 = 0 := by
  ext p q; simp [lam, ComplexRecordData.leftMul]

/-- The right action of zero is zero. -/
theorem rho_zero (a : Fin C.letters) : C.rho a 0 = 0 := rightActM_zero _ _

/-- A matrix with entries in the algebraic numbers. -/
def AlgMat {X Y : Type} (M : Matrix X Y ℂ) : Prop := ∀ i j, M i j ∈ algebraicImage

/-- Matrices with algebraic entries are closed under products. -/
theorem algMat_mul {X Y Z : Type} [Fintype Y] {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ} (hM : AlgMat M)
    (hN : AlgMat N) : AlgMat (M * N) := fun i j =>
  Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hM i k) (hN k j)

/-- The identity has algebraic entries. -/
theorem algMat_one {X : Type} [DecidableEq X] : AlgMat (1 : Matrix X X ℂ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

variable (alg : ∀ z ∈ C.entries, IsAlgebraic ℚ z)
include alg

/-- Left multiplication by an algebraic vector has algebraic entries. -/
theorem algMat_leftMul {z : Fin C.rdim → ℂ} (hz : ∀ p, z p ∈ algebraicImage) :
    AlgMat (C.leftMul z) := fun i b => by
  rw [ComplexRecordData.leftMul, of_apply]
  exact Subring.sum_mem _ fun a _ => Subring.mul_mem _
    (mem_algebraicImage_of_isAlgebraic (alg _ (C.mul_mem _ _))) (hz a)

/-- The left action of an algebraic vector has algebraic entries. -/
theorem algMat_lam (a : Fin C.letters) {z : Fin C.rdim → ℂ} (hz : ∀ p, z p ∈ algebraicImage) :
    AlgMat (C.lam a z) := fun p q => by
  rw [lam, kroneckerMap_apply]
  exact Subring.mul_mem _ (algMat_leftMul alg hz _ _) (algMat_one _ _)

/-- The right action of an algebraic vector has algebraic entries. -/
theorem algMat_rho (a : Fin C.letters) {z : Fin C.rdim → ℂ} (hz : ∀ p, z p ∈ algebraicImage) :
    AlgMat (C.rho a z) := fun p q => by
  rw [rho, rightActM, of_apply]
  refine Subring.sum_mem _ fun s _ => Subring.mul_mem _
    (mem_algebraicImage_of_isAlgebraic (alg _ (C.mul_mem _ _))) ?_
  refine Subring.sum_mem _ fun t _ => Subring.mul_mem _ ?_ (hz t)
  rw [conjTranspose_apply, Complex.star_def]
  exact star_mem_algebraicImage (mem_algebraicImage_of_isAlgebraic (alg _ (C.passage_mem _ _ _)))

/-- The readers have algebraic entries. -/
theorem algMat_reader (a : Fin C.letters) (i : Fin (C.slots (C.letterSort a))) :
    AlgMat (C.reader a i) := fun _ _ =>
  mem_algebraicImage_of_isAlgebraic (alg _ (C.reader_mem _ _ _ _))

omit alg in
/-- **An algebraic Hermitian projection has an orthonormal basis of its range with algebraic
entries** (`exists_algebraicHermitianProjectionCoordinates` over `Qbar`). -/
theorem exists_orthonormal_range {X : Type} [Fintype X] [DecidableEq X] (Q : Matrix X X ℂ)
    (hQ : AlgMat Q) (idem : Q * Q = Q) (herm : Qᴴ = Q) :
    ∃ (n : ℕ) (ξ : Fin n → X → ℂ),
      (∀ μ ν, cinner (ξ μ) (ξ ν) = if μ = ν then 1 else 0) ∧ (∀ μ, Q *ᵥ ξ μ = ξ μ) ∧
      (∀ u, Q *ᵥ u = u → u = ∑ μ, cinner (ξ μ) u • ξ μ) ∧ (∀ μ p, ξ μ p ∈ algebraicImage) := by
  choose Q₀ hQ₀ using hQ
  let Q' : Matrix X X Qbar := Matrix.of Q₀
  have read : Q'.map qbarComplexEmbedding = Q := by ext i j; exact hQ₀ i j
  have idem' : Q' * Q' = Q' := by
    apply Matrix.map_injective qbarComplexEmbedding.injective
    change (Q' * Q').map qbarComplexEmbedding = Q'.map qbarComplexEmbedding
    rw [Matrix.map_mul, read, idem]
  obtain ⟨E, iso, proj⟩ := exists_algebraicHermitianProjectionCoordinates Q' qbarComplexEmbedding qbarConj
    qbarConj_embed idem' (by rw [read, herm])
  rw [read] at proj
  set E' := E.map qbarComplexEmbedding
  refine ⟨Q'.rank, fun μ p => E' p μ, fun μ ν => ?_, fun μ => ?_, fun u hu => ?_, fun μ p => ⟨E p μ, rfl⟩⟩
  · have h := congrFun (congrFun iso μ) ν
    simpa [Matrix.mul_apply, cinner, Matrix.one_apply] using h
  · have h : Q * E' = E' := by rw [← proj, Matrix.mul_assoc, iso, Matrix.mul_one]
    funext p
    have := congrFun (congrFun h p) μ
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  · conv_lhs => rw [← hu, ← proj, ← Matrix.mulVec_mulVec]
    funext p
    simp only [mulVec, dotProduct, conjTranspose_apply, cinner, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Complex.star_def]
    exact Finset.sum_congr rfl fun _ _ => by ring

omit alg in
/-- Three commuting Hermitian projections multiply to a Hermitian projection. -/
theorem herm_idem_triple {X : Type} [Fintype X] [DecidableEq X] (T A B : Matrix X X ℂ)
    (hT : Tᴴ = T) (hA : Aᴴ = A) (hB : Bᴴ = B) (iT : T * T = T) (iA : A * A = A) (iB : B * B = B)
    (cTA : T * A = A * T) (cTB : T * B = B * T) (cAB : A * B = B * A) :
    (T * A * B)ᴴ = T * A * B ∧ (T * A * B) * (T * A * B) = T * A * B := by
  constructor
  · rw [conjTranspose_mul, conjTranspose_mul, hT, hA, hB]
    calc B * (A * T) = B * (T * A) := by rw [cTA]
      _ = (B * T) * A := by rw [Matrix.mul_assoc]
      _ = (T * B) * A := by rw [cTB]
      _ = T * (B * A) := by rw [Matrix.mul_assoc]
      _ = T * (A * B) := by rw [cAB]
      _ = T * A * B := by rw [Matrix.mul_assoc]
  · calc T * A * B * (T * A * B) = T * A * (B * T) * A * B := by simp only [Matrix.mul_assoc]
      _ = T * A * (T * B) * A * B := by rw [cTB]
      _ = T * (A * T) * B * A * B := by simp only [Matrix.mul_assoc]
      _ = T * (T * A) * B * A * B := by rw [cTA]
      _ = (T * T) * A * (B * A) * B := by simp only [Matrix.mul_assoc]
      _ = T * A * (A * B) * B := by rw [iT, ← cAB]
      _ = T * (A * A) * (B * B) := by simp only [Matrix.mul_assoc]
      _ = T * A * B := by rw [iA, iB]

omit alg
variable (laws : C.Laws) (U : C.ReferenceUnits)
include laws

/-- The left actions of matrix units multiply as matrix units. -/
theorem lam_unit_mul (a : Fin C.letters) (b : Fin U.blocks) (j k l : Fin (U.size b)) :
    C.lam a (U.unit b j k) * C.lam a (U.unit b k l) = C.lam a (U.unit b j l) := by
  rw [← lam_prod laws, U.unit_mul_self]

/-- The left actions of matrix units with mismatched indices multiply to zero. -/
theorem lam_unit_mul_mid (a : Fin C.letters) (b : Fin U.blocks) (j k k' l : Fin (U.size b))
    (h : k ≠ k') : C.lam a (U.unit b j k) * C.lam a (U.unit b k' l) = 0 := by
  rw [← lam_prod laws, U.unit_mul_mid b j k k' l h, lam_zero]

/-- The left actions of matrix units in distinct blocks multiply to zero. -/
theorem lam_unit_mul_block (a : Fin C.letters) (b b' : Fin U.blocks) (h : b ≠ b') (j k : Fin (U.size b))
    (j' k' : Fin (U.size b')) : C.lam a (U.unit b j k) * C.lam a (U.unit b' j' k') = 0 := by
  rw [← lam_prod laws, U.unit_mul_block b b' h, lam_zero]

/-- The right actions of matrix units multiply as matrix units. -/
theorem rho_unit_mul (a : Fin C.letters) (c : Fin U.blocks) (j k l : Fin (U.size c)) :
    C.rho a (U.unit c k l) * C.rho a (U.unit c j k) = C.rho a (U.unit c j l) := by
  rw [rho_mul laws, U.unit_mul_self]

/-- The right actions of matrix units with mismatched indices multiply to zero. -/
theorem rho_unit_mul_mid (a : Fin C.letters) (c : Fin U.blocks) (j k k' l : Fin (U.size c))
    (h : k ≠ k') : C.rho a (U.unit c k' l) * C.rho a (U.unit c j k) = 0 := by
  rw [rho_mul laws, U.unit_mul_mid c j k k' l h, rho_zero]

/-- The right actions of matrix units in distinct blocks multiply to zero. -/
theorem rho_unit_mul_block (a : Fin C.letters) (c c' : Fin U.blocks) (h : c ≠ c') (j k : Fin (U.size c))
    (j' k' : Fin (U.size c')) : C.rho a (U.unit c' j' k') * C.rho a (U.unit c j k) = 0 := by
  rw [rho_mul laws, U.unit_mul_block c c' h, rho_zero]

/-- The adjoint of the left action of a matrix unit is the left action of the transposed unit. -/
theorem lam_unit_conjTranspose (a : Fin C.letters) (b : Fin U.blocks) (j k : Fin (U.size b)) :
    (C.lam a (U.unit b j k))ᴴ = C.lam a (U.unit b k j) := by
  rw [lam_star laws, U.unit_star]

/-- The corner projection `Q = Θ_i λ(e_(b,0,0)) ρ(e_(c,0,0))` onto `e_(b,0,0) Θ_i F(Y_a) e_(c,0,0)`. -/
def cornerProj (a : Fin C.letters) (i : Fin (C.slots (C.letterSort a))) (b c : Fin U.blocks) :
    Matrix (Fin C.rdim × Fin (C.letterDim a)) (Fin C.rdim × Fin (C.letterDim a)) ℂ :=
  C.reader a i * C.lam a (U.unit b (U.first b) (U.first b)) * C.rho a (U.unit c (U.first c) (U.first c))

/-- The corner projections are self-adjoint idempotents. -/
theorem cornerProj_herm_idem (a : Fin C.letters) (i : Fin (C.slots (C.letterSort a))) (b c : Fin U.blocks) :
    (cornerProj U a i b c)ᴴ = cornerProj U a i b c ∧
      cornerProj U a i b c * cornerProj U a i b c = cornerProj U a i b c := by
  refine herm_idem_triple _ _ _ (laws.reader_herm a i) (lam_unit_conjTranspose laws U a b _ _)
    (rho_unit_conjTranspose laws U a c _ _) ?_ (lam_unit_mul laws U a b _ _ _)
    (rho_unit_mul laws U a c _ _ _) (reader_lam laws a i _) (reader_rho laws a i _) (lam_rho_comm laws a _ _)
  simpa using laws.reader_orth a i i

/-- The line `λ(e_(b,j,0)) ρ(e_(c,0,k)) ξ` of a corner vector `ξ`. -/
def lineOf (a : Fin C.letters) (b c : Fin U.blocks) (j : Fin (U.size b)) (k : Fin (U.size c))
    (ξ : Fin C.rdim × Fin (C.letterDim a) → ℂ) : Fin C.rdim × Fin (C.letterDim a) → ℂ :=
  (C.lam a (U.unit b j (U.first b)) * C.rho a (U.unit c (U.first c) k)) *ᵥ ξ

/-- The lines lie in the reader range. -/
theorem lineOf_reader (a : Fin C.letters) (i : Fin (C.slots (C.letterSort a))) (b c : Fin U.blocks)
    (j : Fin (U.size b)) (k : Fin (U.size c)) (ξ : Fin C.rdim × Fin (C.letterDim a) → ℂ)
    (hT : C.reader a i *ᵥ ξ = ξ) :
    C.reader a i *ᵥ lineOf U a b c j k ξ = lineOf U a b c j k ξ := by
  rw [lineOf, mulVec_mulVec, ← Matrix.mul_assoc, reader_lam laws, Matrix.mul_assoc, reader_rho laws,
    ← Matrix.mul_assoc, ← mulVec_mulVec, hT]

/-- The left action on the lines. -/
theorem lineOf_left (a : Fin C.letters) (b c : Fin U.blocks) (j : Fin (U.size b)) (k : Fin (U.size c))
    (ξ : Fin C.rdim × Fin (C.letterDim a) → ℂ) (b' : Fin U.blocks) (j' j'' : Fin (U.size b')) :
    C.lam a (U.unit b' j' j'') *ᵥ lineOf U a b c j k ξ =
      if h : b' = b then (if (h ▸ j'') = j then lineOf U a b c (h ▸ j') k ξ else 0) else 0 := by
  rw [lineOf, mulVec_mulVec, ← Matrix.mul_assoc]
  by_cases hb : b' = b
  · subst hb
    by_cases hj : j'' = j
    · subst hj
      simp only [dite_true, ite_true]
      rw [lam_unit_mul laws, lineOf]
    · simp only [dite_true, hj, ite_false]
      rw [lam_unit_mul_mid laws U a b' j' j'' j _ hj, Matrix.zero_mul, zero_mulVec]
  · simp only [hb, dite_false]
    rw [lam_unit_mul_block laws U a b' b hb, Matrix.zero_mul, zero_mulVec]

/-- The right action on the lines. -/
theorem lineOf_right (a : Fin C.letters) (b c : Fin U.blocks) (j : Fin (U.size b)) (k : Fin (U.size c))
    (ξ : Fin C.rdim × Fin (C.letterDim a) → ℂ) (c' : Fin U.blocks) (k' k'' : Fin (U.size c')) :
    C.rho a (U.unit c' k' k'') *ᵥ lineOf U a b c j k ξ =
      if h : c' = c then (if (h ▸ k') = k then lineOf U a b c j (h ▸ k'') ξ else 0) else 0 := by
  rw [lineOf, mulVec_mulVec, ← Matrix.mul_assoc, ← lam_rho_comm laws, Matrix.mul_assoc]
  by_cases hc : c' = c
  · subst hc
    by_cases hk : k' = k
    · subst hk
      simp only [dite_true, ite_true]
      rw [rho_unit_mul laws, lineOf]
    · simp only [dite_true, hk, ite_false]
      rw [rho_unit_mul_mid laws U a c' (U.first c') k k' k'' (Ne.symm hk), Matrix.mul_zero, zero_mulVec]
  · simp only [hc, dite_false]
    rw [rho_unit_mul_block laws U a c c' (Ne.symm hc), Matrix.mul_zero, zero_mulVec]

/-- The adjoint of one line `λ(e_{j f}) ρ(e_{f k})` times another is the product of `λ(e_{f j})
    λ(e_{j' f'})` and `ρ(e_{k f}) ρ(e_{f' k'})`, with `f` the first index of each block. -/
theorem lineOf_adj_mul (a : Fin C.letters) (b c b' c' : Fin U.blocks) (j : Fin (U.size b))
    (k : Fin (U.size c)) (j' : Fin (U.size b')) (k' : Fin (U.size c')) :
    (C.lam a (U.unit b j (U.first b)) * C.rho a (U.unit c (U.first c) k))ᴴ *
        (C.lam a (U.unit b' j' (U.first b')) * C.rho a (U.unit c' (U.first c') k')) =
      (C.lam a (U.unit b (U.first b) j) * C.lam a (U.unit b' j' (U.first b'))) *
        (C.rho a (U.unit c k (U.first c)) * C.rho a (U.unit c' (U.first c') k')) := by
  rw [conjTranspose_mul, rho_unit_conjTranspose laws, lam_unit_conjTranspose laws]
  rw [← lam_rho_comm laws, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (C.rho a _) (C.lam a _),
    ← lam_rho_comm laws]
  simp only [Matrix.mul_assoc]

omit laws in
/-- Moving a matrix to the other side of the Hermitian product. -/
theorem cinner_mulVec_left {X : Type} [Fintype X] (M : Matrix X X ℂ) (v w : X → ℂ) :
    cinner (M *ᵥ v) w = cinner v (Mᴴ *ᵥ w) := by
  rw [cinner_mulVec, conjTranspose_conjTranspose]

/-- The inner products of the lines. -/
theorem lineOf_cinner (a : Fin C.letters) (b c b' c' : Fin U.blocks) (j : Fin (U.size b))
    (k : Fin (U.size c)) (j' : Fin (U.size b')) (k' : Fin (U.size c'))
    (ξ ξ' : Fin C.rdim × Fin (C.letterDim a) → ℂ) :
    cinner (lineOf U a b c j k ξ) (lineOf U a b' c' j' k' ξ') =
      cinner ξ (((C.lam a (U.unit b (U.first b) j) * C.lam a (U.unit b' j' (U.first b'))) *
        (C.rho a (U.unit c k (U.first c)) * C.rho a (U.unit c' (U.first c') k'))) *ᵥ ξ') := by
  rw [lineOf, lineOf, cinner_mulVec_left, mulVec_mulVec, lineOf_adj_mul laws]

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix

variable {C : ComplexRecordData}

/-- **The reader ranges as sums of matrix bimodules** (Lemma 13.23): for every letter `a`,
reader `i` and pair of blocks `(b, c)` a multiplicity and orthonormal lines `w_(μ,j,k)` in the range
of `Θ_i`, on which the reference acts on both sides as on the matrix units of `M_(n_b × n_c)`,
spanning the range of `Θ_i`; the lines at `(0, 0)` span the corner
`e_(b,0,0) Θ_i F(Y_a) e_(c,0,0)`; all entries are algebraic. -/
structure LetterLines (U : C.ReferenceUnits) where
  mult : (a : Fin C.letters) → Fin (C.slots (C.letterSort a)) → Fin U.blocks → Fin U.blocks → ℕ
  line : (a : Fin C.letters) → (i : Fin (C.slots (C.letterSort a))) → (b c : Fin U.blocks) →
    Fin (mult a i b c) → Fin (U.size b) → Fin (U.size c) → (Fin C.rdim × Fin (C.letterDim a) → ℂ)
  line_reader : ∀ a i b c μ j k, C.reader a i *ᵥ line a i b c μ j k = line a i b c μ j k
  line_left : ∀ a i b c μ j k b' j' j'',
    C.lam a (U.unit b' j' j'') *ᵥ line a i b c μ j k =
      if h : b' = b then (if (h ▸ j'') = j then line a i b c μ (h ▸ j') k else 0) else 0
  line_right : ∀ a i b c μ j k c' k' k'',
    C.rho a (U.unit c' k' k'') *ᵥ line a i b c μ j k =
      if h : c' = c then (if (h ▸ k') = k then line a i b c μ j (h ▸ k'') else 0) else 0
  line_orthonormal : ∀ a i b c μ j k b' c' μ' j' k',
    cinner (line a i b c μ j k) (line a i b' c' μ' j' k') =
      if h : b = b' ∧ c = c' then
        (if (h.1 ▸ h.2 ▸ μ) = μ' ∧ (h.1 ▸ j) = j' ∧ (h.2 ▸ k) = k' then 1 else 0) else 0
  reader_expand : ∀ a i (v : Fin C.rdim × Fin (C.letterDim a) → ℂ),
    C.reader a i *ᵥ v = ∑ b, ∑ c, ∑ μ, ∑ j, ∑ k, cinner (line a i b c μ j k) v • line a i b c μ j k
  line_corner : ∀ a i b c (v : Fin C.rdim × Fin (C.letterDim a) → ℂ), C.reader a i *ᵥ v = v →
    C.lam a (U.unit b (U.first b) (U.first b)) *ᵥ v = v →
    C.rho a (U.unit c (U.first c) (U.first c)) *ᵥ v = v →
    v = ∑ μ, cinner (line a i b c μ (U.first b) (U.first c)) v • line a i b c μ (U.first b) (U.first c)
  algebraic : ∀ a i b c μ j k p, line a i b c μ j k p ∈ algebraicImage

/-- Algebraic matrices map algebraic vectors to algebraic vectors. -/
theorem algMat_mulVec {X Y : Type} [Fintype Y] {M : Matrix X Y ℂ} {v : Y → ℂ} (hM : AlgMat M)
    (hv : ∀ p, v p ∈ algebraicImage) (p : X) : (M *ᵥ v) p ∈ algebraicImage :=
  Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hM p k) (hv k)

/-- Commuting matrices commute after multiplying on the left. -/
theorem comm_left {X : Type} [Fintype X] {P Q : Matrix X X ℂ} (h : P * Q = Q * P) (R : Matrix X X ℂ) :
    P * (Q * R) = Q * (P * R) := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- A pair of matrix units splits. -/
theorem unit_pair_split (laws : C.Laws) (U : C.ReferenceUnits) (a : Fin C.letters) (b c : Fin U.blocks)
    (j : Fin (U.size b)) (k : Fin (U.size c)) :
    C.lam a (U.unit b j j) * C.rho a (U.unit c k k) =
      (C.lam a (U.unit b j (U.first b)) * C.rho a (U.unit c (U.first c) k)) *
        (C.lam a (U.unit b (U.first b) j) * C.rho a (U.unit c k (U.first c))) := by
  rw [← lam_unit_mul laws U a b j (U.first b) j, ← rho_unit_mul laws U a c k (U.first c) k]
  simp only [Matrix.mul_assoc]
  rw [comm_left (lam_rho_comm laws a _ _).symm]

/-- A corner projection times a pair. -/
theorem cornerProj_mul_pair (laws : C.Laws) (U : C.ReferenceUnits) (a : Fin C.letters)
    (i : Fin (C.slots (C.letterSort a))) (b c : Fin U.blocks) (j : Fin (U.size b)) (k : Fin (U.size c)) :
    cornerProj U a i b c * (C.lam a (U.unit b (U.first b) j) * C.rho a (U.unit c k (U.first c))) *
        C.reader a i =
      C.lam a (U.unit b (U.first b) j) * C.rho a (U.unit c k (U.first c)) * C.reader a i := by
  have hTT : C.reader a i * C.reader a i = C.reader a i := by simpa using laws.reader_orth a i i
  rw [cornerProj]
  simp only [Matrix.mul_assoc]
  rw [comm_left (lam_rho_comm laws a _ _).symm,
    ← Matrix.mul_assoc (C.lam a (U.unit b (U.first b) (U.first b))) (C.lam a (U.unit b (U.first b) j)),
    lam_unit_mul laws,
    ← Matrix.mul_assoc (C.rho a (U.unit c (U.first c) (U.first c))) (C.rho a (U.unit c k (U.first c))),
    rho_unit_mul laws, ← Matrix.mul_assoc (C.reader a i) (C.lam a _), reader_lam laws,
    Matrix.mul_assoc (C.lam a _), ← Matrix.mul_assoc (C.reader a i) (C.rho a _), reader_rho laws,
    Matrix.mul_assoc (C.rho a _), hTT]

/-- The adjoint of a pair times a reader. -/
theorem pair_reader_conjTranspose (laws : C.Laws) (U : C.ReferenceUnits) (a : Fin C.letters)
    (i : Fin (C.slots (C.letterSort a))) (b c : Fin U.blocks) (j : Fin (U.size b)) (k : Fin (U.size c)) :
    (C.lam a (U.unit b (U.first b) j) * C.rho a (U.unit c k (U.first c)) * C.reader a i)ᴴ =
      C.reader a i * (C.lam a (U.unit b j (U.first b)) * C.rho a (U.unit c (U.first c) k)) := by
  rw [conjTranspose_mul, conjTranspose_mul, laws.reader_herm, rho_unit_conjTranspose laws,
    lam_unit_conjTranspose laws, ← lam_rho_comm laws]

/-- **Every reader range is a sum of matrix bimodules with algebraic orthonormal lines**
(Lemmas 13.23 and 13.19). -/
theorem exists_letterLines (laws : C.Laws) (alg : ∀ z ∈ C.entries, IsAlgebraic ℚ z)
    (U : C.ReferenceUnits) : Nonempty (C.LetterLines U) := by
  classical
  have corner : ∀ a i b c, ∃ (n : ℕ) (ξ : Fin n → Fin C.rdim × Fin (C.letterDim a) → ℂ),
      (∀ μ ν, cinner (ξ μ) (ξ ν) = if μ = ν then 1 else 0) ∧
      (∀ μ, cornerProj U a i b c *ᵥ ξ μ = ξ μ) ∧
      (∀ u, cornerProj U a i b c *ᵥ u = u → u = ∑ μ, cinner (ξ μ) u • ξ μ) ∧
      (∀ μ p, ξ μ p ∈ algebraicImage) := by
    intro a i b c
    have hc := cornerProj_herm_idem laws U a i b c
    exact exists_orthonormal_range _ (algMat_mul (algMat_mul (algMat_reader alg a i)
      (algMat_lam alg a (U.algebraic _ _ _))) (algMat_rho alg a (U.algebraic _ _ _))) hc.2 hc.1
  choose mult ξ horth hfix hspan halg using corner
  have hTT : ∀ a i, C.reader a i * C.reader a i = C.reader a i := fun a i => by
    simpa using laws.reader_orth a i i
  have hT : ∀ a i b c μ, C.reader a i *ᵥ ξ a i b c μ = ξ a i b c μ := by
    intro a i b c μ
    conv_lhs => rw [← hfix a i b c μ]
    rw [mulVec_mulVec, cornerProj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTT]
    exact hfix a i b c μ
  have hAB : ∀ a i b c μ, (C.lam a (U.unit b (U.first b) (U.first b)) *
      C.rho a (U.unit c (U.first c) (U.first c))) *ᵥ ξ a i b c μ = ξ a i b c μ := by
    intro a i b c μ
    conv_lhs => rw [← hfix a i b c μ]
    rw [mulVec_mulVec, cornerProj]
    have key : C.lam a (U.unit b (U.first b) (U.first b)) * C.rho a (U.unit c (U.first c) (U.first c)) *
        (C.reader a i * C.lam a (U.unit b (U.first b) (U.first b)) *
          C.rho a (U.unit c (U.first c) (U.first c))) =
        C.reader a i * C.lam a (U.unit b (U.first b) (U.first b)) *
          C.rho a (U.unit c (U.first c) (U.first c)) := by
      simp only [Matrix.mul_assoc]
      rw [comm_left (reader_rho laws a i _).symm, comm_left (reader_lam laws a i _).symm,
        comm_left (lam_rho_comm laws a _ _).symm, ← Matrix.mul_assoc (C.lam a _) (C.lam a _),
        lam_unit_mul laws, rho_unit_mul laws]
    rw [key]
    exact hfix a i b c μ
  let line : (a : Fin C.letters) → (i : Fin (C.slots (C.letterSort a))) → (b c : Fin U.blocks) →
      Fin (mult a i b c) → Fin (U.size b) → Fin (U.size c) → (Fin C.rdim × Fin (C.letterDim a) → ℂ) :=
    fun a i b c μ j k => lineOf U a b c j k (ξ a i b c μ)
  have term : ∀ a i (v : Fin C.rdim × Fin (C.letterDim a) → ℂ) b j c k,
      (C.lam a (U.unit b j j) * C.rho a (U.unit c k k)) *ᵥ (C.reader a i *ᵥ v) =
        ∑ μ, cinner (line a i b c μ j k) v • line a i b c μ j k := by
    intro a i v b j c k
    have hu : cornerProj U a i b c *ᵥ ((C.lam a (U.unit b (U.first b) j) * C.rho a (U.unit c k (U.first c))) *ᵥ
        (C.reader a i *ᵥ v)) = (C.lam a (U.unit b (U.first b) j) * C.rho a (U.unit c k (U.first c))) *ᵥ
        (C.reader a i *ᵥ v) := by
      simp only [mulVec_mulVec]
      rw [← Matrix.mul_assoc, cornerProj_mul_pair laws U]
    have hcoef : ∀ μ, cinner (ξ a i b c μ) ((C.lam a (U.unit b (U.first b) j) *
        C.rho a (U.unit c k (U.first c))) *ᵥ (C.reader a i *ᵥ v)) = cinner (line a i b c μ j k) v := by
      intro μ
      rw [mulVec_mulVec, cinner_mulVec, pair_reader_conjTranspose laws U, ← mulVec_mulVec]
      exact congrArg (fun x => cinner x v) (lineOf_reader laws U a i b c j k _ (hT a i b c μ))
    rw [unit_pair_split laws U, ← mulVec_mulVec, hspan a i b c _ hu]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hcoef]
    rfl
  refine ⟨{ mult := mult
            line := line
            line_reader := fun a i b c μ j k => lineOf_reader laws U a i b c j k _ (hT a i b c μ)
            line_left := fun a i b c μ j k b' j' j'' => lineOf_left laws U a b c j k _ b' j' j''
            line_right := fun a i b c μ j k c' k' k'' => lineOf_right laws U a b c j k _ c' k' k''
            line_orthonormal := ?_
            reader_expand := ?_
            line_corner := ?_
            algebraic := ?_ }⟩
  · intro a i b c μ j k b' c' μ' j' k'
    change cinner (lineOf U a b c j k _) (lineOf U a b' c' j' k' _) = _
    rw [lineOf_cinner laws]
    by_cases hb : b = b'
    · subst hb
      by_cases hc : c = c'
      · subst hc
        simp only [and_self, dite_true]
        by_cases hj : j = j'
        · subst hj
          rw [lam_unit_mul laws]
          by_cases hk : k = k'
          · subst hk
            rw [rho_unit_mul laws, hAB, horth]
            simp
          · rw [rho_unit_mul_mid laws U a c (U.first c) k' k (U.first c) (Ne.symm hk), Matrix.mul_zero,
              zero_mulVec, cinner_zero_right]
            simp [hk]
        · rw [lam_unit_mul_mid laws U a b (U.first b) j j' (U.first b) hj, Matrix.zero_mul, zero_mulVec,
            cinner_zero_right]
          simp [hj]
      · rw [rho_unit_mul_block laws U a c' c (Ne.symm hc), Matrix.mul_zero, zero_mulVec, cinner_zero_right]
        simp [hc]
    · rw [lam_unit_mul_block laws U a b b' hb, Matrix.zero_mul, zero_mulVec, cinner_zero_right]
      simp [hb]
  · intro a i v
    have one_split : (1 : Matrix (Fin C.rdim × Fin (C.letterDim a)) (Fin C.rdim × Fin (C.letterDim a)) ℂ) =
        ∑ b, ∑ j, ∑ c, ∑ k, C.lam a (U.unit b j j) * C.rho a (U.unit c k k) := by
      have h1 : C.lam a C.unit * C.rho a C.unit = 1 := by
        rw [lam_unit laws, rho_unit laws, Matrix.one_mul]
      rw [← h1, ← U.unit_sum, lam_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [lam_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rho_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [rho_sum, Finset.mul_sum]
    calc C.reader a i *ᵥ v = 1 *ᵥ (C.reader a i *ᵥ v) := (one_mulVec _).symm
      _ = ∑ b, ∑ j, ∑ c, ∑ k, ∑ μ, cinner (line a i b c μ j k) v • line a i b c μ j k := by
        rw [one_split]
        simp only [Matrix.sum_mulVec, term]
      _ = _ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ =>
          (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm
  · intro a i b c v h1 h2 h3
    have hv : cornerProj U a i b c *ᵥ v = v := by
      rw [cornerProj, ← mulVec_mulVec, h3, ← mulVec_mulVec, h2, h1]
    have hl : ∀ μ, line a i b c μ (U.first b) (U.first c) = ξ a i b c μ := fun μ => hAB a i b c μ
    simp only [hl]
    exact hspan a i b c v hv
  · intro a i b c μ j k p
    exact algMat_mulVec (algMat_mul (algMat_lam alg a (U.algebraic _ _ _))
      (algMat_rho alg a (U.algebraic _ _ _))) (halg a i b c μ) p

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
