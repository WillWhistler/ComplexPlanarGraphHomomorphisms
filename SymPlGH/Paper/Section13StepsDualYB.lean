module

public import SymPlGH.Core.ProbeHalfBraidMatrices
public import SymPlGH.Paper.Section13CarriedPassage
public import SymPlGH.Paper.Section13MagicUnitary

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Yang-Baxter relation for the dual wire (Lemma 13.10)

Label wires `A` and `B` with a passage `C : A ⊗ B → B ⊗ A` between them pass a wire `X` by passages
`f : A ⊗ X → X ⊗ A` and `g : B ⊗ X → X ⊗ B` (matrices with rows `X × A` and columns `A × X`, in the
convention of `passageBlock`). The space of the dual wire `X̄` is that of `X` with the dual basis,
and its cups are `r = ∑ₓ eₓ ⊗ eₓ` on `X̄ ⊗ X` and `s = ∑ₓ eₓ ⊗ eₓ` on `X ⊗ X̄`. The *mate* of `f` is
`f̄ = (1 ⊗ 1 ⊗ s*) (1 ⊗ f⁻¹ ⊗ 1) (r ⊗ 1 ⊗ 1) : A ⊗ X̄ → X̄ ⊗ A` (`mate`, `mate_apply_cups`); its
entry at `(a', a)` is the entry of `f` at `(a, a')` transposed (`passageBlock_mate`).

* `mate_isPassage`: the mate of a passage is a passage of `A` through `X̄`.
* `probeHalfBraid_adjoint`: if `C`, `f`, `g` satisfy the Yang-Baxter relation, then so do `C*`, `g`,
  `f` (the relation for the inverses).
* `dual_yb` (**Lemma 13.10**): if `C`, `f`, `g` satisfy the Yang-Baxter relation (13.yb), then so
  do `C`, `f̄`, `ḡ`, for the wire `X̄`; `dual_yb_matrices` states it with the operators of (13.yb).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDualYB

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X]

/-- **A passage of a label wire `A` through a wire `X`**: a unitary `A ⊗ X → X ⊗ A` that carries the
vector `1` of `A` across and is natural for the adjoint of the copying tensor (13.passage). -/
def IsPassage (pass : Matrix (X × A) (A × X) ℂ) : Prop :=
  passᴴ * pass = 1 ∧ pass * passᴴ = 1 ∧
    MatrixPassNatural (successiveCablePassage pass pass) pass (coordinateCopy (C := A))ᴴ ∧
    ∀ a, ∑ x, passageBlock pass a x = 1

/-- **The mate** `f̄ = (1 ⊗ 1 ⊗ s*) (1 ⊗ f⁻¹ ⊗ 1) (r ⊗ 1 ⊗ 1)` of a passage `f` of `A` through `X`,
a map `A ⊗ X̄ → X̄ ⊗ A`; the inverse of the unitary `f` is `fᴴ`. In entries:
`f̄ (x, a') (a, φ) = fᴴ (a', φ) (x, a)`. -/
def mate (f : Matrix (X × A) (A × X) ℂ) : Matrix (X × A) (A × X) ℂ :=
  Matrix.of fun p q => fᴴ (p.2, q.2) (p.1, q.1)

/-- The cup `r = ∑ₓ eₓ ⊗ eₓ` of `X̄ ⊗ X`, and likewise `s` of `X ⊗ X̄`, as a column. -/
def mateCup : Matrix (X × X) Unit ℂ := Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

/-- **The mate is given by the cups**: `f̄ (e_a ⊗ e_φ)` has the coefficient
`∑_{x₂, y} r(x, x₂) fᴴ (a', y) (x₂, a) s(y, φ)` at `e_x ⊗ e_{a'}`, which is the composite
`(1 ⊗ 1 ⊗ s*) (1 ⊗ f⁻¹ ⊗ 1) (r ⊗ 1 ⊗ 1)` read at these basis vectors. -/
theorem mate_apply_cups (f : Matrix (X × A) (A × X) ℂ) (x : X) (a' a : A) (φ : X) :
    mate f (x, a') (a, φ) =
      ∑ x₂ : X, ∑ y : X, mateCup (x, x₂) () * fᴴ (a', y) (x₂, a) * star (mateCup (y, φ) ()) := by
  simp only [mate, mateCup, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single φ]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  · intro x₂ _ hx
    simp [Ne.symm hx]
  · simp

/-- The entry of the mate at `(a', a)` is the conjugate of the entry of `f` at `(a, a')`. -/
theorem passageBlock_mate (f : Matrix (X × A) (A × X) ℂ) (a' a : A) :
    passageBlock (mate f) a' a = (passageBlock f a a').map star := by
  ext x φ
  simp [passageBlock, mate, Matrix.conjTranspose_apply]

/-- For Hermitian entries, the entry of the mate at `(a', a)` is the transpose of the entry of `f`
at `(a, a')`. -/
theorem passageBlock_mate_of_hermitian (f : Matrix (X × A) (A × X) ℂ)
    (herm : ∀ a x, (passageBlock f a x).IsHermitian) (a' a : A) :
    passageBlock (mate f) a' a = (passageBlock f a a')ᵀ := by
  rw [passageBlock_mate]
  have h := (herm a a').eq
  conv_lhs => rw [← h]
  ext x φ
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

/-- The entries of a passage form a magic array (Lemma 13.4). -/
theorem blocks_of_isPassage {f : Matrix (X × A) (A × X) ℂ} (hf : IsPassage f) :
    CheckerboardBlockProjections f :=
  checkerboardBlockProjections_of_copyNatural f hf.1 hf.2.1 hf.2.2.1 hf.2.2.2

/-- **The mate of a passage is a passage** of `A` through `X̄`: its entries are the transposed
entries, projections whose rows and columns sum to the identity. -/
theorem mate_isPassage {f : Matrix (X × A) (A × X) ℂ} (hf : IsPassage f) :
    IsPassage (mate f) := by
  have blocks := blocks_of_isPassage hf
  have hb := passageBlock_mate_of_hermitian f blocks.hermitian
  refine (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries (mate f)).2 ⟨?_, ?_, ?_, ?_⟩
  · intro a x
    rw [hb]
    exact (blocks.hermitian x a).transpose
  · intro a x
    rw [hb]
    have idem := blocks.idempotent x a
    change (passageBlock f x a)ᵀ * (passageBlock f x a)ᵀ = (passageBlock f x a)ᵀ
    rw [← Matrix.transpose_mul, idem.eq]
  · intro a
    simp only [hb]
    rw [← Matrix.transpose_sum, blocks.columnSum a, Matrix.transpose_one]
  · intro x
    simp only [hb]
    rw [← Matrix.transpose_sum, blocks.rowSum x, Matrix.transpose_one]

omit [DecidableEq A] [DecidableEq B] in
/-- `firstTwoProbeMatrix` is multiplicative. -/
theorem firstTwoProbeMatrix_mul {P₁ P₂ P₃ Q₁ Q₂ Q₃ : Type} [Fintype P₂] [Fintype Q₂]
    (U : Type) [Fintype U] [DecidableEq U]
    (M : Matrix (P₃ × Q₃) (P₂ × Q₂) ℂ) (N : Matrix (P₂ × Q₂) (P₁ × Q₁) ℂ) :
    firstTwoProbeMatrix U M * firstTwoProbeMatrix U N = firstTwoProbeMatrix U (M * N) := by
  unfold firstTwoProbeMatrix
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq A] [DecidableEq B] in
theorem firstTwoProbeMatrix_one {P₁ Q₁ : Type} [DecidableEq P₁] [DecidableEq Q₁]
    (U : Type) [DecidableEq U] :
    firstTwoProbeMatrix U (1 : Matrix (P₁ × Q₁) (P₁ × Q₁) ℂ) = 1 := by
  unfold firstTwoProbeMatrix
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **The relation for the inverses**: if `C`, `f`, `g` satisfy the Yang-Baxter relation and `C` is
unitary, then `C*`, `g`, `f` satisfy it, for the passage `C*` of `B` through `A`. -/
theorem probeHalfBraid_adjoint {C : Matrix (B × A) (A × B) ℂ} {f : Matrix (X × A) (A × X) ℂ}
    {g : Matrix (X × B) (B × X) ℂ} (iso : Cᴴ * C = 1) (coiso : C * Cᴴ = 1)
    (yb : ProbeHalfBraid C f g) : ProbeHalfBraid Cᴴ g f := by
  rw [probeHalfBraid_iff_matrices] at yb ⊢
  -- multiply the relation by `1 ⊗ C*` on the left and by `C* ⊗ 1` on the right
  symm
  calc firstTwoProbeMatrix B f * ((1 : Matrix A A ℂ) ⊗ₖ g) * firstTwoProbeMatrix X Cᴴ
      = ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ) * (((1 : Matrix X X ℂ) ⊗ₖ C) * firstTwoProbeMatrix B f *
          ((1 : Matrix A A ℂ) ⊗ₖ g)) * firstTwoProbeMatrix X Cᴴ := by
        rw [← Matrix.mul_assoc ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ), ← Matrix.mul_assoc
          ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ), ← Matrix.mul_kronecker_mul, Matrix.one_mul, iso,
          Matrix.one_kronecker_one, Matrix.one_mul]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ) * (firstTwoProbeMatrix A g * ((1 : Matrix B B ℂ) ⊗ₖ f) *
          (firstTwoProbeMatrix X C * firstTwoProbeMatrix X Cᴴ)) := by
        rw [yb]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ) * firstTwoProbeMatrix A g * ((1 : Matrix B B ℂ) ⊗ₖ f) := by
        rw [firstTwoProbeMatrix_mul, coiso, firstTwoProbeMatrix_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

/-- **The Yang-Baxter relation for the dual wire (Lemma 13.10).** Let the label wires `A` and `B`
have a passage `C` between them, and let them pass a wire `X` by passages `f` and `g`. If `C`, `f`
and `g` satisfy the Yang-Baxter relation (13.yb), then so do `C`, the mate `f̄` and the mate `ḡ`,
for the wire `X̄`. -/
theorem dual_yb {C : Matrix (B × A) (A × B) ℂ} {f : Matrix (X × A) (A × X) ℂ}
    {g : Matrix (X × B) (B × X) ℂ}
    (hC : SymPlGH.Paper.CarriedPassage.IsLabelPassage C) (hf : IsPassage f) (hg : IsPassage g)
    (yb : ProbeHalfBraid C f g) : ProbeHalfBraid C (mate f) (mate g) := by
  have inv := probeHalfBraid_adjoint hC.iso hC.coiso yb
  have hfb := passageBlock_mate_of_hermitian f (blocks_of_isPassage hf).hermitian
  have hgb := passageBlock_mate_of_hermitian g (blocks_of_isPassage hg).hermitian
  have hfH : ∀ a x, (passageBlock f a x)ᴴ = passageBlock f a x :=
    fun a x => ((blocks_of_isPassage hf).hermitian a x).eq
  have hgH : ∀ a x, (passageBlock g a x)ᴴ = passageBlock g a x :=
    fun a x => ((blocks_of_isPassage hg).hermitian a x).eq
  intro p u q v
  -- the relation for the inverses at the labels `v, q, u, p`, adjoint: its two sides are the
  -- transposes of the two sides of the relation for the mates
  have h := congrArg Matrix.conjTranspose (inv v q u p)
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    hfH, hgH, Matrix.conjTranspose_apply, star_star] at h
  simp only [hfb, hgb, ← Matrix.transpose_mul, ← Matrix.transpose_smul, ← Matrix.transpose_sum]
  exact congrArg Matrix.transpose h.symm

/-- **Lemma 13.10 with the operators of (13.yb)**: if
`(1 ⊗ C)(f ⊗ 1)(1 ⊗ g) = (g ⊗ 1)(1 ⊗ f)(C ⊗ 1)`, then the same holds with `f̄` and `ḡ` in place of
`f` and `g`. -/
theorem dual_yb_matrices {C : Matrix (B × A) (A × B) ℂ} {f : Matrix (X × A) (A × X) ℂ}
    {g : Matrix (X × B) (B × X) ℂ}
    (hC : SymPlGH.Paper.CarriedPassage.IsLabelPassage C) (hf : IsPassage f) (hg : IsPassage g)
    (yb : ((1 : Matrix X X ℂ) ⊗ₖ C) * firstTwoProbeMatrix B f * ((1 : Matrix A A ℂ) ⊗ₖ g) =
      firstTwoProbeMatrix A g * ((1 : Matrix B B ℂ) ⊗ₖ f) * firstTwoProbeMatrix X C) :
    ((1 : Matrix X X ℂ) ⊗ₖ C) * firstTwoProbeMatrix B (mate f) * ((1 : Matrix A A ℂ) ⊗ₖ mate g) =
      firstTwoProbeMatrix A (mate g) * ((1 : Matrix B B ℂ) ⊗ₖ mate f) *
        firstTwoProbeMatrix X C :=
  (probeHalfBraid_iff_matrices _ _ _).1
    (dual_yb hC hf hg ((probeHalfBraid_iff_matrices _ _ _).2 yb))

end SymPlGH.Paper.StepsDualYB
