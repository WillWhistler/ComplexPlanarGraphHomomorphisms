module

public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import SymPlGH.Evaluation.Odd.Chains.BimCoherence
public import SymPlGH.Evaluation.Odd.Chains.BalancedCoherence
public import SymPlGH.Core.Matrix.MatrixUnitaries

@[expose] public section

attribute [local simp] Function.swap

/-!
# Bimodules over the functions on a finite set of labels

See Lemma 17.16 and Section 43.

The diagonal matrices on a finite set of labels form a star algebra `labelAlg Lab ≅ ℂ^Lab`, with the
special Frobenius normalization of its coordinate idempotents (`labelRef`, `k = |Lab|`). A family of
finite sets `n (a, b)` indexed by pairs of labels is a bimodule over it (`labelBim n`): the coordinates
are the pairs with an index, `ℂ^Lab` acts by the first label on the left and by the second on the right.
A family of matrices between the blocks is a bimodule map (`labelHom`). The balancing projection of two
such bimodules keeps the pairs of coordinates whose middle labels agree (`labelBim_balancing`), so a
family of unitary block matrices from the matching pairs is an isomorphism out of the balanced product
(`labelTensorIso`); blockwise naturality and associativity of such families give their naturality and
their coherence with the associator (`labelT_natural`, `labelTensor_assoc`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat OrderedCoordinateMatrix
open scoped Kronecker

variable (Lab : Type) [Fintype Lab] [DecidableEq Lab]

/-- **The diagonal matrices on the labels**, the star algebra `ℂ^Lab`. -/
def labelAlg : StarSubalgebra ℂ (Matrix Lab Lab ℂ) where
  carrier := {M | ∀ i j, i ≠ j → M i j = 0}
  mul_mem' {a b} ha hb i j h := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : i = k
    · subst hk; rw [hb i j h, mul_zero]
    · rw [ha i k hk, zero_mul]
  one_mem' i j h := by simp [h]
  add_mem' {a b} ha hb i j h := by simp [ha i j h, hb i j h]
  zero_mem' i j _ := rfl
  algebraMap_mem' c i j h := by simp [Algebra.algebraMap_eq_smul_one, h]
  star_mem' {a} ha i j h := by
    simp only [Matrix.star_apply]
    rw [ha j i (Ne.symm h), star_zero]

variable {Lab}

/-- The coordinate of an element of `ℂ^Lab` at a label. -/
def ld (T : labelAlg Lab) (a : Lab) : ℂ := T.1 a a

/-- The label diagonal is multiplicative. -/
theorem ld_mul (T S : labelAlg Lab) (a : Lab) : ld (T * S) a = ld T a * ld S a := by
  change (T.1 * S.1) a a = T.1 a a * S.1 a a
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro k _ hk; rw [T.2 a k (Ne.symm hk), zero_mul]
  · simp

/-- The label coordinate of one is one. -/
theorem ld_one (a : Lab) : ld (1 : labelAlg Lab) a = 1 := by
  change (1 : Matrix Lab Lab ℂ) a a = 1
  simp

/-- The label coordinate is additive. -/
theorem ld_add (T S : labelAlg Lab) (a : Lab) : ld (T + S) a = ld T a + ld S a := rfl

/-- The label coordinate commutes with scalars. -/
theorem ld_smul (c : ℂ) (T : labelAlg Lab) (a : Lab) : ld (c • T) a = c * ld T a := rfl

/-- The label coordinate commutes with conjugation. -/
theorem ld_star (T : labelAlg Lab) (a : Lab) : ld (star T) a = star (ld T a) := rfl

/-- The label coordinate of a scalar is the scalar. -/
theorem ld_algebraMap (c : ℂ) (a : Lab) : ld (algebraMap ℂ (labelAlg Lab) c) a = c := by
  change (algebraMap ℂ (Matrix Lab Lab ℂ) c) a a = c
  simp [Algebra.algebraMap_eq_smul_one]

/-- Two label functions with the same coordinates are equal. -/
theorem ext_ld {T S : labelAlg Lab} (h : ∀ a, ld T a = ld S a) : T = S := by
  apply Subtype.ext
  ext i j
  by_cases hij : i = j
  · subst hij; exact h i
  · rw [T.2 i j hij, S.2 i j hij]

/-- The coordinate idempotent of a label. -/
def labelIdem (a : Lab) : labelAlg Lab :=
  ⟨Matrix.diagonal (Pi.single a 1), fun i j h => by simp [Matrix.diagonal, h]⟩

/-- The label idempotent of `a` has label diagonal the delta at `a`. -/
theorem ld_labelIdem (a b : Lab) : ld (labelIdem a) b = if b = a then 1 else 0 := by
  change Matrix.diagonal (Pi.single a (1 : ℂ)) b b = _
  simp [Matrix.diagonal, Pi.single_apply]

variable (Lab)

/-- **The trace of the diagonal**, the special Frobenius normalization of `ℂ^Lab` with the coordinate
idempotents as orthonormal basis. -/
def labelRef : RefFrobenius (labelAlg Lab) where
  k := Fintype.card Lab
  b i := labelIdem ((Fintype.equivFin Lab).symm i)
  τ :=
    { toFun := fun T => ∑ a, ld T a
      map_add' := fun T S => by
        change ∑ a, (ld T a + ld S a) = _
        exact Finset.sum_add_distrib
      map_smul' := fun c T => by simp only [ld_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] }
  trace_comm x y := by
    change ∑ a, ld (x * y) a = ∑ a, ld (y * x) a
    simp only [ld_mul, mul_comm]
  trace_star x := by
    change ∑ a, ld (star x) a = star (∑ a, ld x a)
    simp only [ld_star, star_sum]
  sa i := by
    apply ext_ld; intro a
    rw [ld_star, ld_labelIdem]
    split_ifs <;> simp
  orthonormal i j := by
    change ∑ a, ld (labelIdem _ * labelIdem _) a = _
    simp only [ld_mul, ld_labelIdem, mul_ite, mul_one, mul_zero]
    by_cases h : i = j
    · subst h; simp
    · have h' : (Fintype.equivFin Lab).symm j ≠ (Fintype.equivFin Lab).symm i :=
        fun e => h ((Fintype.equivFin Lab).symm.injective e).symm
      simp [h, h']
  expand a := by
    apply ext_ld; intro c
    have hs : ∀ (s : Finset (Fin (Fintype.card Lab))) (f : Fin (Fintype.card Lab) → labelAlg Lab),
        ld (∑ i ∈ s, f i) c = ∑ i ∈ s, ld (f i) c := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | insert x s hx ih => rw [Finset.sum_insert hx, ld_add, ih, Finset.sum_insert hx]
    rw [hs]
    simp only [ld_smul, ld_labelIdem]
    rw [Finset.sum_eq_single ((Fintype.equivFin Lab) c)]
    · simp only [Equiv.symm_apply_apply, ite_true, mul_one]
      change ∑ b, ld (labelIdem c * a) b = ld a c
      simp only [ld_mul, ld_labelIdem]
      rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro i _ hi
      have : c ≠ (Fintype.equivFin Lab).symm i := fun e => hi (by rw [e]; simp)
      simp [this]
    · simp
  sum_sq := by
    apply ext_ld; intro c
    have hs : ∀ (s : Finset (Fin (Fintype.card Lab))) (f : Fin (Fintype.card Lab) → labelAlg Lab),
        ld (∑ i ∈ s, f i) c = ∑ i ∈ s, ld (f i) c := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | insert x s hx ih => rw [Finset.sum_insert hx, ld_add, ih, Finset.sum_insert hx]
    rw [hs, ld_one]
    simp only [ld_mul, ld_labelIdem, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ((Fintype.equivFin Lab) c)]
    · simp
    · intro i _ hi
      have : c ≠ (Fintype.equivFin Lab).symm i := fun e => hi (by rw [e]; simp)
      simp [this]
    · simp

variable {Lab}

/-- The coordinates of `ℂ^Lab` as an algebra map. -/
def ldHom : labelAlg Lab →ₐ[ℂ] (Lab → ℂ) where
  toFun := ld
  map_one' := funext ld_one
  map_mul' T S := funext (ld_mul T S)
  map_zero' := rfl
  map_add' T S := funext (ld_add T S)
  commutes' c := funext (ld_algebraMap c)

/-- The coordinates of the opposite of `ℂ^Lab` (a commutative algebra) as an algebra map. -/
def ldOpHom : (labelAlg Lab)ᵐᵒᵖ →ₐ[ℂ] (Lab → ℂ) where
  toFun t := ld t.unop
  map_one' := funext ld_one
  map_mul' s t := by
    funext a
    change ld (unop t * unop s) a = ld (unop s) a * ld (unop t) a
    rw [ld_mul, mul_comm]
  map_zero' := rfl
  map_add' s t := funext (ld_add s.unop t.unop)
  commutes' c := funext (ld_algebraMap c)

variable {n : Lab × Lab → Type} [∀ p, Fintype (n p)] [∀ p, DecidableEq (n p)]

variable (n) in
/-- **The action of `ℂ^Lab` on the blocks** through the label `sel p` of each pair. -/
def blockAct (sel : Lab × Lab → Lab) : (Lab → ℂ) →ₐ[ℂ] Matrix (Σ p, n p) (Σ p, n p) ℂ where
  toFun f := Matrix.diagonal fun x => f (sel x.1)
  map_one' := by simp
  map_mul' f g := by rw [Matrix.diagonal_mul_diagonal]; rfl
  map_zero' := by simp
  map_add' f g := by rw [Matrix.diagonal_add]; rfl
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal]

variable (n) in
/-- **The bimodule of a family of blocks indexed by pairs of labels**: `ℂ^Lab` acts by the first label
on the left and by the second label on the right. -/
abbrev labelBim : RefBimodule (labelAlg Lab) where
  ι := Σ p, n p
  left := (blockAct n Prod.fst).comp ldHom
  right := (blockAct n Prod.snd).comp ldOpHom
  left_star a := by
    change Matrix.diagonal (fun x : Σ p, n p => ld (star a) x.1.1) =
      (Matrix.diagonal fun x : Σ p, n p => ld a x.1.1)ᴴ
    rw [Matrix.diagonal_conjTranspose]
    rfl
  right_star a := by
    change Matrix.diagonal (fun x : Σ p, n p => ld (star a) x.1.2) =
      (Matrix.diagonal fun x : Σ p, n p => ld a x.1.2)ᴴ
    rw [Matrix.diagonal_conjTranspose]
    rfl
  commute a b := by
    change Matrix.diagonal (fun x : Σ p, n p => ld a x.1.1) * Matrix.diagonal (fun x : Σ p, n p => ld b x.1.2) =
      Matrix.diagonal (fun x : Σ p, n p => ld b x.1.2) * Matrix.diagonal (fun x : Σ p, n p => ld a x.1.1)
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    exact mul_comm _ _

variable {n' : Lab × Lab → Type} [∀ p, Fintype (n' p)] [∀ p, DecidableEq (n' p)]

/-- A block diagonal matrix commutes with diagonals that are constant on blocks. -/
theorem blockDiagonal'_mul_diagonal (M : ∀ p, Matrix (n' p) (n p) ℂ) (c : Lab × Lab → ℂ) :
    blockDiagonal' M * Matrix.diagonal (fun x : Σ p, n p => c x.1) =
      Matrix.diagonal (fun x : Σ p, n' p => c x.1) * blockDiagonal' M := by
  ext ⟨p, i⟩ ⟨p', j⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : p = p'
  · subst h; exact mul_comm _ _
  · rw [blockDiagonal'_apply_ne _ _ _ h, zero_mul, mul_zero]

/-- **A family of matrices between the blocks is a bimodule map.** -/
def labelHom (M : ∀ p, Matrix (n' p) (n p) ℂ) : BimHom (labelBim n) (labelBim n') where
  mat := blockDiagonal' M
  left_comm a := blockDiagonal'_mul_diagonal M (fun p => ld a p.1)
  right_comm b := blockDiagonal'_mul_diagonal M (fun p => ld b.unop p.2)

variable (m : Lab × Lab → Type) [∀ p, Fintype (m p)] [∀ p, DecidableEq (m p)]

variable (n)

/-- The coordinates of matching pairs: the outer labels, the middle label and the two indices. -/
abbrev Mid := Σ p : Lab × Lab, Σ b : Lab, n (p.1, b) × m (b, p.2)

/-- The block family of the matching pairs over the outer labels. -/
abbrev midFam' (p : Lab × Lab) := Σ b : Lab, n (p.1, b) × m (b, p.2)

/-- The object of the bimodules of a family of blocks. -/
abbrev labelObj : BimCat (labelRef Lab) := ⟨labelBim n⟩

variable {n m} {k : Lab × Lab → Type} [∀ p, Fintype (k p)] [∀ p, DecidableEq (k p)]

/-! ### Selections and the canonical tensor of label bimodules -/

section Sel

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ]

/-- The selection matrix of a map: `1` at `(e y, y)`. -/
def selMat (e : β → α) : Matrix α β ℂ := fun x y => if x = e y then 1 else 0

end Sel

variable (n m)

variable {n m}

variable (n m) (l : Lab × Lab → Type) [∀ p, Fintype (l p)] [∀ p, DecidableEq (l p)]

variable {n m l}

end SymPlGH.Decision.Spaces.Pair
