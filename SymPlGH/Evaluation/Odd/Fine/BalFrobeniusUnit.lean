module

public import SymPlGH.Evaluation.Odd.Fine.BalFrobenius
public import SymPlGH.Core.SupportedFrobeniusProduct

/-!
# The Frobenius algebra on a letter from a special dagger Frobenius product with a central unit

Lemma 15.17 and Section 44. A product `mF` on two copies of a
letter `M` of `BalObj A` that is a special dagger Frobenius matrix with unit vector `ε`
(`SpecialDaggerFrobeniusMatrix mF ε 1`), balanced over the reference and intertwining the outer
actions, whose unit is central (`right y ε = left y ε`), gives flat data of a special dagger
Frobenius algebra of `BalObj A` on the letter (`FlatFrobeniusData.ofSpecial`): the flat unit maps
the basis element `b_j` of the reference to `b_j ε` (`unitColumns`). It intertwines the regular
actions because the basis expands every element (`BimCat.left_expand`; `unitColumns_left`,
`unitColumns_right`), and the unit laws of the algebra in the word category are the two actions
because `ε` is a two-sided unit of `mF`. A product balanced over the reference is absorbed by the
balancing projection (`bal_of_balanced`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open SymPlGH.CopyPartition OrderedCoordinateMatrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair.BalObj
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

variable (F) in
/-- **The unit columns** `b_j ε` of a vector of a bimodule. -/
def unitColumns (M : RefBimodule K) (ε : Matrix M.ι Unit ℂ) : Matrix M.ι (Fin F.k) ℂ :=
  Matrix.of fun q j => (M.left (F.b j) * ε) q ()

/-- The unit columns intertwine the left action of the regular bimodule with the left action of
    `M`. -/
theorem unitColumns_left (M : RefBimodule K) (ε : Matrix M.ι Unit ℂ) (x : K) :
    unitColumns F M ε * F.regular.left x = M.left x * unitColumns F M ε := by
  ext q j
  have h : (M.left x * unitColumns F M ε) q j = (M.left (x * F.b j) * ε) q () := by
    rw [map_mul, Matrix.mul_assoc]
    simp only [unitColumns, Matrix.mul_apply, Matrix.of_apply]
  have hL : ∀ i, F.regular.left x i j = F.τ (F.b i * (x * F.b j)) := fun i => rfl
  rw [h, show M.left (x * F.b j) = _ from BimCat.left_expand (F := F) ⟨M⟩ (x * F.b j)]
  simp only [unitColumns, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, hL]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- For a central column, the unit columns intertwine the right actions. -/
theorem unitColumns_right (M : RefBimodule K) (ε : Matrix M.ι Unit ℂ)
    (central : ∀ y : Kᵐᵒᵖ, M.right y * ε = M.left (unop y) * ε) (c : Kᵐᵒᵖ) :
    unitColumns F M ε * F.regular.right c = M.right c * unitColumns F M ε := by
  ext q j
  have h : (M.right c * unitColumns F M ε) q j = (M.left (F.b j * unop c) * ε) q () := by
    have e : M.right c * (M.left (F.b j) * ε) = M.left (F.b j * unop c) * ε := by
      rw [← Matrix.mul_assoc, ← op_unop c, ← M.commute, Matrix.mul_assoc, central, op_unop,
        ← Matrix.mul_assoc, ← map_mul]
    rw [← e]
    simp only [unitColumns, Matrix.mul_apply, Matrix.of_apply]
  have hR : ∀ i, F.regular.right c i j = F.τ (F.b i * (F.b j * unop c)) := fun i => rfl
  rw [h, show M.left (F.b j * unop c) = _ from BimCat.left_expand (F := F) ⟨M⟩ (F.b j * unop c)]
  simp only [unitColumns, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, hR]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section Insert

variable {X : Type} [Fintype X] [DecidableEq X] (mF : Matrix X (X × X) ℂ) (ε : Matrix X Unit ℂ)

/-- `T ⊗ₖ 1` applied to the inserted left unit of `ε` inserts the left unit of `T * ε`. -/
theorem insertLeftUnit_kron_mul (T : Matrix X X ℂ) :
    (T ⊗ₖ (1 : Matrix X X ℂ)) * insertLeftUnit ε = insertLeftUnit (T * ε) := by
  ext ⟨x, y⟩ z
  simp [insertLeftUnit, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- `1 ⊗ₖ T` applied to the inserted right unit of `ε` inserts the right unit of `T ε`. -/
theorem insertRightUnit_kron_mul (T : Matrix X X ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ T) * insertRightUnit ε = insertRightUnit (T * ε) := by
  ext ⟨x, y⟩ z
  simp [insertRightUnit, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- Entries of the multiplication with `T` and a left unit inserted. -/
theorem mul_kron_insertLeftUnit_apply (T : Matrix X X ℂ) (q r : X) :
    (mF * (T ⊗ₖ (1 : Matrix X X ℂ)) * insertLeftUnit ε) q r = ∑ s, mF q (s, r) * (T * ε) s () := by
  rw [Matrix.mul_assoc, insertLeftUnit_kron_mul]
  simp [insertLeftUnit, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- Entries of the multiplication with `T` and a right unit inserted. -/
theorem mul_kron_insertRightUnit_apply (T : Matrix X X ℂ) (q r : X) :
    (mF * ((1 : Matrix X X ℂ) ⊗ₖ T) * insertRightUnit ε) q r = ∑ t, mF q (r, t) * (T * ε) t () := by
  rw [Matrix.mul_assoc, insertRightUnit_kron_mul]
  simp [insertRightUnit, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

end Insert

variable {L : Type} {A : L → BimCat F} {a : L}

/-- The reassociation permutation is an isometry. -/
theorem prodAssoc_adj_mul :
    (ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι))ᴴ *
        ofEquiv (Equiv.prodAssoc (A a).bim.ι (A a).bim.ι (A a).bim.ι) = 1 := by
  rw [ofEquiv_adj, ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]

/-- `1 ⊗ₖ` distributes over finite sums. -/
theorem one_kron_sum {ι Z : Type} [Fintype ι] [Fintype Z] [DecidableEq Z] (f : ι → Matrix Z Z ℂ) :
    ∑ i, (1 : Matrix Z Z ℂ) ⊗ₖ f i = (1 : Matrix Z Z ℂ) ⊗ₖ ∑ i, f i := by
  ext ⟨p, q⟩ ⟨p', q'⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- **A product balanced over the reference is absorbed by the balancing projection.** -/
theorem bal_of_balanced (mF : Matrix (A a).bim.ι ((A a).bim.ι × (A a).bim.ι) ℂ)
    (h : ∀ x : K, mF * ((A a).bim.right (op x) ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) =
      mF * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ (A a).bim.left x)) :
    mF * bP A ((Word.letter a).tensor (Word.letter a)) = mF := by
  rw [bP_pair, Matrix.mul_sum]
  calc ∑ i, mF * ((A a).bim.right (op (F.b i)) ⊗ₖ (A a).bim.left (F.b i))
      = ∑ i, mF * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ (A a).bim.left (F.b i * F.b i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have e : (A a).bim.right (op (F.b i)) ⊗ₖ (A a).bim.left (F.b i) =
            ((A a).bim.right (op (F.b i)) ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) *
              ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ (A a).bim.left (F.b i)) := by
          rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        rw [e, ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, map_mul]
    _ = mF := by
        rw [← Matrix.mul_sum, one_kron_sum, ← map_sum, F.sum_sq, map_one, one_kronecker_one,
          Matrix.mul_one]

/-- **Flat Frobenius data from a special dagger Frobenius product with a central unit.** -/
def FlatFrobeniusData.ofSpecial (mF : Matrix (A a).bim.ι ((A a).bim.ι × (A a).bim.ι) ℂ)
    (ε : Matrix (A a).bim.ι Unit ℂ) (h : SpecialDaggerFrobeniusMatrix mF ε 1)
    (bal : mF * bP A ((Word.letter a).tensor (Word.letter a)) = mF)
    (mulL : ∀ x, mF * ((A a).bim.left x ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) =
      (A a).bim.left x * mF)
    (mulR : ∀ y, mF * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ (A a).bim.right y) =
      (A a).bim.right y * mF)
    (central : ∀ y : Kᵐᵒᵖ, (A a).bim.right y * ε = (A a).bim.left (unop y) * ε) :
    FlatFrobeniusData A a where
  mF := mF
  eF := unitColumns F (A a).bim ε
  bal := bal
  mulL := mulL
  mulR := mulR
  unitL x := unitColumns_left (A a).bim ε x
  unitR y := unitColumns_right (A a).bim ε central y
  assoc := by
    have e := h.assoc
    unfold multiplyFirstPair at e
    rw [← mul_ofEquiv, ← ofEquiv_adj, ← Matrix.mul_assoc] at e
    rw [← e, Matrix.mul_assoc _ _ (ofEquiv _), prodAssoc_adj_mul, Matrix.mul_one]
  actLeft := by
    ext q ⟨j, r⟩
    calc (mF * (unitColumns F (A a).bim ε ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ))) q (j, r)
        = ∑ s, mF q (s, r) * ((A a).bim.left (F.b j) * ε) s () := by
          simp only [Matrix.mul_apply, kroneckerMap_apply, unitColumns, Matrix.of_apply,
            Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = (mF * ((A a).bim.left (F.b j) ⊗ₖ (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)) *
            insertLeftUnit ε) q r := (mul_kron_insertLeftUnit_apply mF ε _ q r).symm
      _ = actL (A a) q (j, r) := by
          rw [mulL, Matrix.mul_assoc, h.leftUnit, Matrix.mul_one]
          rfl
  actRight := by
    ext q ⟨r, j⟩
    calc (mF * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ unitColumns F (A a).bim ε)) q (r, j)
        = ∑ t, mF q (r, t) * ((A a).bim.left (F.b j) * ε) t () := by
          simp only [Matrix.mul_apply, kroneckerMap_apply, unitColumns, Matrix.of_apply,
            Fintype.sum_prod_type, Matrix.one_apply, ite_mul, one_mul, zero_mul]
          rw [Fintype.sum_eq_single r (fun x hx => by simp [hx])]
          simp
      _ = ∑ t, mF q (r, t) * ((A a).bim.right (op (F.b j)) * ε) t () := by
          rw [central, unop_op]
      _ = (mF * ((1 : Matrix (A a).bim.ι (A a).bim.ι ℂ) ⊗ₖ (A a).bim.right (op (F.b j))) *
            insertRightUnit ε) q r := (mul_kron_insertRightUnit_apply mF ε _ q r).symm
      _ = actR (A a) q (r, j) := by
          rw [mulR, Matrix.mul_assoc, h.rightUnit, Matrix.mul_one]
          rfl
  special := h.special
  frobenius := by
    have e := h.frobenius
    unfold multiplyFirstPair at e
    rw [← mul_ofEquiv, ← ofEquiv_adj, conjTranspose_kronecker, conjTranspose_one] at e
    exact e.symm

end SymPlGH.Evaluation.Odd.Fine
