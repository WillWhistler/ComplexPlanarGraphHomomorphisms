module

public import SymPlGH.Evaluation.Odd.Fine.OpenedColumnTensor
public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# Merging a first pair of points into the reference beside later pairs Lemma 13.19; Lemma 15.17

Lemma 13.19 (opened points: the merges copy slots into new wires; the passage of the frame with the
pairs through a carrier is the passage of the old frame followed by the pairs, natural for the merges),
Lemma 15.17 (the pairs of the later codes pass back through the cell words of the earlier ones).

Let `Π` be a passage of the reference `K` through `W₁`, `S` a unitary passage of later pairs `Pn` through `W₁`, and
`m` a merge of the pairs into `K` whose adjoint commutes with the left multiplications of `K`, with the successive
passage `Π′ = succ(Π, S)` natural for `m`: `Π′ (m ⊗ 1) = (1 ⊗ m) Π`. A column `v` of `K ⊗ W₁` beside a column `N` of
`Pn ⊗ Wᵣ`, the later pairs passed back through `W₁` by `Sᴴ` (`pairsBackIn S v N`), is carried by the adjoint of the
merge to the tensor product over the reference of `v` with the merged column `mᴴ (η ⊗ N)`
(`mergeAdj_pairsBackIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {K : Type} [Fintype K] [DecidableEq K] {m : Matrix K (K × K) ℂ} {η : Matrix K Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)
  {W₁ Pn Wr Z₁ Z₂ : Type} [Fintype W₁] [DecidableEq W₁] [Fintype Pn] [DecidableEq Pn] [Fintype Wr]
  [DecidableEq Wr] [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂] [DecidableEq Z₂]

/-- **A column of `K ⊗ W₁` beside a column of `Pn ⊗ Wᵣ`, the later pairs passed back through `W₁`.** -/
def pairsBackIn (S : Matrix (W₁ × Pn) (Pn × W₁) ℂ) (v : Matrix (K × W₁) Z₁ ℂ) (N : Matrix (Pn × Wr) Z₂ ℂ) :
    Matrix ((K × Pn) × (W₁ × Wr)) (Z₁ × Z₂) ℂ :=
  Matrix.of fun i j => ∑ w, ∑ p, Sᴴ (i.1.2, i.2.1) (w, p) * v (i.1.1, w) j.1 * N (p, i.2.2) j.2

/-- **The unit of the reference beside a column of `Pn ⊗ Wᵣ`.** -/
def unitPairsBeside (η : Matrix K Unit ℂ) (N : Matrix (Pn × Wr) Z₂ ℂ) : Matrix ((K × Pn) × Wr) Z₂ ℂ :=
  Matrix.of fun i z => η i.1.1 () * N (i.1.2, i.2) z

include laws in
/-- **The adjoint of the merge on a point beside a column is the left multiplication by the point after the merge
of the unit beside the column.** -/
theorem lmulCol_mergeAdj {mg : Matrix (K × Pn) K ℂ}
    (hL : ∀ a, mgᴴ * (frobeniusLeftAction m a ⊗ₖ (1 : Matrix Pn Pn ℂ)) = frobeniusLeftAction m a * mgᴴ)
    (N : Matrix (Pn × Wr) Z₂ ℂ) (r : K) (y : Wr) (a : K) (z : Z₂) :
    lmulCol m ((mgᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ)) * unitPairsBeside η N) (r, y) (a, z) =
      ∑ p, mgᴴ r (a, p) * N (p, y) z := by
  rw [lmulCol_apply_left, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hL,
    ← Matrix.mul_one (1 : Matrix Wr Wr ℂ), Matrix.mul_kronecker_mul, Matrix.mul_assoc]
  have hu : frobeniusLeftAction m (ptCol a) * η = ptCol a := leftAction_unit laws (ptCol a)
  have e : ((frobeniusLeftAction m (ptCol a) ⊗ₖ (1 : Matrix Pn Pn ℂ)) ⊗ₖ (1 : Matrix Wr Wr ℂ)) * unitPairsBeside η N =
      Matrix.of fun (i : (K × Pn) × Wr) (z : Z₂) => (if i.1.1 = a then (1 : ℂ) else 0) * N (i.1.2, i.2) z := by
    ext ⟨⟨a', p⟩, y'⟩ z'
    have h1 : ∑ j, frobeniusLeftAction m (ptCol a) a' j * η j () = if a' = a then 1 else 0 := by
      have h2 := congrFun (congrFun hu a') ()
      rw [Matrix.mul_apply] at h2
      rw [h2]
      rfl
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, unitPairsBeside,
      Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, h1, ite_mul, zero_mul]
  rw [e, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    one_mul]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

section Merge

variable (P : Matrix (W₁ × K) (K × W₁) ℂ) (S : Matrix (W₁ × Pn) (Pn × W₁) ℂ)

/-- The first factor of the successive passage: the reference passes `W₁`, the pairs beside. -/
def succFirst (Pn : Type) [DecidableEq Pn] (P : Matrix (W₁ × K) (K × W₁) ℂ) :
    Matrix (W₁ × (K × Pn)) ((K × W₁) × Pn) ℂ :=
  Matrix.of fun i j => P (i.1, i.2.1) j.1 * (1 : Matrix Pn Pn ℂ) i.2.2 j.2

/-- The second factor of the successive passage: the pairs pass `W₁`, the reference beside. -/
def succSecond (K : Type) [DecidableEq K] (S : Matrix (W₁ × Pn) (Pn × W₁) ℂ) :
    Matrix ((K × W₁) × Pn) ((K × Pn) × W₁) ℂ :=
  Matrix.of fun i j => (1 : Matrix K K ℂ) i.1.1 j.1.1 * S (i.1.2, i.2) (j.1.2, j.2)

/-- **The successive passage is the passage of the reference after the passage of the pairs.** -/
theorem successiveCablePassage_eq_mul :
    successiveCablePassage P S =
      (succFirst Pn P * succSecond K S : Matrix (W₁ × (K × Pn)) ((K × Pn) × W₁) ℂ) := by
  ext ⟨w, a, p⟩ ⟨⟨a', p'⟩, w'⟩
  show (passageBlock P a a' * passageBlock S p p') w w' =
    ∑ j, succFirst Pn P (w, a, p) j * succSecond K S j ((a', p'), w')
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [passageBlock, succFirst, succSecond, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, one_mul]
  rw [Finset.sum_eq_single a' (fun b _ hb => by simp [hb]) (by simp)]
  refine Finset.sum_congr rfl fun w'' _ => ?_
  rw [Finset.sum_eq_single p (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- If `S` is a coisometry then so is `succSecond K S`. -/
theorem succSecond_mul_adjoint (hS : S * Sᴴ = 1) :
    succSecond K S * (succSecond K S)ᴴ = 1 := by
  ext ⟨⟨a, w⟩, p⟩ ⟨⟨a', w'⟩, p'⟩
  have h := congrFun (congrFun hS (w, p)) (w', p')
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [succSecond, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, apply_ite star,
    star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Prod.mk.injEq]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at h
  by_cases ha : a = a'
  · subst ha
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, true_and]
    exact h
  · refine (Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_).trans
      (by simp [ha])
    by_cases hb : a' = b
    · subst hb
      simp [ha]
    · simp [hb]

/-- The column `v` beside the column `N`, the pairs after the word `W₁`. -/
def colBesidePairs (v : Matrix (K × W₁) Z₁ ℂ) (N : Matrix (Pn × Wr) Z₂ ℂ) : Matrix (((K × W₁) × Pn) × Wr) (Z₁ × Z₂) ℂ :=
  Matrix.of fun i j => v i.1.1 j.1 * N (i.1.2, i.2) j.2

/-- The pairs passed back through `W₁`, read on the coordinates of the successive passage. -/
theorem pairsBackIn_eq (v : Matrix (K × W₁) Z₁ ℂ) (N : Matrix (Pn × Wr) Z₂ ℂ) :
    (pairsBackIn S v N).submatrix (Equiv.prodAssoc (K × Pn) W₁ Wr) id =
      ((succSecond K S)ᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ)) * colBesidePairs v N := by
  ext ⟨⟨⟨a, p⟩, w⟩, y⟩ ⟨z₁, z₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [pairsBackIn, colBesidePairs, succSecond, Matrix.submatrix_apply, Equiv.prodAssoc_apply, id,
    Matrix.of_apply, kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, apply_ite star,
    star_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun p' _ => ?_
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  ring

/-- The column `P v` of the passage, beside the column `N`. -/
def passedPairs (v : Matrix (K × W₁) Z₁ ℂ) (N : Matrix (Pn × Wr) Z₂ ℂ) :
    Matrix ((W₁ × (K × Pn)) × Wr) (Z₁ × Z₂) ℂ :=
  Matrix.of fun i j => (P * v) (i.1.1, i.1.2.1) j.1 * N (i.1.2.2, i.2) j.2

/-- The first successor map, tensored with the identity, sends the column pairs beside `v` and `N`
    to the passed pairs. -/
theorem succFirst_mul_colPairs (v : Matrix (K × W₁) Z₁ ℂ) (N : Matrix (Pn × Wr) Z₂ ℂ) :
    (succFirst Pn P ⊗ₖ (1 : Matrix Wr Wr ℂ)) * colBesidePairs v N = passedPairs P v N := by
  ext ⟨⟨w, a, p⟩, y⟩ ⟨z₁, z₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [succFirst, colBesidePairs, passedPairs, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.sum_eq_single p (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  ring

/-- The left multiplications of the passed points on the merged column. -/
def passedLmul (v : Matrix (K × W₁) Z₁ ℂ) (u : Matrix (K × Wr) Z₂ ℂ) : Matrix ((W₁ × K) × Wr) (Z₁ × Z₂) ℂ :=
  Matrix.of fun i j => ∑ a, (P * v) (i.1.1, a) j.1 * lmulCol m u (i.1.2, i.2) (a, j.2)

include laws in
/-- For a merge map whose adjoint intertwines the left Frobenius actions, the adjoint merge applied
    to the passed pairs is computed column by column. -/
theorem mergeAdj_passedPairs {mg : Matrix (K × Pn) K ℂ}
    (hL : ∀ a, mgᴴ * (frobeniusLeftAction m a ⊗ₖ (1 : Matrix Pn Pn ℂ)) = frobeniusLeftAction m a * mgᴴ)
    (v : Matrix (K × W₁) Z₁ ℂ) (N : Matrix (Pn × Wr) Z₂ ℂ) :
    (((1 : Matrix W₁ W₁ ℂ) ⊗ₖ mgᴴ) ⊗ₖ (1 : Matrix Wr Wr ℂ)) * passedPairs P v N =
      passedLmul (m := m) P v ((mgᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ)) * unitPairsBeside η N) := by
  ext ⟨⟨w, r⟩, y⟩ ⟨z₁, z₂⟩
  simp only [passedLmul, Matrix.of_apply, lmulCol_mergeAdj laws hL]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [passedPairs, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, one_mul, Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-- The passed left multiplication of `v` and `u` expands as a sum over the Frobenius product. -/
theorem passedLmul_eq_sum (v : Matrix (K × W₁) Z₁ ℂ) (u : Matrix (K × Wr) Z₂ ℂ) :
    passedLmul (m := m) P v u =
      ∑ b, (((1 : Matrix W₁ W₁ ℂ) ⊗ₖ frobRight m (ptCol b)) * (P * v)) ⊗ₖ ptBlock u b := by
  ext ⟨⟨w, r⟩, y⟩ ⟨z₁, z₂⟩
  simp only [passedLmul, Matrix.of_apply, lmulCol_apply, Matrix.sum_apply, kroneckerMap_apply, ptBlock,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_eq_single w
    (fun w' _ hw => by simp [kroneckerMap_apply, Ne.symm hw]) (by simp)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, frobRight_ptCol_apply]
  ring

/-- The tensor of `v` and `u` over `K` is the passed left multiplication of `v` and `u` conjugated
    by the passage `P`. -/
theorem tensK_eq_passedLmul (v : Matrix (K × W₁) Z₁ ℂ) (u : Matrix (K × Wr) Z₂ ℂ) :
    tensK m P v u = ((Pᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ)) * passedLmul (m := m) P v u).submatrix
      (Equiv.prodAssoc K W₁ Wr).symm id := by
  rw [passedLmul_eq_sum, Matrix.mul_sum]
  unfold tensK
  have hs : ∀ (X : K → Matrix ((K × W₁) × Wr) (Z₁ × Z₂) ℂ),
      (∑ b, X b).submatrix (Equiv.prodAssoc K W₁ Wr).symm id = ∑ b, (X b).submatrix (Equiv.prodAssoc K W₁ Wr).symm id :=
    fun X => by ext; simp [Matrix.sum_apply]
  rw [hs]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  unfold ptRight
  simp only [Matrix.mul_assoc]

/-- A matrix beside the identity of a product of two words, through the reassociations. -/
theorem kron_one_prod_mul {X Y U V Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U]
    [DecidableEq U] [Fintype V] [DecidableEq V] (A : Matrix X Y ℂ) (B : Matrix (Y × (U × V)) Z ℂ) :
    (A ⊗ₖ (1 : Matrix (U × V) (U × V) ℂ)) * B =
      (((A ⊗ₖ (1 : Matrix U U ℂ)) ⊗ₖ (1 : Matrix V V ℂ)) * B.submatrix (Equiv.prodAssoc Y U V) id).submatrix
        (Equiv.prodAssoc X U V).symm id := by
  ext ⟨x, u, w⟩ z
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, Equiv.prodAssoc_symm_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, id, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

include laws in
/-- **Merging the first pair into the reference beside later pairs**: the adjoint of the merge carries the column
`v` beside `N`, the later pairs passed back through `W₁`, to the tensor product over the reference of `v` with the
merged column of the unit beside `N`. -/
theorem mergeAdj_pairsBackIn {mg : Matrix (K × Pn) K ℂ}
    (hnat : successiveCablePassage P S * (mg ⊗ₖ (1 : Matrix W₁ W₁ ℂ)) = ((1 : Matrix W₁ W₁ ℂ) ⊗ₖ mg) * P)
    (hiso : (successiveCablePassage P S)ᴴ * successiveCablePassage P S = 1) (hS : S * Sᴴ = 1)
    (hL : ∀ a, mgᴴ * (frobeniusLeftAction m a ⊗ₖ (1 : Matrix Pn Pn ℂ)) = frobeniusLeftAction m a * mgᴴ)
    (v : Matrix (K × W₁) Z₁ ℂ) (N : Matrix (Pn × Wr) Z₂ ℂ) :
    (mgᴴ ⊗ₖ (1 : Matrix (W₁ × Wr) (W₁ × Wr) ℂ)) * pairsBackIn S v N =
      tensK m P v ((mgᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ)) * unitPairsBeside η N) := by
  have hmg : mgᴴ ⊗ₖ (1 : Matrix W₁ W₁ ℂ) =
      Pᴴ * ((1 : Matrix W₁ W₁ ℂ) ⊗ₖ mgᴴ) * successiveCablePassage P S := by
    have h := congrArg conjTranspose hnat
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
      conjTranspose_one] at h
    calc mgᴴ ⊗ₖ (1 : Matrix W₁ W₁ ℂ)
        = (mgᴴ ⊗ₖ (1 : Matrix W₁ W₁ ℂ)) * ((successiveCablePassage P S)ᴴ * successiveCablePassage P S) := by
          rw [hiso, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h]
  rw [tensK_eq_passedLmul, ← mergeAdj_passedPairs laws P hL v N, ← succFirst_mul_colPairs, kron_one_prod_mul,
    pairsBackIn_eq, hmg, successiveCablePassage_eq_mul]
  congr 1
  have hB : (succSecond K S ⊗ₖ (1 : Matrix Wr Wr ℂ)) * ((succSecond K S)ᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, succSecond_mul_adjoint S hS, Matrix.mul_one, Matrix.one_kronecker_one]
  have mk : ∀ {A B C : Type} [Fintype B] (X : Matrix A B ℂ) (Y : Matrix B C ℂ),
      (X * Y) ⊗ₖ (1 : Matrix Wr Wr ℂ) = (X ⊗ₖ (1 : Matrix Wr Wr ℂ)) * (Y ⊗ₖ (1 : Matrix Wr Wr ℂ)) := by
    intros
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [mk, mk, mk]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (succSecond K S ⊗ₖ (1 : Matrix Wr Wr ℂ)), hB, Matrix.one_mul]

end Merge

end SymPlGH.Evaluation.Odd.Fine
