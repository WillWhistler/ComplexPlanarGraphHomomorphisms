module

public import SymPlGH.Evaluation.Odd.Codes.StepOneRight
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRealize
public import SymPlGH.Evaluation.Odd.Structure.OuterMergeZero
public import SymPlGH.Evaluation.Odd.Fine.ConjLeftLin

/-!
# The merges are left linear (Lemmas 15.17 and 13.19)

Section 15 (the old slot maps into the copies by a unital algebra map; the merges one pair
at a time), Lemma 13.19.

* `stepCoord_adjoint_leftMul`: the step merge of the first of `p + 1` pairs is left linear, the later pairs
  spectators;
* `mergeCoordOn_adjoint_leftMul`, `mergeCoordOn_leftMul`: **the merges of `p` pairs are left linear beside the pairs**,
  `(A ⊗ 1) m_c = m_c A` for `A` in the reference;
* `mergedMap_leftMul`: the merged copies of a left-linear map commute with the left multiplications beside the pairs;
* `presentProj_leftMul`: **the realized projection of the merged copies of a left-linear map, conjugated by the
  passage of the frame with pairs through a word, commutes with the left multiplications of the old frame**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- **The step merge of the first of `p + 1` pairs is left linear**, the later pairs spectators. -/
theorem stepCoord_adjoint_leftMul (p : ℕ) (x : PositionPair F O) {A : Matrix (Fin O.k) (Fin O.k) ℂ}
    (hA : A ∈ O.res.refAlg) :
    (stepCoord F O p x)ᴴ * (A ⊗ₖ (1 : Matrix (Fin (p + 1) → F.X false × F.X true)
      (Fin (p + 1) → F.X false × F.X true) ℂ)) =
      (A ⊗ₖ (1 : Matrix (Fin p → F.X false × F.X true) (Fin p → F.X false × F.X true) ℂ)) * (stepCoord F O p x)ᴴ := by
  have h := stepOne_adjoint_leftMul F O x hA
  have e : ∀ b a q, ∑ a', star (stepOne F O x (a', q) b) * A a' a = ∑ b', A b b' * star (stepOne F O x (a, q) b') := by
    intro b a q
    have h' := congrFun (congrFun h b) (a, q)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
    exact h'
  ext ⟨b, g⟩ ⟨a, f⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
    stepCoord_apply_spectators, star_mul', apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hg : Fin.tail f = g
  · simp only [hg, ite_true, mul_one]
    exact e b a (f 0)
  · simp [hg]

/-- **The adjoints of the merges are left linear**: `m_cᴴ (A ⊗ 1) = A m_cᴴ` for `A` in the reference. -/
theorem mergeCoordOn_adjoint_leftMul (p : ℕ) (c : Fin p → PositionPair F O) {A : Matrix (Fin O.k) (Fin O.k) ℂ}
    (hA : A ∈ O.res.refAlg) :
    (mergeCoordOn F O p c)ᴴ *
        (A ⊗ₖ (1 : Matrix (Fin p → F.X false × F.X true) (Fin p → F.X false × F.X true) ℂ)) =
      A * (mergeCoordOn F O p c)ᴴ := by
  induction p with
  | zero =>
    ext b ⟨a, f⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      mergeCoordOn_zero_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Subsingleton.elim _ f]
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
    simp
  | succ p ih =>
    rw [mergeCoordOn_succ, conjTranspose_mul, Matrix.mul_assoc, stepCoord_adjoint_leftMul F O p (c 0) hA,
      ← Matrix.mul_assoc, ih (fun j => c j.succ), Matrix.mul_assoc]

/-- **The merges are left linear beside the pairs**: `(A ⊗ 1) m_c = m_c A` for `A` in the reference. -/
theorem mergeCoordOn_leftMul (p : ℕ) (c : Fin p → PositionPair F O) {A : Matrix (Fin O.k) (Fin O.k) ℂ}
    (hA : A ∈ O.res.refAlg) :
    (A ⊗ₖ (1 : Matrix (Fin p → F.X false × F.X true) (Fin p → F.X false × F.X true) ℂ)) * mergeCoordOn F O p c =
      mergeCoordOn F O p c * A := by
  have h := congrArg conjTranspose (mergeCoordOn_adjoint_leftMul F O p c (star_mem hA))
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    star_eq_conjTranspose] at h
  exact h

/-- **The merged copies of a map commuting with the left multiplications commute with them beside the pairs.** -/
theorem mergedMap_leftMul (p : ℕ) {Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    (f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ) {A : Matrix (Fin O.k) (Fin O.k) ℂ} (hA : A ∈ O.res.refAlg)
    (hf : f * (A ⊗ₖ (1 : Matrix Y Y ℂ)) = (A ⊗ₖ (1 : Matrix Z Z ℂ)) * f) :
    mergedMap (mergeCoordOn F O p) f *
        ((A ⊗ₖ (1 : Matrix (Fin p → F.X false × F.X true) (Fin p → F.X false × F.X true) ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) =
      ((A ⊗ₖ (1 : Matrix (Fin p → F.X false × F.X true) (Fin p → F.X false × F.X true) ℂ)) ⊗ₖ
        (1 : Matrix Z Z ℂ)) * mergedMap (mergeCoordOn F O p) f := by
  unfold mergedMap
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have k1 : ∀ {I J K L : Type} [Fintype J] [Fintype L] [DecidableEq L] (P : Matrix I J ℂ) (Q : Matrix J K ℂ),
      (P * Q) ⊗ₖ (1 : Matrix L L ℂ) = (P ⊗ₖ (1 : Matrix L L ℂ)) * (Q ⊗ₖ (1 : Matrix L L ℂ)) := by
    intro I J K L _ _ _ P Q
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc, ← k1,
    mergeCoordOn_adjoint_leftMul F O p c hA, k1, ← Matrix.mul_assoc, Matrix.mul_assoc _ f, hf, ← Matrix.mul_assoc,
    ← k1, ← mergeCoordOn_leftMul F O p c hA, k1]
  simp only [Matrix.mul_assoc]

set_option synthInstance.maxSize 512 in
/-- **The realized projection of the merged copies of a left-linear map commutes with the left multiplications**: the
merged copies beside a word `W`, conjugated by the successive passage `Π′` of the old frame and the pairs through `W`
(`K = Π′ ⊗ 1`), commute with `L_a ⊗ 1`. -/
theorem presentProj_leftMul (p : ℕ) {W Xc : Type} [Fintype W] [DecidableEq W] [Fintype Xc] [DecidableEq Xc]
    (Pw : Matrix (W × Fin O.k) (Fin O.k × W) ℂ)
    (Sp : Matrix (W × (Fin p → F.X false × F.X true)) ((Fin p → F.X false × F.X true) × W) ℂ)
    (passMul : ∀ y' v x y'' y, ∑ t, Pw (y', v) (t, y) * F.compMulOf O.sort O.res.ι t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, Pw (y₁, s) (y'', y) * Pw (y', t) (x, y₁) * F.compMulOf O.sort O.res.ι v (t, s))
    (K : Matrix (W × ((Fin O.k × (Fin p → F.X false × F.X true)) × Xc))
      (((Fin O.k × (Fin p → F.X false × F.X true)) × W) × Xc) ℂ)
    (hK : K = (successiveCablePassage Pw Sp ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix
      (Equiv.prodAssoc W (Fin O.k × (Fin p → F.X false × F.X true)) Xc).symm id)
    (hK₁ : K * Kᴴ = 1) (hK₂ : Kᴴ * K = 1) (f : Matrix (Fin O.k × Xc) (Fin O.k × Xc) ℂ)
    (hf : LeftLin (F.compMulOf O.sort O.res.ι) f) (a : Matrix (Fin O.k) Unit ℂ) :
    Kᴴ * ((1 : Matrix W W ℂ) ⊗ₖ mergedMap (mergeCoordOn F O p) f) * K *
        (((frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ
          (1 : Matrix (Fin p → F.X false × F.X true) (Fin p → F.X false × F.X true) ℂ)) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
            (1 : Matrix Xc Xc ℂ)) =
      (((frobeniusLeftAction (F.compMulOf O.sort O.res.ι) a ⊗ₖ
          (1 : Matrix (Fin p → F.X false × F.X true) (Fin p → F.X false × F.X true) ℂ)) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
            (1 : Matrix Xc Xc ℂ)) *
        (Kᴴ * ((1 : Matrix W W ℂ) ⊗ₖ mergedMap (mergeCoordOn F O p) f) * K) :=
  conj_successive_leftLin O.res.specialDaggerFrobenius Pw Sp passMul K hK hK₁ hK₂ _
    (fun a => mergedMap_leftMul F O p f
      (frobeniusLeftAction_intertwines (F.compMulOf O.sort O.res.ι) a O.res.specialDaggerFrobenius.assoc) (hf a)) a
