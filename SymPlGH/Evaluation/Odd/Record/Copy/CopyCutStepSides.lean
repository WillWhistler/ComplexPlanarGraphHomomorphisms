module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutRegroupCancel
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutConsSide
public import SymPlGH.Evaluation.Odd.Record.CodePartNatural

/-!
# The two sides of the step at the first code on the coordinates of the first code (Lemmas 15.17 and 13.19)

Lemma 15.17 (the merges made one pair at a time; the later pairs cross the first code),
Lemma 13.19.

* `consSide_vector` (function algebra): the side of the cut at `t :: ts` from the side at `ts` (`consSide_algebra`)
  is the step merge of the first pair after the relative passage of `t` after one vector on the coordinates of `t`
  (the code crossing the old frame, then the merge of the later pairs after the later passage);
* `regroup_natural_apply` (matrix algebra): the later pairs passing back through the pair and the cell word of the
  first code are, on the coordinates of the code, the pairs passing back through the code (the coordinates of the
  code natural, `hbox`);
* `laterCodes_apply` (matrix algebra): the merge after the later passage moved past the cell word of the first code,
  on the coordinates of the codes, entrywise: the merge, the later pairs passing back through the cell word of the
  first code, the coordinates of the first code beside the later passage on the coordinates of the later codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Vector

variable {K Pt Pn Ht X Wr Wd Xc : Type} [Fintype K] [Fintype Pt] [Fintype Pn] [Fintype Ht] [Fintype X]
  [Fintype Wr] [DecidableEq Wr]

/-- **The side of the cut at `t :: ts` through one vector on the coordinates of `t`** (function algebra): the
output of `consSide_algebra`, the relative passage of `t` keeping the later words, is the step merge of the first
pair after the relative passage `F` of `t` after the vector of the code crossing the old frame (`Pk`, `Bk`) after the
merge of the later pairs after the later passage `C0`. -/
theorem consSide_vector (s1 : K × Pt → K → ℂ) (F : Pt → Ht → X → ℂ) (Pk : K × Ht → Ht × K → ℂ)
    (Bk : Ht × K → K × Ht → ℂ) (m0 : K × Pn → K → ℂ) (C0 : Pn × (X × Wr) → Wd × Xc → ℂ) (a b : K) (h : Ht)
    (wr : Wr) (ω : Wd) (x' : Xc) :
    ∑ a₁ : K, ∑ y : X × Wr, ∑ U : Pt, ∑ h' : Ht, ∑ a₂ : K, ∑ b' : K, ∑ h'' : Ht,
        star (s1 (a₁, U) a) * (if wr = y.2 then F U h' y.1 else 0) * Pk (a₁, h') (h'', a₂) * Bk (h'', b') (b, h) *
          ∑ g : Pn, star (m0 (b', g) a₂) * C0 (g, y) (ω, x') =
      ∑ a₁ : K, ∑ U : Pt, star (s1 (a₁, U) a) * ∑ h' : Ht, ∑ x₁ : X, F U h' x₁ *
        ∑ a₂ : K, ∑ b' : K, ∑ h'' : Ht, Pk (a₁, h') (h'', a₂) * Bk (h'', b') (b, h) *
          ∑ g : Pn, star (m0 (b', g) a₂) * C0 (g, (x₁, wr)) (ω, x') := by
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Fintype.sum_prod_type]
  have e1 : ∀ x₁ : X, ∑ wr₁ : Wr, ∑ U : Pt, ∑ h' : Ht, ∑ a₂ : K, ∑ b' : K, ∑ h'' : Ht,
      star (s1 (a₁, U) a) * (if wr = (x₁, wr₁).2 then F U h' (x₁, wr₁).1 else 0) * Pk (a₁, h') (h'', a₂) *
        Bk (h'', b') (b, h) * ∑ g : Pn, star (m0 (b', g) a₂) * C0 (g, (x₁, wr₁)) (ω, x') =
      ∑ U : Pt, ∑ h' : Ht, star (s1 (a₁, U) a) * (F U h' x₁ *
        ∑ a₂ : K, ∑ b' : K, ∑ h'' : Ht, Pk (a₁, h') (h'', a₂) * Bk (h'', b') (b, h) *
          ∑ g : Pn, star (m0 (b', g) a₂) * C0 (g, (x₁, wr)) (ω, x')) := by
    intro x₁
    rw [Finset.sum_eq_single wr (fun v _ hv => Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun h' _ =>
      Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun h'' _ => by
        simp [Ne.symm hv]) (by simp)]
    refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun h' _ => ?_
    simp only [ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun h'' _ => ?_
    ring
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.mul_sum]

end Vector

section Regroup

variable {P Zr ZT Wt X Wr Ht : Type} [Fintype P] [DecidableEq P] [Fintype Zr] [DecidableEq Zr] [Fintype ZT]
  [DecidableEq ZT] [Fintype Wt] [DecidableEq Wt] [Fintype X] [DecidableEq X] [Fintype Wr] [DecidableEq Wr]
  [Fintype Ht] [DecidableEq Ht]

/-- **The coordinates of the first code natural for the later pairs** (matrix algebra): the later pairs passing back
through the pair and the cell word of the code, on its coordinates, are the pairs passing back through the code. -/
theorem regroup_natural_apply (c : P × Zr ≃ ZT) (T : Matrix (P × Zr) (Zr × P) ℂ) (Sp : Matrix (Wt × Zr) (Zr × Wt) ℂ)
    (Λ : Matrix (P × Wt) Ht ℂ) (ζ : Matrix (Ht × Zr) (Zr × Ht) ℂ)
    (hbox : ∀ g G : Zr, (passageBlock (successiveCarrierPassage T Sp) g G)ᴴ * Λ =
      Λ * (passageBlock ζ g G)ᴴ)
    (G : Zr) (U : P) (r : X × (Wt × Wr)) (h : Ht) (g : Zr) (y : X × Wr) :
    ∑ f : ZT, star (T (c.symm f) (G, U)) * ((if r.1 = y.1 ∧ r.2.2 = y.2 then 1 else 0) *
        ∑ w₂ : Wt, star (Sp (w₂, g) ((c.symm f).2, r.2.1)) * Λ ((c.symm f).1, w₂) h) =
      ∑ h' : Ht, (if r.2.2 = y.2 then (if r.1 = y.1 then Λ (U, r.2.1) h' else 0) else 0) *
        star (ζ (h, g) (G, h')) := by
  have e := congrFun (congrFun (hbox g G) (U, r.2.1)) h
  simp only [Matrix.mul_apply, conjTranspose_apply, passageBlock, successiveCarrierPassage_apply,
    Fintype.sum_prod_type, star_sum, star_mul'] at e
  rw [← c.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  by_cases h1 : r.1 = y.1 ∧ r.2.2 = y.2
  · simp only [h1, and_self, ite_true, one_mul]
    refine Eq.trans ?_ (e.trans ?_)
    · refine Finset.sum_congr rfl fun f₀ _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun F _ => ?_
      ring
    · refine Finset.sum_congr rfl fun h' _ => ?_
      ring
  · have h2 : ¬ (r.2.2 = y.2 ∧ r.1 = y.1) := fun h => h1 ⟨h.2, h.1⟩
    simp only [h1, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun h' _ => ?_).symm
    by_cases h3 : r.2.2 = y.2
    · have h4 : ¬ r.1 = y.1 := fun h => h2 ⟨h3, h⟩
      simp [h3, h4]
    · simp [h3]

end Regroup

section Later

variable {K P Zr ZT Wt X Wr Ht Hw : Type} [Fintype K] [DecidableEq K] [Fintype P] [DecidableEq P] [Fintype Zr]
  [DecidableEq Zr] [Fintype ZT] [DecidableEq ZT] [Fintype Wt] [DecidableEq Wt] [Fintype X] [DecidableEq X]
  [Fintype Wr] [DecidableEq Wr] [Fintype Ht] [DecidableEq Ht] [Fintype Hw] [DecidableEq Hw]

/-- **The merge after the later passage moved past the cell word of the first code, on the coordinates of the codes,
entrywise** (matrix algebra): the later pairs passing back through the cell word of the first code, the coordinates
of the first code, the later passage on the coordinates of the later codes. -/
theorem laterCodes_apply (c : P × Zr ≃ ZT) (m : Matrix (K × ZT) K ℂ) (Sp : Matrix (Wt × Zr) (Zr × Wt) ℂ)
    (hSp : Sp * Spᴴ = 1) (Rel : Matrix ((Zr × X) × Wr) ((Zr × Wr) × X) ℂ) (Λ : Matrix (P × Wt) Ht ℂ)
    (L : Matrix (Zr × Wr) Hw ℂ) (a : K) (w : Wt) (xx : X) (wr : Wr) (b : K) (h : Ht) (ω : Hw) (x' : X) :
    ((mᴴ ⊗ₖ (1 : Matrix (Wt × (X × Wr)) (Wt × (X × Wr)) ℂ)) *
      (((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ ltensorMat Sp
          (Rel.submatrix (Equiv.prodAssoc Zr X Wr).symm (Equiv.prodAssoc Zr Wr X).symm))).submatrix
          (fun r : (K × ZT) × (Wt × (X × Wr)) => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2))))
          (fun r : (K × ZT) × (Wt × (Wr × X)) => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2)))) *
        ((((1 : Matrix K K ℂ) ⊗ₖ (regroupStepGen (Wr := Wr) c Sp * (Λ ⊗ₖ L))).submatrix
            (Equiv.prodAssoc _ _ _) id ⊗ₖ (1 : Matrix X X ℂ)).submatrix
          (fun r : (K × ZT) × (Wt × (Wr × X)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id)))
      (a, (w, (xx, wr))) ((b, (h, ω)), x') =
      ∑ f : ZT, star (m (b, f) a) * ∑ g : Zr, ∑ y : X × Wr,
        ((if xx = y.1 ∧ wr = y.2 then 1 else 0) *
          ∑ w₂ : Wt, star (Sp (w₂, g) ((c.symm f).2, w)) * Λ ((c.symm f).1, w₂) h) *
        (Rel * (L ⊗ₖ (1 : Matrix X X ℂ))) ((g, y.1), y.2) (ω, x') := by
  set A := passInMat Sp (X × Wr) with hA
  set B := (1 : Matrix Wt Wt ℂ) ⊗ₖ Rel.submatrix (Equiv.prodAssoc Zr X Wr).symm (Equiv.prodAssoc Zr Wr X).symm
    with hB
  set Cm := passInMat Sp (Wr × X) with hCm
  have hlt : (1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ ltensorMat Sp
      (Rel.submatrix (Equiv.prodAssoc Zr X Wr).symm (Equiv.prodAssoc Zr Wr X).symm)) =
      ((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ Aᴴ)) * ((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ B)) *
        ((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ Cm)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.one_mul]
    rfl
  have hreg := passIn_regroup_codes (T := K) (X := X) (Wr := Wr) c Sp hSp (Λ ⊗ₖ L)
  set G2 := (((1 : Matrix K K ℂ) ⊗ₖ (Λ ⊗ₖ L)) ⊗ₖ (1 : Matrix X X ℂ)).submatrix
    (fun r : K × (P × (Wt × (Zr × (Wr × X)))) => ((r.1, ((r.2.1, r.2.2.1), (r.2.2.2.1, r.2.2.2.2.1))),
      r.2.2.2.2.2)) id with hG2
  have E1 : ∀ (k : K) (p : P) (w₁ : Wt) (z : Zr) (x₁ : X) (wr₁ : Wr),
      (((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ B)) * G2) (k, (p, (w₁, (z, (x₁, wr₁))))) ((b, (h, ω)), x') =
        (if k = b then 1 else 0) * (Λ (p, w₁) h * (Rel * (L ⊗ₖ (1 : Matrix X X ℂ))) ((z, x₁), wr₁) (ω, x')) := by
    intro k p w₁ z x₁ wr₁
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply, id, hG2, hB,
      Equiv.prodAssoc_symm_apply]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      mul_ite, mul_zero, mul_one, Finset.sum_ite_eq']
    by_cases hk : k = b
    · subst hk
      simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    · simp [hk]
  have E2 : ∀ (M : Matrix (K × (P × (Wt × (Zr × (X × Wr))))) ((K × (Ht × Hw)) × X) ℂ) (k : K) (f : ZT),
      (((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ Aᴴ)).submatrix
          (fun r : (K × ZT) × (Wt × (X × Wr)) => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2)))) id * M)
        ((k, f), (w, (xx, wr))) ((b, (h, ω)), x') =
        ∑ w₁ : Wt, ∑ z : Zr, star (Sp (w₁, z) ((c.symm f).2, w)) *
          M (k, ((c.symm f).1, (w₁, (z, (xx, wr))))) ((b, (h, ω)), x') := by
    intro M k f
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply, id, conjTranspose_apply, hA,
      passInMat, Matrix.of_apply]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', star_mul', Prod.mk.injEq, ite_and]
    have hs : ∀ (q : Prop) [Decidable q] (u : ℂ), star (if q then u else 0) = if q then star u else 0 := by
      intro q _ u
      split_ifs <;> simp
    simp [hs, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]
  have hreg := passIn_regroup_codes (T := K) (X := X) (Wr := Wr) c Sp hSp (Λ ⊗ₖ L)
  rw [hlt, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_mul _ _ _ id _
    Function.bijective_id, Matrix.submatrix_id_id, Matrix.mul_assoc, Matrix.mul_assoc, hreg, ← hG2,
    Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  have e3 : ∀ (x : K) (y : ZT), ∑ q : Wt × (X × Wr), (mᴴ ⊗ₖ (1 : Matrix (Wt × (X × Wr)) (Wt × (X × Wr)) ℂ))
      (a, (w, (xx, wr))) ((x, y), q) *
      (((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ Aᴴ)).submatrix
          (fun r : (K × ZT) × (Wt × (X × Wr)) => (r.1.1, ((c.symm r.1.2).1, ((c.symm r.1.2).2, r.2)))) id *
        (((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ B)) * G2)) ((x, y), q) ((b, (h, ω)), x') =
      star (m (x, y) a) * ((if x = b then 1 else 0) * ∑ z : Zr, ∑ w₁ : Wt, star (Sp (w₁, z) ((c.symm y).2, w)) *
        (Λ ((c.symm y).1, w₁) h * (Rel * (L ⊗ₖ (1 : Matrix X X ℂ))) ((z, xx), wr) (ω, x'))) := by
    intro x y
    rw [Finset.sum_eq_single (w, (xx, wr)) (fun q _ hq => by
      simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hq]) (by simp)]
    simp only [kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, ite_true, mul_one, E2, E1]
    congr 1
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    ring
  simp only [e3]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx])
      (by simp)]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [ite_true, one_mul]
  refine congrArg (HMul.hMul _) ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single xx (fun v _ hv => Finset.sum_eq_zero fun u _ => by
    simp [Ne.symm hv]) (by simp), Finset.sum_eq_single wr (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
  simp only [and_self, ite_true, one_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  ring

end Later

end SymPlGH.Evaluation.Odd.Record
