module

public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Odd.Fine.ColInduce
public import SymPlGH.Evaluation.Odd.Fine.FrobeniusCompress
public import SymPlGH.Core.SuccessiveCarrierPassage

/-!
# Right actions on openings: merges, natural maps and juxtapositions (Lemma 13.19)

Lemma 13.19 (`F(Y) = K_a ⊗ Y` with left multiplication and right action
`r_Y = (m_a ⊗ I)(I ⊗ c_Y^{-1})`; opened points: the merges `β_i = m (I ⊗ γ_i)` intertwine both actions),
Lemma 15.17 (the old slot maps into the copies by the relative unit).

The reference is a special dagger Frobenius product `m` on `X`; a carrier `Y` is passed by `c : K ⊗ Y → Y ⊗ K`, and
`openedRight c T = cᴴ (1 ⊗ R_(T η)) c` is the right action on the opening `K ⊗ Y`.

* `merge_openedRight_of_pass`: **a merge `m (1 ⊗ e)` whose map `e : Y → K` passes the reference through `c`
  (`m (e ⊗ 1) = m (1 ⊗ e) cᴴ`) carries the right action on `K ⊗ Y` to right multiplication**;
* `openedRight_leftLin`: the right action on an opening commutes with the left multiplications;
* `openedRight_successive_apply`: the right action on the opening of a juxtaposition, entrywise: the right action on
  the second opening conjugated by the passage through the first;
* `kron_openedRight_successive`: **a map `K ⊗ Y₁ → K` carrying the right action to right multiplication carries,
  beside `Y₂`, the right action on `K ⊗ Y₁ ⊗ Y₂` to the right action on `K ⊗ Y₂`**;
* `kron_openedRight_of_blocks`: a natural map of carriers carries the right actions;
* `merge_kappa_openedRight`, `kappa_comm_frobRight`: hence a merge beside a natural map into a juxtaposition carries
  the right actions, and conjugated by the passages it commutes with the right multiplications.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)

section Merge

variable {Y : Type} [Fintype Y] [DecidableEq Y]

include laws in
/-- **A merge whose map passes the reference carries the right action to right multiplication** (Lemma 13.19,
opened points): from `m (e ⊗ 1) = m (1 ⊗ e) cᴴ` and `cᴴ c = 1`, `m (1 ⊗ e) (openedRight c T) = R_(T η) m (1 ⊗ e)`. -/
theorem merge_openedRight_of_pass (c : Matrix (Y × X) (X × Y) ℂ) (cu : cᴴ * c = 1) (e : Matrix X Y ℂ)
    (hpass : m * (e ⊗ₖ (1 : Matrix X X ℂ)) = m * ((1 : Matrix X X ℂ) ⊗ₖ e) * cᴴ) (T : Matrix X X ℂ) :
    m * ((1 : Matrix X X ℂ) ⊗ₖ e) * openedRight m η c T = frobRight m (T * η) * (m * ((1 : Matrix X X ℂ) ⊗ₖ e)) := by
  set Rt := frobRight m (T * η)
  have sw : (e ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ Rt) =
      ((1 : Matrix X X ℂ) ⊗ₖ Rt) * (e ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  unfold openedRight
  calc m * ((1 : Matrix X X ℂ) ⊗ₖ e) * (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Rt) * c)
      = m * ((1 : Matrix X X ℂ) ⊗ₖ e) * cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Rt) * c := by
        simp only [Matrix.mul_assoc]
    _ = m * ((1 : Matrix X X ℂ) ⊗ₖ Rt) * (e ⊗ₖ (1 : Matrix X X ℂ)) * c := by
        rw [← hpass, Matrix.mul_assoc m (e ⊗ₖ _), sw]; simp only [Matrix.mul_assoc]
    _ = Rt * (m * (e ⊗ₖ (1 : Matrix X X ℂ)) * c) := by
        rw [mul_one_kron_frobRight laws.assoc]; simp only [Matrix.mul_assoc]; rfl
    _ = Rt * (m * ((1 : Matrix X X ℂ) ⊗ₖ e)) := by
        rw [hpass, Matrix.mul_assoc _ cᴴ c, cu, Matrix.mul_one]

include laws in
/-- **The right action on an opening commutes with the left multiplications**, for a unitary passage natural for the
product. -/
theorem openedRight_leftLin (c : Matrix (Y × X) (X × Y) ℂ) (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    (T : Matrix X X ℂ) : LeftLin m (openedRight m η c T) := by
  intro a
  rw [openedRight_eq_rightActM cu cu' passMul]
  exact (kron_comm_rightActM laws (frobeniusLeftAction_intertwines m a laws.assoc) _ cᴴ).symm

end Merge

section Successive

variable {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- Five finite sums, the last two moved to the front. -/
theorem sum_five_perm {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A → B → C → D → E → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ d, ∑ a, ∑ b, ∑ c, f a b c d e := by
  have e1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e =
      ∑ q : A × B × C × D × E, f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have e2 : ∑ e, ∑ d, ∑ a, ∑ b, ∑ c, f a b c d e =
      ∑ q : E × D × A × B × C, f q.2.2.1 q.2.2.2.1 q.2.2.2.2 q.2.1 q.1 := by
    simp only [Fintype.sum_prod_type]
  rw [e1, e2]
  exact Fintype.sum_equiv
    { toFun := fun q => (q.2.2.2.2, q.2.2.2.1, q.1, q.2.1, q.2.2.1)
      invFun := fun q => (q.2.2.1, q.2.2.2.1, q.2.2.2.2, q.2.1, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

/-- The right action on an opening, entrywise. -/
theorem openedRight_apply' {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Y × X) (X × Y) ℂ) (T : Matrix X X ℂ)
    (p q : X × Y) :
    openedRight m η c T p q =
      ∑ z : Y, ∑ u : X, ∑ u' : X, star (c (z, u) p) * frobRight m (T * η) u u' * c (z, u') q := by
  simp only [openedRight, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single z (fun b _ hb => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_comm]

/-- **The right action on the opening of a juxtaposition**, entrywise: the right action on the opening of the second
carrier, conjugated by the passage through the first. -/
theorem openedRight_successive_apply (c₁ : Matrix (Y₁ × X) (X × Y₁) ℂ) (c₂ : Matrix (Y₂ × X) (X × Y₂) ℂ)
    (T : Matrix X X ℂ) (t : X) (y₁ : Y₁) (y₂ : Y₂) (t' : X) (y₁' : Y₁) (y₂' : Y₂) :
    openedRight m η (successiveCarrierPassage c₁ c₂) T (t, (y₁, y₂)) (t', (y₁', y₂')) =
      ∑ z : Y₁, ∑ w : X, ∑ w' : X, star (c₁ (z, w) (t, y₁)) * openedRight m η c₂ T (w, y₂) (w', y₂') *
        c₁ (z, w') (t', y₁') := by
  have hs : ∀ (zz : Y₁ × Y₂) (u u' : X) (yy : Y₁ × Y₂),
      successiveCarrierPassage c₁ c₂ (zz, u) (u', yy) = ∑ w : X, c₁ (zz.1, w) (u', yy.1) * c₂ (zz.2, u) (w, yy.2) := by
    intro zz u u' yy
    simp only [successiveCarrierPassage, successiveCablePassage, passageBlock, conjTranspose_apply, Matrix.mul_apply,
      star_sum, star_mul', star_star]
  rw [openedRight_apply', Fintype.sum_prod_type]
  simp only [openedRight_apply', hs, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  -- canonical order: z₁ w w' z₂ u u'
  calc _ = ∑ z₁ : Y₁, ∑ w : X, ∑ w' : X, ∑ z₂ : Y₂, ∑ u : X, ∑ u' : X,
        star (c₁ (z₁, w) (t, y₁)) * star (c₂ (z₂, u) (w, y₂)) * frobRight m (T * η) u u' *
          (c₁ (z₁, w') (t', y₁') * c₂ (z₂, u') (w', y₂')) := by
        exact Finset.sum_congr rfl fun z₁ _ => sum_five_perm _
    _ = _ := by
        refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ =>
          Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by ring

include laws in
/-- **A map carrying the right action to right multiplication carries it beside a second carrier** (Lemma 13.19, the
balanced product `F(Y₁ Y₂) = F(Y₁) ⊗_K F(Y₂)`): if `f : K ⊗ Y₁ → K` satisfies `f (openedRight c₁ T) = R_(T η) f` for
every `T`, and the right actions on the opening of `Y₂` commute with the left multiplications, then
`(f ⊗ 1) (openedRight (c₁ c₂) T) = (openedRight c₂ T) (f ⊗ 1)`. -/
theorem kron_openedRight_successive (c₁ : Matrix (Y₁ × X) (X × Y₁) ℂ) (c₂ : Matrix (Y₂ × X) (X × Y₂) ℂ)
    (f : Matrix X (X × Y₁) ℂ) (hf : ∀ T : Matrix X X ℂ, f * openedRight m η c₁ T = frobRight m (T * η) * f)
    (h₂ : ∀ T : Matrix X X ℂ, LeftLin m (openedRight m η c₂ T)) (T : Matrix X X ℂ) :
    (f ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix id (Equiv.prodAssoc X Y₁ Y₂).symm *
        openedRight m η (successiveCarrierPassage c₁ c₂) T =
      openedRight m η c₂ T * (f ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix id (Equiv.prodAssoc X Y₁ Y₂).symm := by
  ext ⟨v, y₂⟩ ⟨t', y₁', y₂'⟩
  set B : Matrix X X ℂ := blockAt (openedRight m η c₂ T) y₂ y₂' with hBdef
  have hB : frobRight m (B * η) = B := (eq_frobRight_of_comm laws B (blockAt_comm (h₂ T) y₂ y₂')).symm
  have hblock : ∀ t y₁, openedRight m η (successiveCarrierPassage c₁ c₂) T (t, (y₁, y₂)) (t', (y₁', y₂')) =
      openedRight m η c₁ B (t, y₁) (t', y₁') := by
    intro t y₁
    rw [openedRight_successive_apply, openedRight_apply', hB]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    rfl
  have hfB := congrFun (congrFun (hf B) v) (t', y₁')
  rw [hB] at hfB
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at hfB
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [hblock]
  rw [hfB]
  rfl

section Hom

variable {H Q : Type} [Fintype H] [DecidableEq H] [Fintype Q] [DecidableEq Q]

/-- **A natural map of carriers carries the right actions on the openings**: from the block intertwining of the
passages and their unitarity. -/
theorem kron_openedRight_of_blocks (cH : Matrix (H × X) (X × H) ℂ) (cQ : Matrix (Q × X) (X × Q) ℂ)
    (lam : Matrix Q H ℂ) (hlam : ∀ l' l, passageBlock cQ l' l * lam = lam * passageBlock cH l' l)
    (huH : cH * cHᴴ = 1) (huQ : cQᴴ * cQ = 1) (T : Matrix X X ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ lam) * openedRight m η cH T = openedRight m η cQ T * ((1 : Matrix X X ℂ) ⊗ₖ lam) := by
  have hnat : cQ * ((1 : Matrix X X ℂ) ⊗ₖ lam) = (lam ⊗ₖ (1 : Matrix X X ℂ)) * cH := by
    ext ⟨q, l'⟩ ⟨l, h⟩
    have e := congrFun (congrFun (hlam l' l) q) h
    simp only [passageBlock, Matrix.mul_apply] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single l (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
    simp only [ite_true]
    exact e
  have hadj : cQᴴ * (lam ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ lam) * cHᴴ := by
    calc cQᴴ * (lam ⊗ₖ (1 : Matrix X X ℂ)) = cQᴴ * (lam ⊗ₖ (1 : Matrix X X ℂ)) * (cH * cHᴴ) := by
          rw [huH, Matrix.mul_one]
      _ = cQᴴ * (cQ * ((1 : Matrix X X ℂ) ⊗ₖ lam)) * cHᴴ := by
          rw [hnat]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, huQ, Matrix.one_mul]
  have sw : (lam ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ frobRight m (T * η)) =
      ((1 : Matrix Q Q ℂ) ⊗ₖ frobRight m (T * η)) * (lam ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  unfold openedRight
  calc ((1 : Matrix X X ℂ) ⊗ₖ lam) * (cHᴴ * ((1 : Matrix H H ℂ) ⊗ₖ frobRight m (T * η)) * cH)
      = (((1 : Matrix X X ℂ) ⊗ₖ lam) * cHᴴ) * ((1 : Matrix H H ℂ) ⊗ₖ frobRight m (T * η)) * cH := by
        simp only [Matrix.mul_assoc]
    _ = cQᴴ * ((lam ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ frobRight m (T * η))) * cH := by
        rw [← hadj]; simp only [Matrix.mul_assoc]
    _ = cQᴴ * ((1 : Matrix Q Q ℂ) ⊗ₖ frobRight m (T * η)) * (cQ * ((1 : Matrix X X ℂ) ⊗ₖ lam)) := by
        rw [sw, hnat]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end Hom

end Successive

section Kappa

variable {P W H : Type} [Fintype P] [DecidableEq P] [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H]

include laws in
/-- **A merge beside a natural map into a juxtaposition carries the right actions**: for `f : K ⊗ P → K` carrying the
right action to right multiplication and `λ : H → P ⊗ W` natural for the passages, `κ = (f ⊗ 1)(1 ⊗ λ)` carries the
right action on `K ⊗ H` to the right action on `K ⊗ W`. -/
theorem merge_kappa_openedRight (cP : Matrix (P × X) (X × P) ℂ) (cW : Matrix (W × X) (X × W) ℂ)
    (cH : Matrix (H × X) (X × H) ℂ) (f : Matrix X (X × P) ℂ)
    (hf : ∀ T : Matrix X X ℂ, f * openedRight m η cP T = frobRight m (T * η) * f)
    (hW : ∀ T : Matrix X X ℂ, LeftLin m (openedRight m η cW T)) (lam : Matrix (P × W) H ℂ)
    (hlam : ∀ l' l, passageBlock (successiveCarrierPassage cP cW) l' l * lam = lam * passageBlock cH l' l)
    (huH : cH * cHᴴ = 1) (huPW : (successiveCarrierPassage cP cW)ᴴ * successiveCarrierPassage cP cW = 1)
    (T : Matrix X X ℂ) :
    (f ⊗ₖ (1 : Matrix W W ℂ)).submatrix id (Equiv.prodAssoc X P W).symm * ((1 : Matrix X X ℂ) ⊗ₖ lam) *
        openedRight m η cH T =
      openedRight m η cW T *
        ((f ⊗ₖ (1 : Matrix W W ℂ)).submatrix id (Equiv.prodAssoc X P W).symm * ((1 : Matrix X X ℂ) ⊗ₖ lam)) := by
  rw [Matrix.mul_assoc, kron_openedRight_of_blocks _ _ lam hlam huH huPW, ← Matrix.mul_assoc,
    kron_openedRight_successive laws cP cW f hf hW, Matrix.mul_assoc]

include laws in
/-- **Conjugated by the passages, a map carrying the right actions commutes with the right multiplications**: if
`κ (openedRight c_H T) = (openedRight c_W T) κ` for every `T`, then `g = c_W κ c_Hᴴ` satisfies
`g (1 ⊗ R_b) = (1 ⊗ R_b) g`. -/
theorem kappa_comm_frobRight (cW : Matrix (W × X) (X × W) ℂ) (cH : Matrix (H × X) (X × H) ℂ)
    (κ : Matrix (X × W) (X × H) ℂ) (hκ : ∀ T : Matrix X X ℂ, κ * openedRight m η cH T = openedRight m η cW T * κ)
    (huW : cW * cWᴴ = 1) (huH' : cH * cHᴴ = 1) (b : Matrix X Unit ℂ) :
    cW * κ * cHᴴ * ((1 : Matrix H H ℂ) ⊗ₖ frobRight m b) = ((1 : Matrix W W ℂ) ⊗ₖ frobRight m b) * (cW * κ * cHᴴ) := by
  have Rs : frobRight m b * η = b := by
    rw [← leftAction_mul_eq_frobRight_mul, show frobeniusLeftAction m η = 1 from laws.leftUnit, Matrix.one_mul]
  have h := hκ (frobRight m b)
  unfold openedRight at h
  rw [Rs] at h
  calc cW * κ * cHᴴ * ((1 : Matrix H H ℂ) ⊗ₖ frobRight m b)
      = cW * κ * (cHᴴ * ((1 : Matrix H H ℂ) ⊗ₖ frobRight m b) * cH) * cHᴴ := by
        simp only [Matrix.mul_assoc, huH', Matrix.mul_one]
    _ = cW * (cWᴴ * ((1 : Matrix W W ℂ) ⊗ₖ frobRight m b) * cW) * κ * cHᴴ := by
        rw [Matrix.mul_assoc cW κ, h]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_assoc cW, ← Matrix.mul_assoc cW, huW, Matrix.one_mul]; simp only [Matrix.mul_assoc]

end Kappa

end SymPlGH.Evaluation.Odd.Fine
