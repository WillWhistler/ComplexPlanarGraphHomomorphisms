module

public import SymPlGH.Evaluation.Odd.Fine.OpenedReaders
public import SymPlGH.Even.Record.ActionReaderLine
public import SymPlGH.Evaluation.Odd.Fine.CopiesLetter
public import SymPlGH.Evaluation.Odd.Fine.FrobeniusCompress

/-!
# The merges of a code identify its opening with copies of the reference (Section 15)

Lemma 15.16 (the merges `γ_(i,k)` into the `k`-th factors give
`K`-bimodule isomorphisms from `F_R(K_i)` to the sum of `s_i` copies of `R`), Lemma 13.19 (opened points:
on `F(D_s)` the merges `β_i = m(I ⊗ γ_i)` together identify it unitarily with `n_s` copies of `K`).

On a slot resolution of a full code family, the merges of a code `s₀` at its slots, read on the
coordinates of the regular range, form the matrix `M (k', a) (k, x) = R(h_(a,x)) (k', k)` from
`K ⊗ X_(s₀)` to `K ⊗ Fin n_(s₀)`, `h_(a,x)` the coordinate idempotent of the point `x` at the slot `a`
(`codeMergeMat`). It is unitary (`codeMergeMat_unitary`): the idempotents of one slot are orthogonal with sum
one over the points, and those of one point are orthogonal with sum one over the slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **The merges of the code `s₀` on the regular range** (Lemma 15.16). -/
def codeMergeMat (s₀ : σ) : Matrix (Fin k × Fin (F.slotCount sort s₀)) (Fin k × F.X s₀) ℂ :=
  Matrix.of fun p q => rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ p.2 q.2) p.1 q.1

/-- The coordinate idempotents of one slot are orthogonal. -/
theorem slotIdem_mul_points (s₀ : σ) (a : Fin (F.slotCount sort s₀)) (x y : F.X s₀) :
    rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ a x) * rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ a y) =
      if x = y then rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ a x) else 0 := by
  rw [rightMulM_mul _ R.compMulOf_assoc]
  have h := fun t => congrFun (congrFun (R.compSlotImage_mul_slot ⟨s₀, y⟩ ⟨s₀, x⟩
    (F.slotAt sort s₀ a)) t) ()
  simp only [Matrix.mul_apply, columnTensor, of_apply, Fintype.sum_prod_type, ← mul_assoc] at h
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true] at h ⊢
    congr 1
    funext t
    exact h t
  · have hc : (⟨s₀, y⟩ : F.Pt) ≠ ⟨s₀, x⟩ := fun e => hxy (eq_of_heq (Sigma.mk.inj_iff.mp e).2).symm
    simp only [hc, ite_false] at h
    simp only [hxy, ite_false]
    have z : (fun t => ∑ a', ∑ b, F.compMulOf sort R.ι t (a', b) * slotIdem R s₀ a y a' *
        slotIdem R s₀ a x b) = 0 := by
      funext t; exact (h t).trans (by simp)
    rw [z]
    ext i j
    simp [rightMulM]

/-- **The merges are unitary** (Lemma 15.16). -/
theorem codeMergeMat_unitary (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s₀ : σ) :
    (codeMergeMat R s₀)ᴴ * codeMergeMat R s₀ = 1 ∧ codeMergeMat R s₀ * (codeMergeMat R s₀)ᴴ = 1 := by
  set h := fun a x => rightMulM (F.compMulOf sort R.ι) (slotIdem R s₀ a x)
  have herm : ∀ a x, (h a x)ᴴ = h a x := fun a x => slotIdem_herm R s₀ a x
  have S1 : ∀ x y, ∑ a, (h a x)ᴴ * h a y = if x = y then 1 else 0 := by
    intro x y
    simp only [herm, h, slotIdem_mul_points R]
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true]; exact sum_slotIdem R full s₀ x
    · simp [hxy]
  have S2 : ∀ a b, ∑ x, h a x * (h b x)ᴴ = if a = b then 1 else 0 := by
    intro a b
    simp only [herm, h, slotIdem_mul R full]
    by_cases hab : a = b
    · subst hab; simp only [ite_true]; exact sum_points_slotIdem' R a
    · simp [hab]
  constructor
  · ext ⟨k', x⟩ ⟨k₂, y⟩
    have e := congrFun (congrFun (S1 x y) k') k₂
    rw [Matrix.sum_apply] at e
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.mul_apply] at e
    simp only [codeMergeMat, conjTranspose_apply, of_apply] at ⊢
    convert e using 1
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      simp [h, conjTranspose_apply]
    · by_cases hxy : x = y <;> by_cases hk : k' = k₂ <;> simp [Matrix.one_apply, hxy, hk]
  · ext ⟨k', a⟩ ⟨k₂, b⟩
    have e := congrFun (congrFun (S2 a b) k') k₂
    rw [Matrix.sum_apply] at e
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.mul_apply] at e
    simp only [codeMergeMat, conjTranspose_apply, of_apply] at ⊢
    convert e using 1
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
      simp [h, conjTranspose_apply]
    · by_cases hab : a = b <;> by_cases hk : k' = k₂ <;> simp [Matrix.one_apply, hab, hk]

/-- The right action of the reference on the opening of a carrier passed literally. -/
theorem openedRight_literal {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ) (T : Matrix X X ℂ) :
    openedRight m η (coordinateCodeExchange (D := X) (X := Y)) T = frobRight m (T * η) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  unfold openedRight
  rw [literal_adjoint, coordinateCodeExchange_carrierNatural, Matrix.mul_assoc, ← literal_adjoint,
    literal_unitary.1, Matrix.mul_one]

/-- The merge at the slot `a`: `m (1 ⊗ γ_a)` on the regular range. -/
def codeMergeRow (s₀ : σ) (a : Fin (F.slotCount sort s₀)) : Matrix (Fin k) (Fin k × F.X s₀) ℂ :=
  F.compMulOf sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ compSlotCols R s₀ (F.slotAt sort s₀ a))

/-- Each row of the code merge matrix is the corresponding code merge row. -/
theorem codeMergeMat_apply_row (s₀ : σ) (k' : Fin k) (a : Fin (F.slotCount sort s₀)) (q : Fin k × F.X s₀) :
    codeMergeMat R s₀ (k', a) q = codeMergeRow R s₀ a k' q := by
  obtain ⟨k₂, x⟩ := q
  simp only [codeMergeMat, codeMergeRow, of_apply, rightMulM, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, compSlotCols_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rfl

/-- **A merge carries the right action through the line of its code to right multiplication**
(Lemma 13.19, opened points). -/
theorem codeMergeRow_right (s₀ : σ) (a : Fin (F.slotCount sort s₀)) (T : Matrix (Fin k) (Fin k) ℂ) :
    codeMergeRow R s₀ a * openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (F.lineCarrier s₀) sort R.ι) T =
      frobRight (F.compMulOf sort R.ι) (T * R.unitCol) * codeMergeRow R s₀ a := by
  set c := F.compPass (F.lineCarrier s₀) sort R.ι
  set γ := compSlotCols R s₀ (F.slotAt sort s₀ a)
  set Rt := frobRight (F.compMulOf sort R.ι) (T * R.unitCol)
  have hpass : codeMergeRow R s₀ a * cᴴ = F.compMulOf sort R.ι * (γ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) :=
    (compSlotCols_pass R s₀ (F.slotAt sort s₀ a)).symm
  have cu : cᴴ * c = 1 := (R.compPass_unitary' _).1
  have sw : (γ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ((1 : Matrix (F.X s₀) (F.X s₀) ℂ) ⊗ₖ Rt) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Rt) * (γ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  unfold openedRight
  calc codeMergeRow R s₀ a * (cᴴ * ((1 : Matrix (F.X s₀) (F.X s₀) ℂ) ⊗ₖ Rt) * c)
      = codeMergeRow R s₀ a * cᴴ * ((1 : Matrix (F.X s₀) (F.X s₀) ℂ) ⊗ₖ Rt) * c := by
        simp only [Matrix.mul_assoc]
    _ = F.compMulOf sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Rt) *
          (γ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * c := by
        rw [hpass, Matrix.mul_assoc _ (γ ⊗ₖ _), sw]; simp only [Matrix.mul_assoc]
    _ = Rt * (F.compMulOf sort R.ι * (γ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * c) := by
        rw [mul_one_kron_frobRight R.specialDaggerFrobenius.assoc]; simp only [Matrix.mul_assoc]; rfl
    _ = Rt * codeMergeRow R s₀ a := by
        rw [← hpass, Matrix.mul_assoc _ cᴴ c, cu, Matrix.mul_one]

/-- **The merges carry the right action on the opened line to the right action on the copies.** -/
theorem codeMergeMat_right (s₀ : σ) (T : Matrix (Fin k) (Fin k) ℂ) :
    codeMergeMat R s₀ * openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (F.lineCarrier s₀) sort R.ι) T =
      openedRight (F.compMulOf sort R.ι) R.unitCol
        (F.compPass (F.copiesCarrier (Fin (F.slotCount sort s₀))) sort R.ι) T * codeMergeMat R s₀ := by
  rw [CodeFamily.compPass_copiesCarrier _ _ R.iso, openedRight_literal]
  ext ⟨k', a⟩ q
  calc (codeMergeMat R s₀ * openedRight (F.compMulOf sort R.ι) R.unitCol
        (F.compPass (F.lineCarrier s₀) sort R.ι) T) (k', a) q
      = (codeMergeRow R s₀ a * openedRight (F.compMulOf sort R.ι) R.unitCol
          (F.compPass (F.lineCarrier s₀) sort R.ι) T) k' q := by
        rw [Matrix.mul_apply, Matrix.mul_apply]; simp only [codeMergeMat_apply_row]
    _ = (frobRight (F.compMulOf sort R.ι) (T * R.unitCol) * codeMergeRow R s₀ a) k' q := by
        rw [codeMergeRow_right]
    _ = _ := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single a]
        · simp [kroneckerMap_apply, codeMergeMat_apply_row]
        · intro b _ hb; simp [kroneckerMap_apply, Ne.symm hb]
        · simp

/-- Each code merge row intertwines the action of a reference algebra element `A`, tensored with
    the identity, with left multiplication by `A`. -/
theorem codeMergeRow_left (s₀ : σ) (a : Fin (F.slotCount sort s₀)) {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A ∈ R.refAlg) :
    codeMergeRow R s₀ a * (A ⊗ₖ (1 : Matrix (F.X s₀) (F.X s₀) ℂ)) = A * codeMergeRow R s₀ a := by
  have hm : A * F.compMulOf sort R.ι = F.compMulOf sort R.ι * (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := hA
  unfold codeMergeRow
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    show A ⊗ₖ compSlotCols R s₀ (F.slotAt sort s₀ a) =
      (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
        compSlotCols R s₀ (F.slotAt sort s₀ a)) by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    ← Matrix.mul_assoc, ← hm, Matrix.mul_assoc]

/-- **The merges are left linear.** -/
theorem codeMergeMat_left (s₀ : σ) {A : Matrix (Fin k) (Fin k) ℂ} (hA : A ∈ R.refAlg) :
    codeMergeMat R s₀ * (A ⊗ₖ (1 : Matrix (F.X s₀) (F.X s₀) ℂ)) =
      (A ⊗ₖ (1 : Matrix (Fin (F.slotCount sort s₀)) (Fin (F.slotCount sort s₀)) ℂ)) * codeMergeMat R s₀ := by
  ext ⟨k', a⟩ q
  calc (codeMergeMat R s₀ * (A ⊗ₖ (1 : Matrix (F.X s₀) (F.X s₀) ℂ))) (k', a) q
      = (codeMergeRow R s₀ a * (A ⊗ₖ (1 : Matrix (F.X s₀) (F.X s₀) ℂ))) k' q := by
        rw [Matrix.mul_apply, Matrix.mul_apply]; simp only [codeMergeMat_apply_row]
    _ = (A * codeMergeRow R s₀ a) k' q := by rw [codeMergeRow_left R s₀ a hA]
    _ = _ := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single a]
        · simp [kroneckerMap_apply, codeMergeMat_apply_row]
        · intro b _ hb; simp [kroneckerMap_apply, Ne.symm hb]
        · simp

/-- **A component passes the line of every code** (through the merges, from the copies). -/
theorem line_passes (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s₀ : σ) {r : ℕ}
    {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) :
    PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (F.lineCarrier s₀) sort R.ι) (V * Vᴴ) := by
  have hc := copies_passes R hV (Fin (F.slotCount sort s₀))
  have hr := codeMergeMat_right R s₀ (V * Vᴴ)
  unfold PassesCarrier at hc ⊢
  rw [hc] at hr
  obtain ⟨u, -⟩ := codeMergeMat_unitary R full s₀
  calc openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (F.lineCarrier s₀) sort R.ι) (V * Vᴴ)
      = (codeMergeMat R s₀)ᴴ * (codeMergeMat R s₀ * openedRight (F.compMulOf sort R.ι) R.unitCol
          (F.compPass (F.lineCarrier s₀) sort R.ι) (V * Vᴴ)) := by
        rw [← Matrix.mul_assoc, u, Matrix.one_mul]
    _ = _ := by
        rw [hr, ← codeMergeMat_left R s₀ hp, ← Matrix.mul_assoc, u, Matrix.one_mul]

end SymPlGH.Evaluation.Odd.Fine
