module

public import SymPlGH.Evaluation.Odd.Fine.PairOpenedSlots
public import SymPlGH.Evaluation.Odd.Fine.BankCompression
public import SymPlGH.Evaluation.Frames.RegularCentral
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergeRight

/-!
# Columns constant before the last two slots, opened by those slots Lemma 15.17, Section 13

Lemma 15.17 (the bundle columns over the whole old reference), Lemma 13.19 (the
regular projection is central for the frame product), Lemma 13.25 (the tensor rule).

* `PairOpened.sum_cellTup`: a matrix opened by the slots before the last two, applied to a column depending only on
  the labels of the last two slots, is its matrix of the last two slots applied to that column;
* `lastPairCol`: the right multiplication in the frame product by a column depending only on the labels of the last two
  slots, beside the labels of a word; it is opened by the slots before the last two (`pairOpened_frameCol`), commutes
  with the regular projection (`regular_frameCol`), and compresses to the right multiplication in the compressed
  product by the compressed column (`cmp_frameCol`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- The cell tuple of the last two slots is unchanged by dropping the first slot. -/
theorem cellTup_succ {n : ℕ} (sort : Fin (n + 1 + 2) → σ) (x : F.Tup sort) :
    cellTup F sort x = cellTup F (slotTail sort) (Fin.tail x) :=
  rfl

/-- **A matrix opened by the slots before the last two, applied to a column depending only on the labels of the last
two slots**, is its matrix of the last two slots applied to that column. -/
theorem PairOpened.sum_cellTup : ∀ {n : ℕ} {sort : Fin (n + 2) → σ}
    {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ}, PairOpened sort M f →
    ∀ (x : F.Tup sort) (y : Yb) (y' : Ya) (v : F.Tup (lastTwo sort) → ℂ),
      ∑ x', M (x, y) (x', y') * v (cellTup F sort x') = ∑ t', f (cellTup F sort x, y) (t', y') * v t'
  | 0, sort, M, f, h, x, y, y', v => by
    change M = f at h
    subst h
    rfl
  | n + 1, sort, M, f, ⟨g, hM, hg⟩, x, y, y', v => by
    have e : ∀ x' : F.Tup sort, M (x, y) (x', y') * v (cellTup F sort x') =
        (if x 0 = x' 0 then g (Fin.tail x, y) (Fin.tail x', y') else 0) *
          v (cellTup F (slotTail sort) (Fin.tail x')) := by
      intro x'
      have e1 := hM (x 0) (Fin.tail x) y (x' 0) (Fin.tail x') y'
      rw [Fin.cons_self_tail, Fin.cons_self_tail] at e1
      rw [e1, cellTup_succ]
    rw [Finset.sum_congr rfl fun x' _ => e x', F.sum_tup_succ sort]
    simp only [Fin.cons_zero, Fin.tail_cons, ite_mul, zero_mul]
    rw [Finset.sum_eq_single (x 0) (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb])
      (by simp)]
    simp only [ite_true]
    exact PairOpened.sum_cellTup hg (Fin.tail x) y y' v

/-! ### The right multiplication by a column constant before the last two slots -/

section FrameCol

variable {Z W : Type} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- **The right multiplication in the frame product by a column depending only on the labels of the last two slots**,
beside the labels `Z` of a word, the same at every label of `W`. -/
def lastPairCol {n : ℕ} (sort : Fin (n + 2) → σ) (v : Z → F.Tup (lastTwo sort) → ℂ) :
    Matrix (F.Tup sort × Z) (F.Tup sort × W) ℂ :=
  Matrix.of fun p q => frobRight (F.frameMul sort) (Matrix.of fun x (_ : Unit) => v p.2 (cellTup F sort x)) p.1 q.1

/-- A column constant before the last two slots is opened at the first slot. -/
theorem frameCol_firstOpened {n : ℕ} (sort : Fin (n + 1 + 2) → σ) (v : Z → F.Tup (lastTwo sort) → ℂ) :
    FirstOpened sort (lastPairCol (W := W) sort v) (lastPairCol (W := W) (slotTail sort) v) := by
  intro x ρ y x' ρ' y'
  have hm : ∀ (k₀ : F.X (sort 0)) (k' : F.Tup (slotTail sort)),
      F.frameMul sort (Fin.cons x ρ) (Fin.cons x' ρ', Fin.cons k₀ k') =
        if x' = x then ∑ a, F.headCross sort a ρ' x k₀ * F.frameMul (slotTail sort) ρ (a, k') else 0 := by
    intro k₀ k'
    rw [F.frameMul_succ]
    simp only [Fin.cons_zero, Fin.tail_cons]
  simp only [lastPairCol, frobRight, Matrix.of_apply]
  rw [F.sum_tup_succ sort]
  simp only [hm, Fin.tail_cons, cellTup_succ]
  by_cases hx : x = x'
  · subst hx
    simp only [ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    have hrow : ∀ a : F.Tup (slotTail sort), ∑ y₀, F.headCross sort a ρ' x y₀ *
        F.frameMul (slotTail sort) ρ (a, c) * v y (cellTup F (slotTail sort) c) =
        (if a = ρ' then 1 else 0) * (F.frameMul (slotTail sort) ρ (a, c) * v y (cellTup F (slotTail sort) c)) := by
      intro a
      rw [← F.headCross_rowSum sort a ρ' x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl fun a _ => hrow a]
    simp
  · simp [Ne.symm hx, hx]

/-- A column constant before the last two slots is opened at the last pair. -/
theorem pairOpened_frameCol : ∀ {n : ℕ} (sort : Fin (n + 2) → σ) (v : Z → F.Tup (lastTwo sort) → ℂ),
    PairOpened sort (lastPairCol (W := W) sort v) (lastPairCol (W := W) (n := 0) (lastTwo sort) v)
  | 0, _, _ => rfl
  | _ + 1, sort, v => ⟨_, frameCol_firstOpened sort v, pairOpened_frameCol (slotTail sort) v⟩

/-- The rows of the right multiplication by a column sum to the column (the unit law of the frame product). -/
theorem sum_frameCol {n : ℕ} (sort : Fin (n + 2) → σ) (v : Z → F.Tup (lastTwo sort) → ℂ) (x : F.Tup sort) (z : Z)
    (w : W) : ∑ x', lastPairCol (W := W) sort v (x, z) (x', w) = v z (cellTup F sort x) := by
  simp only [lastPairCol, frobRight, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, F.frame_unit_mul sort x]
  simp

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- If the multiplication intertwines `Q` on the left factor, then every right Frobenius action
    commutes with `Q`. -/
theorem frobRight_mul_of {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {Q : Matrix X X ℂ}
    (h : m * (Q ⊗ₖ (1 : Matrix X X ℂ)) = Q * m) (b : Matrix X Unit ℂ) :
    frobRight m b * Q = Q * frobRight m b := by
  ext i j
  have e : ∀ k', ∑ l, m i (l, k') * Q l j = ∑ l, Q i l * m l (j, k') := by
    intro k'
    have h' := congrFun (congrFun h i) (j, k')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
    exact h'
  simp only [frobRight, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => ?_
  calc ∑ l, m i (l, k') * b k' () * Q l j = (∑ l, m i (l, k') * Q l j) * b k' () := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ l, Q i l * m l (j, k')) * b k' () := by rw [e]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- If the multiplication intertwines `Q` on the right factor, then the right Frobenius action of
    `Q * b` is `Q` times that of `b`. -/
theorem frobRight_proj_of {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {Q : Matrix X X ℂ}
    (h : m * ((1 : Matrix X X ℂ) ⊗ₖ Q) = Q * m) (b : Matrix X Unit ℂ) :
    frobRight m (Q * b) = Q * frobRight m b := by
  ext i j
  have e : ∀ g, ∑ l, m i (j, l) * Q l g = ∑ l, Q i l * m l (j, g) := by
    intro g
    have h' := congrFun (congrFun h i) (j, g)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h'
    exact h'
  simp only [frobRight, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  calc ∑ k', ∑ g, m i (j, k') * (Q k' g * b g ())
      = ∑ g, (∑ l, m i (j, l) * Q l g) * b g () := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ g, (∑ l, Q i l * m l (j, g)) * b g () := by simp_rw [e]
    _ = _ := by
        simp only [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Right Frobenius multiplication commutes with the regular range projection. -/
theorem frobRight_mul_proj (b : Matrix (F.Tup sort) Unit ℂ) :
    frobRight (F.frameMul sort) b * (R.ι * R.ιᴴ) = R.ι * R.ιᴴ * frobRight (F.frameMul sort) b :=
  frobRight_mul_of R.frameMul_regular_left b

/-- The right frame action of a projected column is the projected right frame action. -/
theorem frobRight_proj (b : Matrix (F.Tup sort) Unit ℂ) :
    frobRight (F.frameMul sort) (R.ι * R.ιᴴ * b) = R.ι * R.ιᴴ * frobRight (F.frameMul sort) b :=
  frobRight_proj_of R.frameMul_regular_right b

/-- **The right multiplication by a column commutes with the regular projection.** -/
theorem regular_frameCol (v : Z → F.Tup (lastTwo sort) → ℂ) :
    FrameBank.Regular (R := R) (lastPairCol (W := W) sort v) := by
  unfold FrameBank.Regular
  ext ⟨x, z⟩ ⟨x', w⟩
  have h := congrFun (congrFun (frobRight_mul_proj R (Matrix.of fun x (_ : Unit) => v z (cellTup F sort x))) x) x'
  simp only [Matrix.mul_apply] at h
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  exact h

/-- The compressed right multiplication by a column of the frame: `ιᴴ R_b ι = R_{ιᴴ b}`. -/
theorem frobRight_compMulOf_compress (b : Matrix (F.Tup sort) Unit ℂ) :
    frobRight (F.compMulOf sort R.ι) (R.ιᴴ * b) = R.ιᴴ * frobRight (F.frameMul sort) b * R.ι := by
  have h : frobRight (F.compMulOf sort R.ι) (R.ιᴴ * b) =
      R.ιᴴ * frobRight (F.frameMul sort) (R.ι * (R.ιᴴ * b)) * R.ι :=
    SymPlGH.Evaluation.Odd.frobRight_compMulOf F R (R.ιᴴ * b)
  rw [h, ← Matrix.mul_assoc R.ι, frobRight_proj]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R.ιᴴ R.ι, R.iso, Matrix.one_mul]

/-- **The bundle column of a column constant before the last two slots**, in the compressed product: at every label
of `Z`, the right multiplication by the compressed column. -/
def lastPairCompCol (v : Z → F.Tup (lastTwo sort) → ℂ) : Matrix (Fin k × Z) (Fin k × W) ℂ :=
  ∑ y, ∑ z, frobRight (F.compMulOf sort R.ι) (R.ιᴴ * Matrix.of fun τ (_ : Unit) => v z (cellTup F sort τ)) ⊗ₖ
    Matrix.single z y (1 : ℂ)

/-- Entry formula for the composite column of the last pair. -/
theorem lastPairCompCol_apply (v : Z → F.Tup (lastTwo sort) → ℂ) (t : Fin k) (z : Z) (t' : Fin k) (w : W) :
    lastPairCompCol (W := W) R v (t, z) (t', w) =
      frobRight (F.compMulOf sort R.ι) (R.ιᴴ * Matrix.of fun τ (_ : Unit) => v z (cellTup F sort τ)) t t' := by
  simp only [lastPairCompCol, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single w (fun b _ hb => Finset.sum_eq_zero fun z' _ => by simp [hb]) (by simp),
    Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **The right multiplication by a column compresses to the bundle column of the column.** -/
theorem cmp_frameCol (v : Z → F.Tup (lastTwo sort) → ℂ) :
    FrameBank.cmp (R := R) (lastPairCol (W := W) sort v) = lastPairCompCol (W := W) R v := by
  ext ⟨t, z⟩ ⟨t', w⟩
  rw [lastPairCompCol_apply, frobRight_compMulOf_compress]
  simp only [FrameBank.cmp, lastPairCol, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]

end FrameCol

end SymPlGH.Evaluation.Odd.Fine
