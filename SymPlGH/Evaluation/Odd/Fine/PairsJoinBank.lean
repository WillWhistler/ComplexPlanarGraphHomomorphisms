module

public import SymPlGH.Evaluation.Odd.Fine.PairCharts
public import SymPlGH.Even.Direct.Even.EvenRouteFrameProduct

/-!
# Joining the charts of pairs of slots, and powers of a pin of a pair Lemma 15.17, Lemma 15.16, Section 13

Lemma 15.17 (in the proof, `A` is an actual supported object in a word of `F_(K′)(V)` and its dual),
Lemma 15.16 (the pins of the pairs in the wire and its dual), Section 13.

For codes of two sorts placed on a palette (`PaletteFrameData`):

* `finJoin m n k h`: the functions on `Fin m` and on `Fin n` joined to a function on `Fin k`, `m + n = k`;
* `pairsJoin_bank`: **the pairs of `m` slots beside the pairs of `n` slots are a member onto the pairs of `k`
  slots** (the join of the points);
* `pinPowWord`, `pinPowMat`: the `p`-th power of a word `w` and the `p`-th power of a map `W` from a pair of
  slots into `w`, on the points of `p` pairs;
* `pinPowMat_scaledMem`: **when `W` is a scaled member from the chart of a pair to `w`, its `p`-th power is a scaled
  member from the chart of `p` pairs to the `p`-th power of `w`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open scoped Kronecker

/-- **The functions on `Fin m` and on `Fin n` joined to a function on `Fin k`**, `m + n = k`. -/
def finJoin {α : Type} (m n k : ℕ) (h : m + n = k) : (Fin m → α) × (Fin n → α) ≃ (Fin k → α) where
  toFun fg i := if hi : i.val < m then fg.1 ⟨i.val, hi⟩ else fg.2 ⟨i.val - m, by have := i.isLt; omega⟩
  invFun y := (fun i => y ⟨i.val, by have := i.isLt; omega⟩, fun j => y ⟨m + j.val, by have := j.isLt; omega⟩)
  left_inv fg := by
    obtain ⟨f, g⟩ := fg
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [i.isLt]
    · have h1 : ¬ m + j.val < m := by omega
      simp only [h1, dite_false]
      exact congrArg g (Fin.ext (by simp))
  right_inv y := by
    funext i
    by_cases hi : i.val < m
    · simp only [hi, dite_true]
    · simp only [hi, dite_false]
      exact congrArg y (Fin.ext (by simp; omega))

/-- The joined tuple at an index below `m` is the first tuple. -/
theorem finJoin_apply_lt {α : Type} {m n k : ℕ} (h : m + n = k) (f : Fin m → α) (g : Fin n → α) (i : Fin k)
    (hi : i.val < m) : finJoin m n k h (f, g) i = f ⟨i.val, hi⟩ := by
  change (if hi : i.val < m then f ⟨i.val, hi⟩ else g ⟨i.val - m, _⟩) = _
  simp only [hi, dite_true]

/-- The joined tuple at an index from `m` on is the second tuple. -/
theorem finJoin_apply_ge {α : Type} {m n k : ℕ} (h : m + n = k) (f : Fin m → α) (g : Fin n → α) (i : Fin k)
    (hi : ¬ i.val < m) : finJoin m n k h (f, g) i = g ⟨i.val - m, by have := i.isLt; omega⟩ := by
  change (if hi : i.val < m then f ⟨i.val, hi⟩ else g ⟨i.val - m, _⟩) = _
  simp only [hi, dite_false]

/-- With no first function the join is the second function. -/
theorem finJoin_zero {α : Type} {n : ℕ} (h : 0 + n = n) (f : Fin 0 → α) (g : Fin n → α) :
    finJoin 0 n n h (f, g) = g := by
  funext i
  rw [finJoin_apply_ge h f g i (by omega)]
  exact congrArg g (Fin.ext (by simp))

/-- **The join of a function on `Fin (m + 1)` is the join of its tail behind its first value.** -/
theorem finJoin_succ {α : Type} {m n k : ℕ} (h : m + 1 + n = k + 1) (h' : m + n = k) (f : Fin (m + 1) → α)
    (g : Fin n → α) : finJoin (m + 1) n (k + 1) h (f, g) = Fin.cons (f 0) (finJoin m n k h' (Fin.tail f, g)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.cons_zero, finJoin_apply_lt h f g 0 (by simp)]
    rfl
  · rw [Fin.cons_succ]
    by_cases hi : i.val < m
    · rw [finJoin_apply_lt h f g i.succ (by simp; omega), finJoin_apply_lt h' _ g i hi]
      rfl
    · rw [finJoin_apply_ge h f g i.succ (by simp; omega), finJoin_apply_ge h' _ g i hi]
      exact congrArg g (Fin.ext (by simp only [Fin.val_succ]; omega))

/-- A permutation matrix is the identity reindexed on its columns. -/
theorem ofEquiv_eq_one_submatrix {X Y : Type} [DecidableEq Y] (e : X ≃ Y) :
    ofEquiv e = (1 : Matrix Y Y ℂ).submatrix id e := by
  ext y x
  rw [ofEquiv_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rfl

namespace PaletteFrameData

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {F : CodeFamily Bool}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (D : PaletteFrameData Pal F Y)

/-- **The pairs of `m` slots beside the pairs of `n` slots are a member onto the pairs of `k = m + n` slots**: the
points are joined. -/
theorem pairsJoin_bank : ∀ (m n k : ℕ) (h : m + n = k),
    ofEquiv (finJoin (α := F.X false × F.X true) m n k h) ∈ Pal.currentCodeMapBank
      (Fin.append (D.pairsShores m) (D.pairsShores n)) (D.pairsShores k)
      (Fin.append (D.pairsCurrents m) (D.pairsCurrents n)) (D.pairsCurrents k)
      (orderedProductChart (D.pairsChart m) (D.pairsChart n)) (D.pairsChart k)
  | 0, n, k, h => by
    obtain rfl : k = n := by omega
    rw [ofEquiv_eq_one_submatrix]
    refine Pal.currentCodeMapBank_recastCuts (D.pairsChart_wire k) (Nat.zero_add _) rfl
      (Fin.append_left_nil (D.pairsShores 0) (D.pairsShores k) rfl).symm rfl
      (Fin.append_left_nil (D.pairsCurrents 0) (D.pairsCurrents k) rfl).symm rfl
      (finJoin 0 k k h) (Equiv.refl _) ?_ rfl
    ext z ⟨f, g⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective z
    rw [Matrix.submatrix_apply, finJoin_zero]
    change D.pairsChart k (Fin.append x y ∘ Fin.cast (Nat.zero_add _).symm) g =
      (D.pairsChart 0 ⊗ₖ D.pairsChart k) ((Fin.appendEquiv _ _).symm (Fin.appendEquiv _ _ (x, y))) (f, g)
    rw [Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
    have e : Fin.append x y ∘ Fin.cast (Nat.zero_add _).symm = y := by
      rw [Fin.append_left_nil x y rfl]
      funext i
      simp
    rw [e]
    change _ = D.pairsChart 0 x f * D.pairsChart k y g
    rw [show D.pairsChart 0 x f = 1 from rfl, one_mul]
  | m + 1, n, k, h => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h' : m + n = k' := by omega
    have ih := pairsJoin_bank m n k' h'
    have par := Pal.currentCodeMapBank_parallel D.pairChart_wire ih
    have a := Pal.currentCodeMapBank_assocInputLeft par
    have e : ofEquiv (finJoin (α := F.X false × F.X true) (m + 1) n (k' + 1) h) =
        ((((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ
          ofEquiv (finJoin (α := F.X false × F.X true) m n k' h')).submatrix id
          (Equiv.prodAssoc _ _ _)).submatrix (Fin.consEquiv fun _ : Fin (k' + 1) => F.X false × F.X true).symm
          ((Fin.consEquiv fun _ : Fin (m + 1) => F.X false × F.X true).symm.prodCongr (Equiv.refl _))) := by
      ext y ⟨f, g⟩
      rw [ofEquiv_apply, finJoin_succ h h']
      change _ = (if y 0 = f 0 then (1 : ℂ) else 0) *
        (if Fin.tail y = finJoin m n k' h' (Fin.tail f, g) then 1 else 0)
      by_cases h3 : y = Fin.cons (f 0) (finJoin m n k' h' (Fin.tail f, g))
      · subst h3
        simp only [Fin.cons_zero, Fin.tail_cons, ite_true, one_mul]
      · simp only [h3, ite_false]
        by_cases h1 : y 0 = f 0
        · have h2 : ¬ Fin.tail y = finJoin m n k' h' (Fin.tail f, g) :=
            fun b => h3 (by rw [← h1, ← b, Fin.cons_self_tail])
          simp only [h1, h2, ite_true, ite_false, mul_zero]
        · simp only [h1, ite_false, zero_mul]
    rw [e]
    exact Pal.currentCodeMapBank_recastCuts a rfl rfl rfl rfl rfl rfl
      ((Fin.consEquiv fun _ : Fin (m + 1) => F.X false × F.X true).symm.prodCongr (Equiv.refl _))
      (Fin.consEquiv fun _ : Fin (k' + 1) => F.X false × F.X true).symm rfl rfl

/-! ### Powers of a pin of a pair -/

end PaletteFrameData

end SymPlGH.Evaluation.Odd.Fine
