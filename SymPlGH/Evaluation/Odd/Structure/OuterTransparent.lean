module

public import SymPlGH.Evaluation.Frames.CompressedPassage
public import SymPlGH.Evaluation.Odd.Structure.OuterOpening

/-!
# A vector passed literally by every code is passed literally by the reference (Section 15)

Lemma 15.16 (both outer codes pass `w` literally, Theorem 15.11, so `w` is natural for the passages of `K` and
its opening is `I_K ⊗ w`, Lemma 13.19), Lemma 13.19 (the passage of the reference through a carrier is the cable of the
code passages, restricted to the regular range).

A vector `w` of a carrier is passed literally by a code when every block of its passage acts on
`w` as the Kronecker delta of its labels (`passageBlock (P.pass s) x x' * w = [x = x'] w`). Then
every block of the cable of the code passages over the slots acts on `w` as the delta of the tuples
(`cableBlocks_transparent`), and the compressed passage of the reference through the carrier,
on orthonormal coordinates `ι`, moves `w` literally past every vector `k` of the reference:
`compPass (k ⊗ w) = w ⊗ k` (`compPass_transparent`); in particular for the passage of the joint
old opening (`OuterOpening.pass_transparent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The cable passes a literally passed vector literally.** -/
theorem cableBlocks_transparent {n : ℕ} {D : Fin n → Type} [∀ i, DecidableEq (D i)]
    (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ) (w : Matrix Y Unit ℂ)
    (hw : ∀ i (x x' : D i), passageBlock (P i) x x' * w = if x = x' then w else 0)
    (a c : ∀ i, D i) : cableBlocks P a c * w = if a = c then w else 0 := by
  induction n with
  | zero =>
    have : a = c := funext fun i => i.elim0
    simp [cableBlocks, this]
  | succ n ih =>
    have hsplit : cableBlocks P a c = passageBlock (P 0) (a 0) (c 0) *
        cableBlocks (fun i => P i.succ) (fun i => a i.succ) (fun i => c i.succ) := by
      simp [cableBlocks, List.ofFn_succ, List.prod_cons]
    rw [hsplit, Matrix.mul_assoc, ih (fun i => P i.succ) (fun i => hw i.succ)]
    by_cases ht : (fun i : Fin n => a i.succ) = (fun i : Fin n => c i.succ)
    · rw [ite_eq_left ht, hw 0]
      congr 1
      apply propext
      constructor
      · intro h0
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h0
        · exact congrFun ht j
      · intro h
        exact congrFun h 0
    · rw [ite_eq_right ht, Matrix.mul_zero, ite_eq_right]
      intro h
      exact ht (funext fun i : Fin n => congrFun h i.succ)

/-- **The cable moves a literally passed vector literally**: `c (x ⊗ w) = w ⊗ x`. -/
theorem cablePass_transparent {n : ℕ} {D : Fin n → Type} [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ) (w : Matrix Y Unit ℂ)
    (hw : ∀ i (x x' : D i), passageBlock (P i) x x' * w = if x = x' then w else 0)
    (x : Matrix (∀ i, D i) Unit ℂ) : cablePass P * (x ⊗ₖ w) = w ⊗ₖ x := by
  have hB' : ∀ (a c : ∀ i, D i) (y' : Y), ∑ y, cableBlocks P a c y' y * w y () =
      if a = c then w y' () else 0 := by
    intro a c y'
    have := congrFun (congrFun (cableBlocks_transparent P w hw a c) y') ()
    rw [Matrix.mul_apply] at this
    rw [this]
    split_ifs <;> rfl
  ext ⟨y', a⟩ ⟨u₁, u₂⟩
  cases u₁; cases u₂
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, cablePass]
  calc ∑ c, ∑ y, cableBlocks P a c y' y * (x c () * w y ())
      = ∑ c, (∑ y, cableBlocks P a c y' y * w y ()) * x c () := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = w y' () * x a () := by
        simp only [hB', ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The compressed passage of the reference moves a literally passed vector literally**
(Section 15): `compPass (k ⊗ w) = w ⊗ k`. -/
theorem compPass_transparent (P : F.Carrier Y) {N : ℕ} (sort : Fin N → σ) {k : ℕ}
    (ι : Matrix (F.Tup sort) (Fin k) ℂ) (iso : ιᴴ * ι = 1) (w : Matrix Y Unit ℂ)
    (hw : ∀ s (x x' : F.X s), passageBlock (P.pass s) x x' * w = if x = x' then w else 0)
    (kv : Matrix (Fin k) Unit ℂ) :
    F.compPass P sort ι * (kv ⊗ₖ w) = w ⊗ₖ kv := by
  have hc := cablePass_transparent (fun i => P.pass (sort i)) w (fun i => hw (sort i)) (ι * kv)
  unfold compPass framePassage
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hc,
    ← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, iso, Matrix.one_mul]

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Evaluation.Odd.OuterOpening

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {Y : Type} [Fintype Y]
  [DecidableEq Y]

/-- **The reference of the joint old opening passes literally a vector passed literally by both
codes** (Theorem 15.11 and Lemma 15.16). -/
theorem pass_transparent (P : F.Carrier Y) (w : Matrix Y Unit ℂ)
    (hw : ∀ s (x x' : F.X s), passageBlock (P.pass s) x x' * w = if x = x' then w else 0)
    (kv : Matrix (Fin O.k) Unit ℂ) : O.pass P * (kv ⊗ₖ w) = w ⊗ₖ kv :=
  F.compPass_transparent P O.sort O.res.ι O.res.iso w hw kv

end SymPlGH.Evaluation.Odd.OuterOpening
