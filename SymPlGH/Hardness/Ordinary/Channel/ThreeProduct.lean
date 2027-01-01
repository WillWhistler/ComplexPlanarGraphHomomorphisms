module

public import SymPlGH.Hardness.Sorted.CyclesFour

/-!
# Three-leg members of matchgate product form are products over the bits

Lemma 31.7 with Theorem 27.1, at
arity three, as used for the mixed triangle in the universal case of
Section 33: a three-leg tensor on the
bit cube whose Walsh transform has matchgate product form (`ProdMG`) is a
product over the bit axes of one-axis three-leg tensors (`three_product`);
for a nonzero member of a plane class with the conclusion of Theorem 27.1 at arity three this
holds (`three_product_of_normalized`). The proof is that of
`four_product` with three legs.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.Bridge SymPlGH.Core
open scoped Classical symmDiff

variable {e : ℕ} {G : Type}

/-- Unnormalized Walsh transform of a three-leg Boolean tensor. -/
def walsh3 (u : Bool → Bool → Bool → ℂ) (a b c : Bool) : ℂ :=
  ∑ x, ∑ t, ∑ y, u x t y * chi a x * chi b t * chi c y

/-- The inverse Walsh transform on three bits. -/
def iw3 (h : Bool → Bool → Bool → ℂ) (x t y : Bool) : ℂ :=
  (1 / 8) * ∑ a, ∑ b, ∑ c, h a b c * chi a x * chi b t * chi c y

/-- The three-leg Walsh transform inverts the inverse transform. -/
theorem walsh3_iw3 (h : Bool → Bool → Bool → ℂ) : walsh3 (iw3 h) = h := by
  funext a b c
  cases a <;> cases b <;> cases c <;>
    simp only [walsh3, iw3, Fintype.sum_bool, chi, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- The set of legs, among three, carrying a one. -/
def S3 (a b c : Bool) : Finset (Fin 3) :=
  Finset.univ.filter fun k => ![a, b, c] k = true

/-- A sum over `Fin 3 → Bool` is a triple sum over the entries. -/
theorem sum_fin3 (F : (Fin 3 → Bool) → ℂ) :
    ∑ β, F β = ∑ x, ∑ t, ∑ y, F ![x, t, y] := by
  rw [sum_consB]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_consB]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_consB]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_unique]
  congr 1

/-- The column set of three labels at a bit is the set of legs with that bit. -/
theorem colSet_ofFn_three (a : Fin 3 → Cube e) (i : Fin e) :
    colSet 3 (List.ofFn a) i = S3 (a 0 i) (a 1 i) (a 2 i) := by
  ext k
  fin_cases k <;> simp [colSet, S3, List.ofFn_succ]

/-- **The three-leg product**: a three-leg tensor whose Walsh transform has
matchgate product form is a product over the bit axes. -/
theorem three_product {group : Fin e → G} (he : 0 < e) {T : Tensor e}
    (h : ProdMG group 3 fun as => walshL as T) :
    ∃ tt : Fin e → Bool → Bool → Bool → ℂ,
      ∀ x t y : Cube e, T [x, t, y] = ∏ i, tt i (x i) (t i) (y i) := by
  obtain ⟨c, ψ, -, hc⟩ := h
  set i₀ : Fin e := ⟨0, he⟩
  let k : Fin e → ℂ := fun i => if i = i₀ then c else 1
  let tt : Fin e → Bool → Bool → Bool → ℂ := fun i =>
    iw3 fun a b c' => k i * ψ (group i) (S3 a b c')
  have hw : ∀ i, walsh3 (tt i) = fun a b c' => k i * ψ (group i) (S3 a b c') :=
    fun i => walsh3_iw3 _
  have hk : ∏ i, k i = c := by
    rw [Finset.prod_ite_eq' Finset.univ i₀ (fun _ => c)]
    simp [k]
  refine ⟨tt, fun x t y => ?_⟩
  let P : Tensor e := fun l => ∏ i, tt i (l.getD 0 cube0 i) (l.getD 1 cube0 i) (l.getD 2 cube0 i)
  have hWP : ∀ a : Fin 3 → Cube e, walsh 3 P a = walsh 3 T a := by
    intro a
    have h1 : walshL (List.ofFn a) T = c * ∏ i, ψ (group i) (colSet 3 (List.ofFn a) i) :=
      hc (List.ofFn a) (by simp)
    rw [← walshL_ofFn 3 T a, h1]
    simp only [colSet_ofFn_three]
    rw [← hk, ← Finset.prod_mul_distrib]
    simp only [walsh, P]
    have hsum : ∀ x : Fin 3 → Cube e, (∏ i, tt i ((List.ofFn x).getD 0 cube0 i)
        ((List.ofFn x).getD 1 cube0 i) ((List.ofFn x).getD 2 cube0 i)) *
          ∏ j, booleanCharacter (a j) (x j) =
        ∏ i, (tt i (x 0 i) (x 1 i) (x 2 i) * ∏ j, chi (a j i) (x j i)) := by
      intro x
      rw [Finset.prod_mul_distrib]
      have hch : ∏ j, booleanCharacter (a j) (x j) = ∏ i, ∏ j, chi (K := ℂ) (a j i) (x j i) := by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun j _ => chr_eq_prod_chi _ _
      rw [hch]
      simp [List.ofFn_succ]
    simp only [hsum]
    rw [Fintype.sum_equiv (Equiv.piComm fun (_ : Fin 3) (_ : Fin e) => Bool)
      (fun x : Fin 3 → Fin e → Bool => ∏ i, (tt i (x 0 i) (x 1 i) (x 2 i) *
        ∏ j, chi (a j i) (x j i)))
      (fun y : Fin e → Fin 3 → Bool => ∏ i, (tt i (y i 0) (y i 1) (y i 2) *
        ∏ j, chi (a j i) (y i j))) (fun x => rfl)]
    rw [← Fintype.prod_sum (fun i (β : Fin 3 → Bool) =>
      tt i (β 0) (β 1) (β 2) * ∏ j, chi (a j i) (β j))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hwi := congrFun (congrFun (congrFun (hw i) (a 0 i)) (a 1 i)) (a 2 i)
    rw [sum_fin3, ← hwi]
    simp only [walsh3, Fin.prod_univ_three]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    ring
  have hinv := walsh_inversion 3 T ![x, t, y]
  have hinvP := walsh_inversion 3 P ![x, t, y]
  simp only [hWP] at hinvP
  rw [hinv] at hinvP
  have h2 : (2 : ℂ) ^ (e * 3) ≠ 0 := pow_ne_zero _ two_ne_zero
  have := mul_left_cancel₀ h2 hinvP
  have hl : List.ofFn ![x, t, y] = [x, t, y] := by simp [List.ofFn_succ]
  rw [hl] at this
  rw [this]
  simp [P]

/-- **A nonzero three-leg member of a class with the matchgate product form** is a product over the bits. -/
theorem PlaneClass.three_product_of_normalized {group : Fin e → G} (C : PlaneClass group)
    (he : 0 < e) (hC : NormalizedProductForm C (2 + 1)) {T : Tensor e} (hT : T ∈ C.mem (2 + 1))
    (hnz : ∃ x : Fin (2 + 1) → Cube e, T (List.ofFn x) ≠ 0) :
    ∃ tt : Fin e → Bool → Bool → Bool → ℂ,
      ∀ x t y : Cube e, T [x, t, y] = ∏ i, tt i (x i) (t i) (y i) := by
  obtain ⟨Q, hQ, hev, hone, p, ops, κ, hp, hκ, hops, hrel⟩ := C.normalize_core 2 hT hnz
  exact three_product he (ProdMG.of_normalize hp hκ hops hrel (hC Q hQ hev hone))

end SymPlGH.Hardness.Sorted.Cycles
