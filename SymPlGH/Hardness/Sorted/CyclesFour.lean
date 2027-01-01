module

public import SymPlGH.Hardness.Sorted.CyclesUndo

/-!
# (Lemma 29.5): the four-leg product over the bit axes

Lemma 29.5 from Theorem 27.1. A four-leg tensor
whose Walsh transform has matchgate product form (`ProdMG`)
is a product over the bit axes, `T = ⊗_i t_i`, of one-axis four-leg
tensors whose Walsh transforms satisfy the four-leg matchgate identities
(`IsFourMatchgate`) (`four_product`). This is the `hprod` input of
`threadedSlices_cross` and `threadedSlices_par`.

* `iw4`: the inverse Walsh transform on four bits; `walsh4_iw4`.
* `walsh_inversion`: Walsh inversion for tuples of labels.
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

/-- The inverse Walsh transform on four bits. -/
def iw4 (h : Bool → Bool → Bool → Bool → ℂ) (x t y z : Bool) : ℂ :=
  (1 / 16) * ∑ a, ∑ b, ∑ c, ∑ d, h a b c d * chi a x * chi b t * chi c y * chi d z

/-- The four-leg Walsh transform inverts the inverse transform. -/
theorem walsh4_iw4 (h : Bool → Bool → Bool → Bool → ℂ) : walsh4 (iw4 h) = h := by
  funext a b c d
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [walsh4, iw4, Fintype.sum_bool, chi, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- Scaling preserves the matchgate identities. -/
theorem CaiFuMatchgateIdentities.smul {V K : Type} [LinearOrder V] [Field K] {ψ : Finset V → K}
    (h : CaiFuMatchgateIdentities ψ) (c : K) : CaiFuMatchgateIdentities fun s => c * ψ s := by
  intro first second
  have := h first second
  calc (∑ port ∈ first ∆ second, (-1 : K) ^ ((first ∆ second).filter (· < port)).card *
        (c * ψ (first ∆ {port})) * (c * ψ (second ∆ {port})))
      = c ^ 2 * ∑ port ∈ first ∆ second, (-1 : K) ^ ((first ∆ second).filter (· < port)).card *
        ψ (first ∆ {port}) * ψ (second ∆ {port}) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
    _ = 0 := by rw [this, mul_zero]

/-- The set of legs, among four, carrying a one. -/
def S4 (a b c d : Bool) : Finset (Fin 4) :=
  Finset.univ.filter fun k => ![a, b, c, d] k = true

/-- Reading a function of subsets through the four-bit subset map recovers it. -/
theorem subsetsOfFour_S4 (ψ : Finset (Fin 4) → ℂ) :
    subsetsOfFour (fun a b c d => ψ (S4 a b c d)) = ψ := by
  funext s
  simp only [subsetsOfFour]
  congr 1
  ext k
  fin_cases k <;> simp [S4]

/-- A sum over Boolean tuples of length `k + 1` splits over the first entry and the rest. -/
theorem sum_consB {k : ℕ} (F : (Fin (k + 1) → Bool) → ℂ) :
    ∑ z, F z = ∑ w : Bool, ∑ t : Fin k → Bool, F (Fin.cons w t) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over `Fin 4 → Bool` is a fourfold sum over the entries. -/
theorem sum_fin4 (F : (Fin 4 → Bool) → ℂ) :
    ∑ β, F β = ∑ x, ∑ t, ∑ y, ∑ z, F ![x, t, y, z] := by
  rw [sum_consB]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_consB]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_consB]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum_consB]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_unique]
  congr 1

/-- A Boolean character on the cube is the product of its one-bit characters. -/
theorem chr_eq_prod_chi (a x : Cube e) : chr a x = ∏ i, chi (a i) (x i) := by
  unfold chr booleanCharacter chi
  refine Finset.prod_congr rfl fun i _ => ?_
  cases a i <;> cases x i <;> rfl

/-- **Walsh inversion** for tuples of labels. -/
theorem walsh_inversion (n : ℕ) (f : Tensor e) (y : Fin n → Cube e) :
    ∑ a : Fin n → Cube e, walsh n f a * ∏ k, chr (a k) (y k) =
      (2 : ℂ) ^ (e * n) * f (List.ofFn y) := by
  simp only [walsh, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hk : ∀ x : Fin n → Cube e, (∑ a : Fin n → Cube e, f (List.ofFn x) *
      (∏ j, booleanCharacter (a j) (x j)) * ∏ k, chr (a k) (y k)) =
      f (List.ofFn x) * ∏ k, (if x k = y k then (2 : ℂ) ^ e else 0) := by
    intro x
    simp_rw [← sum_chr_mul_chr']
    rw [Finset.prod_univ_sum, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hk]
  rw [Finset.sum_eq_single y]
  · rw [Finset.prod_congr rfl (g := fun _ => (2 : ℂ) ^ e) fun k _ => by simp, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, mul_comm]
  · intro x _ hx
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]
  · simp

/-- The column set of four labels at a bit is the set of legs with that bit. -/
theorem colSet_ofFn_four (a : Fin 4 → Cube e) (i : Fin e) :
    colSet 4 (List.ofFn a) i = S4 (a 0 i) (a 1 i) (a 2 i) (a 3 i) := by
  ext k
  fin_cases k <;> simp [colSet, S4, List.ofFn_succ]

/-- **The four-leg product** (Lemma 29.5): a four-leg tensor whose Walsh
transform has matchgate product form is a product over the bit axes of
one-axis tensors whose Walsh transforms pass the four-leg matchgate
test. -/
theorem four_product {group : Fin e → G} (he : 0 < e) {T : Tensor e}
    (h : ProdMG group 4 fun as => walshL as T) :
    ∃ tt : Fin e → Bool → Bool → Bool → Bool → ℂ,
      (∀ x t y b : Cube e, T [x, t, y, b] = ∏ i, tt i (x i) (t i) (y i) (b i)) ∧
        ∀ i, IsFourMatchgate (walsh4 (tt i)) := by
  obtain ⟨c, ψ, hψ, hc⟩ := h
  set i₀ : Fin e := ⟨0, he⟩
  let k : Fin e → ℂ := fun i => if i = i₀ then c else 1
  let tt : Fin e → Bool → Bool → Bool → Bool → ℂ := fun i =>
    iw4 fun a b c' d => k i * ψ (group i) (S4 a b c' d)
  have hw : ∀ i, walsh4 (tt i) = fun a b c' d => k i * ψ (group i) (S4 a b c' d) :=
    fun i => walsh4_iw4 _
  have hk : ∏ i, k i = c := by
    rw [Finset.prod_ite_eq' Finset.univ i₀ (fun _ => c)]
    simp [k]
  refine ⟨tt, fun x t y b => ?_, fun i => ?_⟩
  · let P : Tensor e := fun l => ∏ i, tt i (l.getD 0 cube0 i) (l.getD 1 cube0 i)
      (l.getD 2 cube0 i) (l.getD 3 cube0 i)
    have hWP : ∀ a : Fin 4 → Cube e, walsh 4 P a = walsh 4 T a := by
      intro a
      have h1 : walshL (List.ofFn a) T = c * ∏ i, ψ (group i) (colSet 4 (List.ofFn a) i) :=
        hc (List.ofFn a) (by simp)
      rw [← walshL_ofFn 4 T a, h1]
      simp only [colSet_ofFn_four]
      rw [← hk, ← Finset.prod_mul_distrib]
      simp only [walsh, P]
      have hsum : ∀ x : Fin 4 → Cube e, (∏ i, tt i ((List.ofFn x).getD 0 cube0 i)
          ((List.ofFn x).getD 1 cube0 i) ((List.ofFn x).getD 2 cube0 i)
          ((List.ofFn x).getD 3 cube0 i)) * ∏ j, booleanCharacter (a j) (x j) =
          ∏ i, (tt i (x 0 i) (x 1 i) (x 2 i) (x 3 i) *
            ∏ j, chi (a j i) (x j i)) := by
        intro x
        rw [Finset.prod_mul_distrib]
        have hch : ∏ j, booleanCharacter (a j) (x j) = ∏ i, ∏ j, chi (K := ℂ) (a j i) (x j i) := by
          rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun j _ => chr_eq_prod_chi _ _
        rw [hch]
        simp [List.ofFn_succ]
      simp only [hsum]
      rw [Fintype.sum_equiv (Equiv.piComm fun (_ : Fin 4) (_ : Fin e) => Bool)
        (fun x : Fin 4 → Fin e → Bool => ∏ i, (tt i (x 0 i) (x 1 i) (x 2 i) (x 3 i) *
          ∏ j, chi (a j i) (x j i)))
        (fun y : Fin e → Fin 4 → Bool => ∏ i, (tt i (y i 0) (y i 1) (y i 2) (y i 3) *
          ∏ j, chi (a j i) (y i j))) (fun x => rfl)]
      rw [← Fintype.prod_sum (fun i (β : Fin 4 → Bool) =>
        tt i (β 0) (β 1) (β 2) (β 3) * ∏ j, chi (a j i) (β j))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hwi := congrFun (congrFun (congrFun (congrFun (hw i) (a 0 i)) (a 1 i)) (a 2 i)) (a 3 i)

      rw [sum_fin4, ← hwi]
      simp only [walsh4, Fin.prod_univ_four]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      ring
    have hinv := walsh_inversion 4 T ![x, t, y, b]
    have hinvP := walsh_inversion 4 P ![x, t, y, b]
    simp only [hWP] at hinvP
    rw [hinv] at hinvP
    have h2 : (2 : ℂ) ^ (e * 4) ≠ 0 := pow_ne_zero _ two_ne_zero
    have := mul_left_cancel₀ h2 hinvP
    have hl : List.ofFn ![x, t, y, b] = [x, t, y, b] := by simp [List.ofFn_succ]
    rw [hl] at this
    rw [this]
    simp [P]
  · apply isFourMatchgate_of_caiFuMatchgateIdentities
    rw [hw i, subsetsOfFour_S4 (fun s => k i * ψ (group i) s)]
    exact Cycles.CaiFuMatchgateIdentities.smul (hψ (group i)) (k i)

variable {group : Fin e → G}

/-- **The matchgate product form for normalized members** of arity `n`: every member
whose diagonal is nonzero exactly on the even tuples of constant labels,
with value one at the zero tuple, has a Walsh transform of matchgate
product form. This is the conclusion of Lemma 27.9 at a normalized
member (Theorem 27.1 with `c = 1`). -/
def NormalizedProductForm (C : PlaneClass group) (n : ℕ) : Prop :=
  ∀ Q ∈ C.mem n,
    (∀ as : List (Cube e), as.length = n → (∀ x ∈ as, IsConst group x) →
      (walshL as Q ≠ 0 ↔ listSum as = cube0)) →
    walshL (List.replicate n cube0) Q = 1 → ProdMG group n fun as => walshL as Q

/-- **(Lemma 29.5) from the matchgate product form**: a nonzero four-leg member of the
class is a product over the bit axes of one-axis tensors passing the
four-leg matchgate test. -/
theorem PlaneClass.four_product_of_normalized (C : PlaneClass group) (he : 0 < e)
    (hC : NormalizedProductForm C (3 + 1)) {T : Tensor e} (hT : T ∈ C.mem (3 + 1))
    (hnz : ∃ x : Fin (3 + 1) → Cube e, T (List.ofFn x) ≠ 0) :
    ∃ tt : Fin e → Bool → Bool → Bool → Bool → ℂ,
      (∀ x t y b : Cube e, T [x, t, y, b] = ∏ i, tt i (x i) (t i) (y i) (b i)) ∧
        ∀ i, IsFourMatchgate (walsh4 (tt i)) := by
  obtain ⟨Q, hQ, hev, hone, p, ops, κ, hp, hκ, hops, hrel⟩ := C.normalize_core 3 hT hnz
  exact four_product he (ProdMG.of_normalize hp hκ hops hrel (hC Q hQ hev hone))

end SymPlGH.Hardness.Sorted.Cycles
