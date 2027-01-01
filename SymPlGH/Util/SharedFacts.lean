module

public import Mathlib

/-! General facts about Mathlib objects that several directories of the library use. -/

@[expose] public section

namespace SymPlGH.Shared

section
open Matrix
open scoped Kronecker

theorem append_append_comp_cast {a b c : ℕ} {T : Type*} (x : Fin a → T) (y : Fin b → T) (z : Fin c → T) :
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc a b c).symm = Fin.append x (Fin.append y z) := by
  rw [Fin.append_assoc]
  rfl

end

section

theorem bits_of_ne {n : ℕ} (h : n ≠ 0) : n.bits = decide (n % 2 = 1) :: (n / 2).bits := by
  have e : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
    rw [Nat.bit_val]
    by_cases hn : n % 2 = 1 <;> simp [hn] <;> omega
  conv_lhs => rw [← e]
  refine Nat.bits_append_bit _ _ fun h0 => ?_
  simp only [decide_eq_true_eq]
  omega

end

section
open scoped BigOperators

theorem booleanBit_zero_or_one (bit : ZMod 2) :
    bit = 0 ∨ bit = 1 := by
  have hval : bit.val = 0 ∨ bit.val = 1 := by
    have hlt := ZMod.val_lt bit
    omega
  rcases hval with hval | hval
  · left
    rw [← ZMod.natCast_zmod_val bit, hval]
    rfl
  · right
    rw [← ZMod.natCast_zmod_val bit, hval]
    rfl

end

section
open scoped BigOperators Matrix

theorem eq_one_of_pos_of_finOrder {r : ℝ} (hr : 0 < r) (h : IsOfFinOrder (r : ℂ)) : r = 1 := by
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have : r ^ k = 1 := by exact_mod_cast hpow
  exact (pow_eq_one_iff_of_nonneg hr.le hk.ne').mp this

end

section
open CategoryTheory
open scoped ComplexOrder

theorem eq_re_of_nonneg {z : ℂ} (h : 0 ≤ z) : z = (z.re : ℂ) := by
  obtain ⟨_, him⟩ := Complex.nonneg_iff.mp h
  exact Complex.ext rfl (by simp [← him])

end

section
open scoped Classical BigOperators

theorem exists_integerCharacter_of_nontorsion
    {G : Type} [CommGroup G] [Group.FG G] (x : G) (free : ¬ IsOfFinOrder x) :
    ∃ f : G →* Multiplicative ℤ, f x ≠ 1 := by
  obtain ⟨ι, J, fintypeI, fintypeJ, prime, hprime, power, ⟨split⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let : Fintype ι := fintypeI
  let : Fintype J := fintypeJ
  let : ∀ i : ι, NeZero (prime i ^ power i) := fun i => ⟨pow_ne_zero _ (hprime i).ne_zero⟩
  let T := (i : ι) → Multiplicative (ZMod (prime i ^ power i))
  let : Finite T := inferInstanceAs (Finite ((i : ι) → Multiplicative (ZMod (prime i ^ power i))))
  have coordinates : (split x).1 ≠ 1 := by
    intro zero
    have torsion : IsOfFinOrder (split x).2 := isOfFinOrder_of_finite _
    have image := (MonoidHom.inr (J → Multiplicative ℤ) T).isOfFinOrder torsion
    have equal : MonoidHom.inr (J → Multiplicative ℤ) T (split x).2 = split x :=
      Prod.ext zero.symm rfl
    rw [equal] at image
    exact free ((Function.Injective.isOfFinOrder_iff (f := split.toMonoidHom) split.injective).mp image)
  obtain ⟨j, different⟩ : ∃ j : J, (split x).1 j ≠ 1 := by
    by_contra absent
    push Not at absent
    exact coordinates (funext absent)
  let f := (Pi.evalMonoidHom (fun _ : J => Multiplicative ℤ) j).comp
    ((MonoidHom.fst (J → Multiplicative ℤ) T).comp split.toMonoidHom)
  exact ⟨f, different⟩

end

section
open scoped Classical BigOperators

theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

end

section

theorem find?_congr_mem {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
      rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
        find?_congr_mem fun x hx => h x (List.mem_cons_of_mem a hx)]

end

section

theorem foldl_and_eq_all (l : List Bool) : l.foldl (fun a v => a && v) true = l.all id := by
  have : ∀ (c : Bool) (l : List Bool), l.foldl (fun a v => a && v) c = (c && l.all id) := by
    intro c l
    induction l generalizing c with
    | nil => simp
    | cons x l ih => rw [List.foldl_cons, ih]; simp [Bool.and_assoc]
  rw [this]
  simp

end

section
open Matrix

theorem if_false_of' {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [h]

end

section
open Matrix

theorem if_true_of' {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

end

section
open scoped BigOperators Matrix

theorem isAlgebraic_of_torsion {z : ℂ} (h : ∃ k, 0 < k ∧ z ^ k = 1) : IsAlgebraic ℚ z := by
  obtain ⟨k, hk, hz⟩ := h
  exact IsAlgebraic.of_pow hk (by rw [hz]; exact isAlgebraic_one)

end

section
open Matrix Polynomial
open scoped BigOperators

theorem isAlgebraic_star {z : ℂ} (h : IsAlgebraic ℚ z) : IsAlgebraic ℚ (star z) :=
  h.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom

end

section
open scoped ComplexConjugate BigOperators

theorem isOfFinOrder_of_map {K : Type} [Field K] (ι : K →+* ℂ) {z : K}
    (h : IsOfFinOrder (ι z)) : IsOfFinOrder z := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ι.injective (by rw [map_pow, hp, map_one])⟩

end

section
open CategoryTheory

theorem ite_of {α : Sort*} {p : Prop} [Decidable p] (h : p) (a b : α) : (if p then a else b) = a := by
  simp [h]

end

section
open Matrix
open scoped Kronecker

theorem ite_of_2 {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

end

section
open CategoryTheory

theorem ite_of_not {α : Sort*} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  simp [h]

end

section
open Matrix
open scoped Kronecker

theorem ite_of_not_2 {α : Type} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [h]

end

section
open scoped BigOperators Matrix Kronecker

theorem listGetD_append_right {α : Type} (l l' : List α) (d : α) (j : ℕ) :
    (l ++ l').getD (l.length + j) d = l'.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  congr 2
  omega

end

section
open scoped BigOperators

theorem map_getD_range (l : List ℕ) : (List.range l.length).map (fun i => l.getD i 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem?_eq_getElem h2]

end

section
open Primrec

theorem primrec_factorial : Primrec Nat.factorial := by
  have h := nat_rec₁ (f := fun n acc => (n + 1) * acc) 1 (nat_mul.comp (succ.comp fst) snd).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

end

section

theorem primrec₂_natPow :
    Primrec₂ fun base exponent : ℕ => base ^ exponent :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

end

section
open CategoryTheory Matrix

theorem ptSum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end

section
open scoped BigOperators

theorem size_mul_le' (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    simp
  · apply Nat.size_le.mpr
    calc a * b < 2 ^ Nat.size a * b := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) hb
      _ ≤ 2 ^ Nat.size a * 2 ^ Nat.size b := Nat.mul_le_mul_left _ (Nat.lt_size_self b).le
      _ = 2 ^ (Nat.size a + Nat.size b) := (pow_add 2 _ _).symm

end

section
open Matrix Module
open scoped BigOperators ComplexOrder

theorem star_dotProduct_self_ne_zero {Y : Type*} [Fintype Y] {v : Y → ℂ} (hv : v ≠ 0) : star v ⬝ᵥ v ≠ 0 := by
  intro h
  exact hv (dotProduct_star_self_eq_zero.mp h)

end

section
open CategoryTheory
open Finset

theorem star_ite_one_zero (p : Prop) [Decidable p] : star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split <;> simp

end

section

theorem zip_map_self {α β γ : Type} (f : α → β) (g : α → γ) :
    ∀ l : List α, (l.map f).zip (l.map g) = l.map fun j => (f j, g j)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zip_cons_cons, zip_map_self f g l]

end

end SymPlGH.Shared
