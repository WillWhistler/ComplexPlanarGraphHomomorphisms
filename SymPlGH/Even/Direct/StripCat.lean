module

public import SymPlGH.Even.Direct.PassageTable

/-!
# The passage of a concatenated word

Theorem 14.1 and Lemma 14.11 (a composite
stem passage on a word `V`). The block of the passage of a concatenation `u v` is the sequential
product of the blocks of `u` and of `v`: the strand crosses `u` first, then `v`,

  `h^{u v}_{j i}(y'_u y'_v, y_u y_v) = Σ_k h^u_{k i}(y'_u, y_u) h^v_{j k}(y'_v, y_v)`.

So one strip on the concatenated word of a bundle is the chain of the strips of its parts.

* `wordBlock_append`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- **The passage of a concatenated word is sequential** (Theorem 14.1). -/
theorem wordBlock_append {K : Type} [CommRing K] (n : ℕ) (h : Blocks K) (v : Word) (j : ℕ) (y'v yv : List ℕ) :
    ∀ (u : Word) (i : ℕ) (y'u yu : List ℕ), i < n → y'u.length = u.length → yu.length = u.length →
      wordBlock n h (u ++ v) j i (y'u ++ y'v) (yu ++ yv) =
        ∑ k : Fin n, wordBlock n h u k.val i y'u yu * wordBlock n h v j k.val y'v yv
  | [], i, y'u, yu, hi, l', l => by
      have e' : y'u = [] := List.eq_nil_of_length_eq_zero l'
      have e : yu = [] := List.eq_nil_of_length_eq_zero l
      subst e'; subst e
      simp only [List.nil_append,wordBlock,ite_mul,one_mul,zero_mul]
      rw [Finset.sum_eq_single ⟨i,hi⟩ (fun k _ hk => by
        have : k.val ≠ i := fun e => hk (Fin.ext e)
        simp [this]) (by simp)]
      simp
  | x :: u, i, y'u, yu, _, l', l => by
      obtain ⟨a',r',rfl⟩ : ∃ a' r', y'u = a' :: r' := by
        cases y'u with
        | nil => simp at l'
        | cons a' r' => exact ⟨a',r',rfl⟩
      obtain ⟨a,r,rfl⟩ : ∃ a r, yu = a :: r := by
        cases yu with
        | nil => simp at l
        | cons a r => exact ⟨a,r,rfl⟩
      simp only [List.length_cons,Nat.add_right_cancel_iff] at l' l
      simp only [List.cons_append,wordBlock]
      simp only [wordBlock_append n h v j y'v yv u _ r' r (Fin.is_lt _) l' l,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring

end SymPlGH.Record.Direct
