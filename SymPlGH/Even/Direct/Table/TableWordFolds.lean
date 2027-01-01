module

public import SymPlGH.Evaluation.Odd.Record.Expression
public import SymPlGH.Even.Direct.StripCat

/-!
# The list-1 table coupons as folds of letter coupons

Lemma 14.13 (the transport `β_(X,M): X ⊗ M → N ⊗ X` of a current through a whole old word,
letter by letter), Theorem 14.1 (the passage of a word is the ordered composite of the passages of its letters).
The transport through `x :: X` first passes the current through `X` (it enters on the right) and then through
`x`; the running current is `trW X M`. The fold is a function of the word. Its entries are given by the
explicit recursion `transportEntry` (`mapRep_transportFold`, in TableWordFoldReps), the one-letter fold has the entries of its letter
coupon (`transportEntry_single`), and the entries at a concatenation are the contraction of the entries at the
two parts over the running current between them (`transportEntry_append`).

* `trW`, `transportLeaf`, `transportFold`, `transportEntry`.
* `transportEntry_single`, `transportEntry_append`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

section Transport

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ)

/-- The running current: the current `M` transported through the word `X`, letter by letter from the right. -/
def trW : Word → ℕ → ℕ
  | [], M => M
  | x :: X, M => tr x (trW X M)

/-- Transporting along a concatenation transports along the second part first. -/
theorem trW_append (X₁ X₂ : Word) (M : ℕ) : trW tr (X₁ ++ X₂) M = trW tr X₁ (trW tr X₂ M) := by
  induction X₁ with
  | nil => rfl
  | cons x X ih => simp only [List.cons_append, trW, ih]

variable (tp : Letter → ℕ → Fin S.coupons)
  (tin : ∀ x M, S.input (tp x M) = [lo x, cl M]) (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x])

/-- The coupon of the transport of the current `M` through one letter, on `[x, M] → [N, x]`. -/
def transportLeaf (x : Letter) (M : ℕ) : SymPlGH.Evaluation.Odd.Record.Expr S [lo x, cl M] [cl (tr x M), lo x] :=
  tout x M ▸ tin x M ▸ SymPlGH.Evaluation.Odd.Record.Expr.coupon (tp x M)

/-- **The transport of a current through a word** (for Lemma 14.13): the fold of the letter transports, the current
passing the last letter first. -/
def transportFold : (X : Word) → (M : ℕ) → SymPlGH.Evaluation.Odd.Record.Expr S (X.map lo ++ [cl M]) (cl (trW tr X M) :: X.map lo)
  | [], M => SymPlGH.Evaluation.Odd.Record.Expr.id [cl M]
  | x :: X, M => SymPlGH.Evaluation.Odd.Record.Expr.comp
      (u := [lo x] ++ (X.map lo ++ [cl M])) (v := [lo x] ++ (cl (trW tr X M) :: X.map lo))
      (w := [cl (tr x (trW tr X M)), lo x] ++ X.map lo)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo x]) (v := [lo x]) (u' := X.map lo ++ [cl M])
        (v' := cl (trW tr X M) :: X.map lo) (SymPlGH.Evaluation.Odd.Record.Expr.id [lo x]) (transportFold X M))
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo x, cl (trW tr X M)]) (v := [cl (tr x (trW tr X M)), lo x])
        (u' := X.map lo) (v' := X.map lo)
        (transportLeaf lo cl tr tp tin tout x (trW tr X M)) (SymPlGH.Evaluation.Odd.Record.Expr.id (X.map lo)))

variable {K : Type} [CommRing K] (dim : Fin n → ℕ)

/-- The entries of the transport through a word on index lists: output `n :: o` (the new current, then the
letters), input `i` (the letters, then the current). -/
def transportEntry (leafE : Letter → ℕ → List ℕ → List ℕ → K) : Word → ℕ → List ℕ → List ℕ → K
  | [], _, o, i => if o = i then 1 else 0
  | x :: X, M, o, i =>
      match o, i with
      | n :: a' :: o', a :: i' =>
          ∑ m : Fin (dim (cl (trW tr X M))), leafE x (trW tr X M) [n, a'] [a, m.val] *
            transportEntry leafE X M (m.val :: o') i'
      | _, _ => 0

variable {dim}

/-- **The one-letter transport has the entries of its letter coupon.** -/
theorem transportEntry_single (leafE : Letter → ℕ → List ℕ → List ℕ → K) (x : Letter) (M : ℕ)
    (n a' a m : ℕ) (hm : m < dim (cl M)) :
    transportEntry cl tr dim leafE [x] M [n, a'] [a, m] = leafE x M [n, a'] [a, m] := by
  simp only [transportEntry, trW, List.cons.injEq, and_true]
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro b _ hb
    have : ¬ b.val = m := fun e => hb (Fin.ext e)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The transport at a concatenation** (Section 14): the contraction of the transports through the two parts
over the running current between them. -/
theorem transportEntry_append (leafE : Letter → ℕ → List ℕ → List ℕ → K) (X₂ : Word) (M : ℕ) (o₂ i₂ : List ℕ) :
    ∀ (X₁ : Word) (n : ℕ) (o₁ i₁ : List ℕ), n < dim (cl (trW tr X₁ (trW tr X₂ M))) →
      o₁.length = X₁.length → i₁.length = X₁.length →
      transportEntry cl tr dim leafE (X₁ ++ X₂) M (n :: (o₁ ++ o₂)) (i₁ ++ i₂) =
        ∑ m : Fin (dim (cl (trW tr X₂ M))),
          transportEntry cl tr dim leafE X₁ (trW tr X₂ M) (n :: o₁) (i₁ ++ [m.val]) *
            transportEntry cl tr dim leafE X₂ M (m.val :: o₂) i₂
  | [], n, o₁, i₁, hn, ho, hi => by
      rw [List.eq_nil_of_length_eq_zero ho, List.eq_nil_of_length_eq_zero hi]
      simp only [List.nil_append, transportEntry, trW, List.cons.injEq, and_true] at hn ⊢
      rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro b _ hb
        have : ¬ n = b.val := fun e => hb (Fin.ext e.symm)
        simp [this]
      · simp
  | x :: X₁, n, o₁, i₁, hn, ho, hi => by
      obtain ⟨a', o₁, rfl⟩ : ∃ a' o, o₁ = a' :: o := by
        cases o₁ with
        | nil => simp at ho
        | cons a' o => exact ⟨a', o, rfl⟩
      obtain ⟨a, i₁, rfl⟩ : ∃ a i, i₁ = a :: i := by
        cases i₁ with
        | nil => simp at hi
        | cons a i => exact ⟨a, i, rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at ho hi
      simp only [List.cons_append, transportEntry]
      rw [trW_append tr X₁ X₂ M]
      have ih := fun (m : Fin (dim (cl (trW tr X₁ (trW tr X₂ M))))) =>
        transportEntry_append leafE X₂ M o₂ i₂ X₁ m.val o₁ i₁ m.isLt ho hi
      simp only [ih, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

end Transport

section Strip

variable {n : ℕ} {S : CouponSignature n} (r : Fin n) (lo : Letter → Fin n) (rp : Letter → Fin S.coupons)
  (hin : ∀ x, S.input (rp x) = [r, lo x]) (hout : ∀ x, S.output (rp x) = [lo x, r])

variable {K : Type} [CommRing K] (dim : Fin n → ℕ)

end Strip

end SymPlGH.Record.Direct
