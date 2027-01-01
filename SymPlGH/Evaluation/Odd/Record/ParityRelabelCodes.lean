module

public import SymPlGH.Evaluation.Odd.Record.ParityRelabel
public import SymPlGH.Evaluation.Odd.Record.PostfixLabels

/-!
# The codes of the labels with values

Lemma 15.24 (the pair is computed from the record).

The label `(g, ε)` with `ε ∈ ZMod m` is coded by `code g + d·ε` in `Fin (m d)` (`codeZ`; `codeP` at `m = 2`, the
parities). The labels with values of an expression (`relab`) differ from its labels only at the coupons, so their
codes token by token are the codes of the labels with `d·ε_c` added at the coupon numbered `c` (`postLabels_relab`),
the coupons numbered in the order of the tokens (`relG`, `relG_indexed`). The codes in the order of the labels are the
codes token by token gathered in the prefix order (`prefixLabels_eq_gather`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}

/-- **The code of a label with a value in `ZMod m`**: `code g + d·ε`. -/
def codeZ (m : ℕ) [NeZero m] (code : G ↪ Fin d) : G × Multiplicative (ZMod m) ↪ Fin (m * d) where
  toFun x := ⟨(code x.1).val + d * (Multiplicative.toAdd x.2).val, by
    have h1 := (code x.1).isLt
    have h2 : (Multiplicative.toAdd x.2).val + 1 ≤ m := ZMod.val_lt _
    have h3 : d * ((Multiplicative.toAdd x.2).val + 1) ≤ d * m := Nat.mul_le_mul_left _ h2
    rw [Nat.mul_add, Nat.mul_one] at h3
    rw [Nat.mul_comm m d]
    omega⟩
  inj' := by
    intro x y h
    simp only [Fin.mk.injEq] at h
    have hd : 0 < d := by have := (code x.1).isLt; omega
    have e1 : ((code x.1).val + d * (Multiplicative.toAdd x.2).val) / d = (Multiplicative.toAdd x.2).val := by
      rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (code x.1).isLt, Nat.zero_add]
    have e2 : ((code y.1).val + d * (Multiplicative.toAdd y.2).val) / d = (Multiplicative.toAdd y.2).val := by
      rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (code y.1).isLt, Nat.zero_add]
    have hv : (Multiplicative.toAdd x.2).val = (Multiplicative.toAdd y.2).val := by rw [← e1, ← e2, h]
    have hc : (code x.1).val = (code y.1).val := by rw [hv] at h; omega
    have h1 : x.1 = y.1 := code.injective (Fin.ext hc)
    have h2 : x.2 = y.2 := by
      apply Multiplicative.toAdd.injective
      exact ZMod.val_injective _ hv
    exact Prod.ext h1 h2

/-- The value of the code of a pair `(g, ζ)` is the code of `g` plus `d` times the value of `ζ`. -/
@[simp] theorem codeZ_val (m : ℕ) [NeZero m] (code : G ↪ Fin d) (x : G × Multiplicative (ZMod m)) :
    (codeZ m code x).val = (code x.1).val + d * (Multiplicative.toAdd x.2).val := rfl

/-- **The code of a label with a parity**: `code g + d·ε`. -/
abbrev codeP (code : G ↪ Fin d) : G × Multiplicative (ZMod 2) ↪ Fin (2 * d) := codeZ 2 code

/-- Reader bounds by `d` give reader bounds by `m d`. -/
theorem hr_z (m : ℕ) [NeZero m] (hr : ∀ a, readers a ≤ d) : ∀ a, readers a ≤ m * d := fun a => by
  have h1 := hr a
  have h2 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have h3 : 1 * d ≤ m * d := Nat.mul_le_mul_right _ h2
  omega

/-- Reader bounds by `d` give reader bounds by `2 d`. -/
theorem hr_p (hr : ∀ a, readers a ≤ d) : ∀ a, readers a ≤ 2 * d := fun a => by have := hr a; omega

/-- The number of coupon tokens of a token word. -/
def cnt0 (ts : List ExprToken) : ℕ := (ts.filter fun t => t.1 = 0).length

/-- **The codes of the labels with values, token by token**: the coupon numbered `c` gets `d·ε_c` added. -/
def relG (d : ℕ) {m : ℕ} (eps : ℕ → Multiplicative (ZMod m)) : ℕ → List (ExprToken × List ℕ) → List (List ℕ)
  | _, [] => []
  | c, x :: rest => (if x.1.1 = 0 then [x.2.getD 0 0 + d * (Multiplicative.toAdd (eps c)).val] else x.2) ::
      relG d eps (c + if x.1.1 = 0 then 1 else 0) rest

/-- **The codes in the order of the labels are the codes token by token in the prefix order.** -/
theorem prefixLabels_eq_gather (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {u v : List (Fin n)}
    (e : Expr S u v) (ℓ : Expr.Labels G readers e) :
    Expr.prefixLabels code hr e ℓ = (e.prefixIdx 0).map fun i => (Expr.postLabels code hr e ℓ).getD i [] := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Expr.prefix_align code hr e ℓ 0
  apply List.ext_getElem (by simp [h1, h2])
  intro k hk1 hk2
  obtain ⟨-, -, e1, -⟩ := h5 k (by simpa using hk2)
  simp only [Nat.sub_zero] at e1
  simp only [List.getElem_map, List.getD_eq_getElem?_getD, e1, List.getElem?_eq_getElem hk1, Option.getD_some]

end SymPlGH.Evaluation.Odd.Record
