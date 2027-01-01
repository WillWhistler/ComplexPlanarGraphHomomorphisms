module

public import SymPlGH.Evaluation.Odd.Chains.PtReadPinLocal

/-!
# A map identity read at a pin against a column (Lemma 15.17)

Lemma 15.17 (the reading of maps at the points of a reference), Lemma 15.17.

For an identity `a ≫ q ≫ i₁ = a ≫ i₂ ≫ c` of actual maps, read at a pin `t₀` against a column `G` fixed by `a`, a row
of `i₁ ≫`-after-`q` that is a row of `q`, and the column `G` carried by `i₂` to `H`: the row of `q` against `G` is the
row of `c` against `H` (`PtRead.rd_cable_col`). Columns that are products over a juxtaposition are summed by their
factors (`PtRead.sum_tens_mul_col`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

universe u v

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

namespace PtRead

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C) {X' : C}

/-- **A map identity read at a pin against a fixed column**: for `a ≫ q ≫ i₁ = a ≫ i₂ ≫ c`, `G` fixed by `a` at `t₀`,
the row `r` of `i₁` after `q` the row `r'` of `q`, and `i₂` carrying `G` to `H`, the row `r'` of `q` against `G` is the
row `r` of `c` against `H`. -/
theorem rd_cable_col {X Y W Z : C} {a : X ⟶ X} {q : X ⟶ Y} {i₁ : Y ⟶ Z} {i₂ : X ⟶ W} {c : W ⟶ Z}
    (ha : K.act a) (hq : K.act q) (hi₁ : K.act i₁) (hi₂ : K.act i₂) (hc : K.act c)
    (hmap : a ≫ q ≫ i₁ = a ≫ i₂ ≫ c) (t₀ : K.Pt) (G : K.ι X → ℂ)
    (colA : ∀ m, ∑ x, K.rd a (t₀, m) (t₀, x) * G x = G m) (r : K.ι Z) (r' : K.ι Y)
    (hrow : ∀ m, (K.rd i₁ * K.rd q) (t₀, r) (t₀, m) = K.rd q (t₀, r') (t₀, m)) (H : K.ι W → ℂ)
    (hcol : ∀ n, ∑ x, K.rd i₂ (t₀, n) (t₀, x) * G x = H n) :
    ∑ x, K.rd q (t₀, r') (t₀, x) * G x = ∑ n, K.rd c (t₀, r) (t₀, n) * H n := by
  have e := congrArg (fun M => ∑ x, M (t₀, r) (t₀, x) * G x) (congrArg K.rd hmap)
  rw [K.rd_comp ha (K.act_comp hq hi₁), K.rd_comp hq hi₁, K.rd_comp ha (K.act_comp hi₂ hc), K.rd_comp hi₂ hc]
    at e
  rw [K.mul_rd_col ha t₀, K.mul_rd_col ha t₀] at e
  simp only [colA, hrow] at e
  rw [e, K.mul_rd_col hi₂ t₀]
  simp only [hcol]

/-- **The row of a map after `q` that agrees with a row of a projection fixing `q` is the row of `q`.** -/
theorem rd_row_of_proj {Y Z : C} {q : X' ⟶ Y} {p : Y ⟶ Y} {i : Y ⟶ Z} (hq : K.act q) (hp : K.act p)
    (hrng : q ≫ p = q) (t₀ : K.Pt) (r : K.ι Z) (r' : K.ι Y)
    (hrow : ∀ n, K.rd i (t₀, r) (t₀, n) = K.rd p (t₀, r') (t₀, n)) (hi : K.act i) (m : K.ι X') :
    (K.rd i * K.rd q) (t₀, r) (t₀, m) = K.rd q (t₀, r') (t₀, m) := by
  have h1 := congrFun (congrFun (congrArg K.rd hrng) (t₀, r')) (t₀, m)
  rw [K.rd_comp hq hp] at h1
  rw [K.rd_mul_row hi, ← h1, K.rd_mul_row hp]
  exact Finset.sum_congr rfl fun n _ => by rw [hrow n]

/-- **A column that is a product over a juxtaposition is summed by its factors.** -/
theorem sum_tens_mul_col (X Z : C) (M : K.ι (X ⊗ Z) → ℂ) (ψ : K.ι X → ℂ) (φ : K.ι Z → ℂ) :
    ∑ x, M x * (ψ (K.tens X Z x).1 * φ (K.tens X Z x).2) = ∑ V, ∑ w, M (K.pt X Z V w) * (ψ V * φ w) := by
  rw [K.sum_tens X Z]
  simp only [K.tens_pt]

end PtRead

end SymPlGH.Evaluation.Odd.Chains
