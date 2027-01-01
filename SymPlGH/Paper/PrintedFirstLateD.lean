module

public import SymPlGH.Paper.OrderEightFamily.CoreTheorem
public import SymPlGH.Paper.OrderEightFamily.RowProductCounts

/-!
# Theorem 50.23 as one theorem

* `theorem_50_23_printed`: Theorem 50.23 (the twelve cores), with the labelling of the colours by
  bit vectors: colour `0` has the label `000`, two colours have the same label iff their rows are
  equal, and every label that occurs belongs to `n / m` colours.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstLate

open SymPlGH.Paper.OrderEightFamily

/-- In each of the twelve cores, two labels below the number of twin classes with the same row of
exponents are equal. -/
theorem twelveCores_labels_rows :
    ∀ p ∈ twelveCores, ∀ a < p.2, ∀ a' < p.2,
      (∀ c < p.2, coreBilinear p.1 a c = coreBilinear p.1 a' c) → a = a' := by
  decide

/-- At an order `n ≤ 8` divisible by `m`, every residue modulo `m` is the residue of `n / m`
colours. -/
theorem card_residue_class :
    ∀ n ≤ 8, ∀ m ≤ 8, m ∣ n → ∀ a < m,
      (Finset.univ.filter fun x : Fin n => x.val % m = a).card = n / m := by
  decide

/-- **Theorem 50.23 (the twelve cores).** Let `A` be a core of order `n ≤ 8` such that `A Δ A` and
`S Sᵀ` are torsion (`Δ` the diagonal of `A`, `S` its entrywise square). Then the colours can be
renumbered, fixing `0`, so that `A(x, y) = i^(q(x, y))` for one of the twelve cores `(b, m)`,
the colour `x` carrying the label `x mod m`, a vector of three bits; the colour `0` has the label
`000`, two colours have the same label iff their rows are equal, and every label that occurs
belongs to `n / m` colours. -/
theorem theorem_50_23_printed :
    ∀ {n : ℕ} [NeZero n], n ≤ 8 → ∀ K : Matrix (Fin n) (Fin n) ℂ, IsCore K →
      SymPlGH.HasTorsionRatios (loopPathValue K) → SymPlGH.HasTorsionRatios (doublePathValue K) →
      ∃ b m, (b, m) ∈ twelveCores ∧ m ∣ n ∧ ∃ σ : Equiv.Perm (Fin n), σ 0 = 0 ∧
        (∀ x y, K (σ x) (σ y) = canonicalCore b m n x y) ∧
        (∀ x x' : Fin n, (∀ z, K (σ x) z = K (σ x') z) ↔ x.val % m = x'.val % m) ∧
        ∀ a < m, (Finset.univ.filter fun x : Fin n => x.val % m = a).card = n / m := by
  intro n _ h8 K hK h1 h2
  obtain ⟨b, m, hbm, hmn, σ, hσ0, hσ⟩ := coreClassification h8 K hK h1 h2
  have hn0 : n ≠ 0 := NeZero.ne n
  have hmle : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hmn
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; exact hn0 (Nat.eq_zero_of_zero_dvd hmn)
  refine ⟨b, m, hbm, hmn, σ, hσ0, hσ, fun x x' => ?_, fun a ha =>
    card_residue_class n h8 m (hmle.trans h8) hmn a ha⟩
  constructor
  · intro h
    refine twelveCores_labels_rows (b, m) hbm _ (Nat.mod_lt _ hm0) _ (Nat.mod_lt _ hm0) fun c hc => ?_
    have e := h (σ ⟨c, lt_of_lt_of_le hc hmle⟩)
    rw [hσ, hσ] at e
    have e' := RowProducts.cpow_injective e
    simpa [Nat.mod_eq_of_lt hc] using e'
  · intro h z
    obtain ⟨w, rfl⟩ := σ.surjective z
    rw [hσ, hσ]
    show ofExponents (fun x y : Fin n => coreBilinear b (x.val % m) (y.val % m)) x w =
      ofExponents (fun x y : Fin n => coreBilinear b (x.val % m) (y.val % m)) x' w
    simp only [ofExponents, h]

end SymPlGH.Paper.PrintedFirstLate
