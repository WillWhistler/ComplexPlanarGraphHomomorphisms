module

public import SymPlGH.Hardness.Ordinary.TraceExpansion

/-!
# Lemma 38.7 in full

`flat_elimination_full`: the sum of all values of a table whose nonzero values are units of `R`
and whose partial sums have torsion ratios is zero or a unit of `R`; the numbers whose inverses
are asked of `R` form a finite set, which depends on the field and on `|S|` only.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH
open scoped BigOperators

/-- The set of flat generators depends on the alphabet only through its size. -/
theorem flatGenerators_eq_of_card_eq (K : Type) [Field K] [NumberField K] (A B : Type) [Fintype A]
    [Fintype B] (hAB : Fintype.card A = Fintype.card B) :
    flatGenerators K A = flatGenerators K B := by
  have key : ∀ (A B : Type) [Fintype A] [Fintype B], A ≃ B →
      flatGenerators K A ⊆ flatGenerators K B := by
    intro A B _ _ e w hw
    rcases hw with h | ⟨f, hf, hs, rfl⟩
    · exact Or.inl h
    · refine Or.inr ⟨f ∘ e.symm, fun b => hf _, ?_, ?_⟩
      · rwa [Function.comp_def, Fintype.sum_equiv e.symm (fun b => f (e.symm b)) f (fun _ => rfl)]
      · rw [Function.comp_def, Fintype.sum_equiv e.symm (fun b => f (e.symm b)) f (fun _ => rfl)]
  obtain ⟨e⟩ := Fintype.card_eq.mp hAB
  exact (key A B e).antisymm (key B A e.symm)

/-- **Lemma 38.7 (sums that keep units), in full.** Let `K` be a number field, `A` a finite set
and `R` a subring of `K` that contains the roots of unity of `K` and the inverses of all nonzero
sums of at most `|A|` roots of unity of `K`. If every nonzero value of `F : A^k → K` is a unit
of `R` and `F` and its partial sums have torsion ratios, then the sum of all values of `F` is
zero or a unit of `R`. The numbers whose inverses are asked of `R` are finitely many, and they
depend on `K` and `|A|` only. -/
theorem flat_elimination_full (K : Type) [Field K] [NumberField K] (A : Type) [Fintype A] :
    (∀ (R : Subring K), flatGenerators K A ⊆ R →
      ∀ (k : ℕ) (F : (Fin k → A) → K), (∀ x, F x ≠ 0 → IsRingUnit R (F x)) → ChainTorsion k F →
        (∑ x, F x) = 0 ∨ IsRingUnit R (∑ x, F x)) ∧
    (flatGenerators K A).Finite ∧
    (∀ (B : Type) [Fintype B], Fintype.card A = Fintype.card B →
      flatGenerators K A = flatGenerators K B) := by
  refine ⟨fun R hR k F hu hc => ?_, flatGenerators_finite, fun B _ h =>
    flatGenerators_eq_of_card_eq K A B h⟩
  by_cases h0 : (∑ x, F x) = 0
  · exact Or.inl h0
  · exact Or.inr (flat_elimination_core hR k F hu hc h0)

/-- **Lemma 38.7 (sums that keep units).** The printed statement: `flat_elimination_full`. -/
alias flat_elimination := flat_elimination_full

end SymPlGH.Hardness.Ordinary
