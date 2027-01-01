module

public import SymPlGH.Paper.QuadraticTwinsPrintedVR20

/-!
# Lemma 11.3(iii), the statement with twins, in full

Let `Γ` be a finite abelian group, `a` a map from a finite set of colours to `Γ`, `θ` a function on the colours with
roots of unity as values, `β` a function on `Γ × Γ` of absolute value one that is a character in each variable, and
`c` a number, such that for every `d ≥ 0` the moment `γ ↦ ∑_{a y = γ} θ(y)^d` is of the form (Q) on `Γ`. Then at each
number of terminals the values in the matrix `c θ(y) θ(z) β(a y, a z)` of the multigraphs with terminals lie on
finitely many lines; in particular this matrix has finite type. The finite type holds whether or not `β` is
symmetric, so in particular when it is.

* `lemma_11_quadType_iii_twins_printed`: both assertions in one statement.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.QuadraticPhase

open PlanarCounting.Statement SymPlGH.Paper
open scoped Classical

variable {Γ C : Type} [AddCommGroup Γ] [Fintype Γ] [Fintype C]

/-- **Lemma 11.3(iii), with twins, as printed.** Under the hypotheses of the lemma (phases `θ` roots of
unity, `β` of absolute value one and a character in each variable, every moment of the form (Q)): at each number of
terminals, with any repetition of terminals, the values in the matrix `c θ(y) θ(z) β(a y, a z)` of the multigraphs
with terminals (plane or not, loops allowed) whose inner vertices carry weights `w ∘ a`, `w` of the form (Q) on `Γ`,
lie on finitely many lines; and the matrix has finite type (in particular when `β` is symmetric). -/
theorem lemma_11_quadType_iii_twins_printed {a : C → Γ} {θ : C → ℂ}
    (hθ : ∀ y, ∃ k : ℕ, 0 < k ∧ θ y ^ k = 1) {β : Γ → Γ → ℂ} (hβ : IsUnitBichar β)
    (hμ : ∀ d, IsQuadraticMark (twinMoment a θ d)) (c : ℂ) :
    (∀ (n m : ℕ) (occ : Fin n → Fin m),
      ((fun T => Submodule.span ℂ {T}) '' (identifyTerminals occ ''
        weightedGadgetValuesAll (fun y z => c * θ y * θ z * β (a y) (a z))
          {f | ∃ w : Γ → ℂ, IsQuadraticMark w ∧ f = w ∘ a} m)).Finite) ∧
    FiniteType (Matrix.of fun y z => c * θ y * θ z * β (a y) (a z)) := by
  refine ⟨fun n m occ => finite_lines_twins_printed hθ hβ hμ c n m occ, ?_⟩
  choose k hk0 hk using hθ
  have hN : 0 < ∏ y, k y := Finset.prod_pos fun y _ => hk0 y
  have hφ : ∀ y, θ y ^ (∏ y, k y) = 1 := by
    intro y
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ y)
    rw [ht, pow_mul, hk, one_pow]
  exact finiteType_twins hN hφ hβ hμ c

end SymPlGH.Paper.QuadraticPhase
