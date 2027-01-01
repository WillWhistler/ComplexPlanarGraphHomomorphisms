module

public import SymPlGH.Decision.ReplicaDatum.OrdinaryMixed

/-!
# Two-mark sums of roots of unity over `ℚ(ζ_N)`

Lemma 41.2 (the neutral test can use `N = h` and the field `ℚ(ζ_h)`, while each stored nonzero phase is a
power of `ζ_m = ζ_h^2`, on which the action of `σ_{λ_i}` multiplies exponents modulo `m`; for a table `f` at
any typed boundary the replica table is `R_λ(f)(x_1,…,x_d) = ∏_i σ_{λ_i}(f(x_i))`) and Section 44 (each
nonzero phase is read in powers of the fixed primitive `h_2`th root, using the weighted sum of digit exponents
modulo `h_2`, and zeros are retained).

A two-mark sum whose edge has entries in `μ_N` and whose vertex weights are zero or in `μ_N` is the complex reading
of a table `g` over `ℚ(ζ_N)`, and for every exponent `a > 0` prime to `N` the twist `σ_a` of `g` reads the two-mark
sum at the `a`-th powers of the edge and of the weights (`gval_fieldRep`): on roots of unity and zero the twist is
the power (`cycTwist_root`, `cycTwist_rootOrZero`), and it passes through the sums and products of the two-mark sum
(`gval_twist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Arithmetic SymPlGH.Decision.ReplicaDatum

/-- **A two-mark sum of roots of unity is read from `ℚ(ζ_N)`, and its twists are the powered sums** (Lemma 41.2 and
Section 44): for an edge `W` with entries in `μ_N` and vertex weights in
`μ_N ∪ {0}`, the two-mark sum is the reading of a table `g` over `ℚ(ζ_N)`, and for every exponent `a > 0` prime to
`N` the twist `σ_a` of `g` reads the two-mark sum at the `a`-th powers of the edge and of the weights. -/
theorem gval_fieldRep {N : ℕ} (hN : 0 < N) {C V E : Type} [Fintype C] [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (W : C → C → ℂ) (hW : ∀ x y, W x y ^ N = 1)
    (wt : V → C → ℂ) (hwt : ∀ v x, wt v x = 0 ∨ wt v x ^ N = 1) :
    ∃ g : (Fin 2 → C) → cycField N, (∀ x, (g x : ℂ) = Negative.gval G (Matrix.of W) wt x) ∧
      ∀ a : ℕ, 0 < a → a.Coprime N → ∀ x, ((cycTwist N a (g x) : cycField N) : ℂ) =
        Negative.gval G (Matrix.of fun y z => W y z ^ a) (fun v c => wt v c ^ a) x := by
  let WF : Matrix C C (cycField N) := Matrix.of fun y z => ⟨W y z, mem_cycField hN (hW y z)⟩
  let wF : V → C → cycField N := fun v c => ⟨wt v c, mem_cycField_of_rootOrZero hN (hwt v c)⟩
  have hWF : ∀ y z, WF y z ^ N = 1 := fun y z => Subtype.ext (by
    rw [IntermediateField.coe_pow, IntermediateField.coe_one]
    exact hW y z)
  have hwF : ∀ v c, wF v c = 0 ∨ wF v c ^ N = 1 := fun v c => by
    rcases hwt v c with h | h
    · exact Or.inl (Subtype.ext h)
    · refine Or.inr (Subtype.ext ?_)
      rw [IntermediateField.coe_pow, IntermediateField.coe_one]
      exact h
  have hread : ∀ (M : Matrix C C (cycField N)) (u : V → C → cycField N) (x : Fin 2 → C),
      ((Negative.gval G M u x : cycField N) : ℂ) =
        Negative.gval G (Matrix.of fun y z => (M y z : ℂ)) (fun v c => (u v c : ℂ)) x := by
    intro M u x
    simp only [Negative.gval, IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_prod,
      Matrix.of_apply]
  refine ⟨fun x => Negative.gval G WF wF x, fun x => hread WF wF x, fun a ha hcop x => ?_⟩
  rw [← gval_twist, hread]
  congr 1
  · refine Matrix.ext fun y z => ?_
    simp only [Matrix.of_apply, Matrix.map_apply]
    rw [cycTwist_root hN hcop (hWF y z), IntermediateField.coe_pow]
    rfl
  · funext v c
    rw [cycTwist_rootOrZero hN hcop ha (hwF v c), IntermediateField.coe_pow]

end SymPlGH.Decision.Compile.Bal.OddPal
