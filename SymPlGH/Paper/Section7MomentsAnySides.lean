module

public import SymPlGH.Paper.BipartiteMomentsTorsion
public import SymPlGH.Paper.Section7TorsionOneTwoAnySides

/-!
# Corollary 7.4, bipartite kind: the moments and the gadgets at one and two terminals on any sides

Let a bipartite twinned Hadamard matrix `Ψ` with a choice `T` have finite type. Then for each side
and each degree the nonzero moments of that side differ by roots of unity (Corollary 7.4(i)), and
every gadget with one terminal or with two terminals, on any sides, has a torsion value
(Corollary 7.4(iii)).

* `TwinnedHadamardBlock.moments_oneTwoTerminals_anySides`: the two clauses.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.TwinnedHadamardBlock

open PlanarCounting.Statement

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar}

/-- **Corollary 7.4, bipartite kind.** If a bipartite twinned Hadamard matrix has finite type,
then (i) for each side and each degree `d ≥ 0` the nonzero moments of that side differ by roots of
unity, and (iii) every gadget with one terminal or with two terminals, on any sides, has a torsion
value. -/
theorem moments_oneTwoTerminals_anySides (T : TwinnedHadamardBlock Ψ)
    (ft : FiniteTypeBlock (Matrix.of Ψ)) :
    (∀ (s : Fin 2) (d : ℕ), HasTorsionRatios fun a => T.sideMoment s a d) ∧
      (∀ (sides : Fin 1 → Fin 2), ∀ f ∈ blockGadgetValues (Matrix.of Ψ) sides,
        HasTorsionRatios f) ∧
      ∀ (sides : Fin 2 → Fin 2), ∀ f ∈ blockGadgetValues (Matrix.of Ψ) sides,
        HasTorsionRatios f :=
  ⟨T.sideMoment_hasTorsionRatios ft, (SymPlGH.Paper.FiniteTypeBlock.oneTwoTerminal_torsion ft).1,
    (SymPlGH.Paper.FiniteTypeBlock.oneTwoTerminal_torsion ft).2⟩

end SymPlGH.Paper.TwinnedHadamardBlock
