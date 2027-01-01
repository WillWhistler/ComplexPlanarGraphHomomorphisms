module

public import SymPlGH.Decision.Branch.PowerSums

/-!
# The finite test of the case (Lemma 45.1(a))

All moments at odd degrees of a twin class with `t` colours vanish if and only if those at the
odd degrees below `2t` do (`oddMoments_vanish_iff_below`): the power sums of `t` complex
numbers at odd exponents are determined by those below `2t` (`oddPowerSum_eq_zero`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Branch

open scoped BigOperators

/-- **Lemma 45.1(a), the finite test.** For `t` complex numbers `z_i` (the phases of the colours
of a twin class), `∑ᵢ zᵢⁿ = 0` at every odd `n` if and only if it holds at every odd `n < 2t`. -/
theorem oddMoments_vanish_iff_below {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    (∀ n, Odd n → ∑ i, z i ^ n = 0) ↔
      ∀ n, Odd n → n < 2 * Fintype.card ι → ∑ i, z i ^ n = 0 :=
  ⟨fun h n hn _ => h n hn, fun h _ hn => oddPowerSum_eq_zero z h hn⟩

end SymPlGH.Decision.Branch
