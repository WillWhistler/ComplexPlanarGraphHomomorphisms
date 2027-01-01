module

public import SymPlGH.Paper.LinearTestNecessity

/-!
# The linear test at a positive even integer and a period (Theorem 41.3)

Let `N` be a positive even integer and let `D` be a twinned Hadamard matrix with entries in
`ℚ(ζ_N)`. The synchronised power, the map `pw` and the head–tail differences are formed with the
exponents of `N` (`mixedExp N`), and `ℓ` is a period of a choice for `D`; the two numbers need
not be equal.

* `EdgeProblem.ContainsPowersAt N ℓ V`: for the value `f` of every connected gadget of `D` with
  two distinct left terminals of degree `ℓ`, the values of `f` lie in `ℚ(ζ_N)` and the space `V`
  of tensors of the power at `N` contains a nonzero multiple of `pw(f)` or of its complex
  conjugate.
* `frt_of_linearTest_at`: **Theorem 41.3(a)** at `N` and `ℓ`.
* `linearTest`: **Theorem 41.3**, both halves, with the entries of `D` in `ℚ(ζ_N)`. The scalar
  of `D` is not used.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.DoubleSearch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic
open SymPlGH.Decision.Replica SymPlGH.Assembly SymPlGH.FiniteType SymPlGH

/-- **A space containing the powers**, the power formed at `N` and the gadgets of degree `ℓ`: for
the value `f` of every connected gadget with two distinct left terminals of degree exactly `ℓ`,
the values of `f` lie in `ℚ(ζ_N)` and the space contains a nonzero multiple of `pw(f)` or of its
complex conjugate. -/
def _root_.SymPlGH.Assembly.EdgeProblem.ContainsPowersAt (S : EdgeProblem) (N ℓ : ℕ)
    (V : Submodule ℂ (PowerTensor N)) : Prop :=
  ∀ τ, S.ExactValue ℓ τ → ∃ f : ℕ × ℕ → cycField N, (∀ z, (f z : ℂ) = τ z) ∧
    ∃ c : ℂ, c ≠ 0 ∧ (c • syncPower N f ∈ V ∨ c • (fun w => star (syncPower N f w)) ∈ V)

/-- **Theorem 41.3(a), the soundness of the linear test**, at a positive even integer `N` and a
period `ℓ` of a choice for `D`: let `V` be a space of tensors at two terminals of the
synchronised power at `N` on which every head–tail difference vanishes. If, for the value `f` of
every connected gadget of `D` with two distinct left terminals of degree `ℓ`, the space `V`
contains a nonzero multiple of `pw(f)` or of its complex conjugate, then `D` has finite type. -/
theorem frt_of_linearTest_at {S : EdgeProblem} {N ℓ : ℕ} (hN : 0 < N) (hE : Even N)
    (hℓ : S.IsPeriod ℓ) {V : Submodule ℂ (PowerTensor N)} (hV : HeadTailVanish S.rows N V)
    (hc : S.ContainsPowersAt N ℓ V) : S.FRT := by
  rw [S.frt_iff_exactFlat_of_isPeriod hℓ]
  cases S with
  | ordinary P =>
    change OrdinaryExactFlat (Matrix.of P.interaction.table) ℓ
    intro t ht
    obtain ⟨f, hf, c, hc0, hm⟩ := hc _ ⟨t, ht, fun _ => rfl⟩
    refine hasTorsionRatios_of_syncPower P.field.complexEmbedding hN hE
      (fun a b => t a b) f (fun a b => by rw [hf]; simp) ?_
    intro x y hx hy
    exact syncPower_headTail hV hc0 hm hx hy
  | sorted F B =>
    change SortedExactFlat (Matrix.of B) ℓ
    intro t ht
    obtain ⟨f, hf, c, hc0, hm⟩ := hc _ ⟨t, ht, fun _ => rfl⟩
    refine hasTorsionRatios_of_syncPower F.complexEmbedding hN hE
      (fun a b => t a b) f (fun a b => by rw [hf]; simp) ?_
    intro x y hx hy
    exact syncPower_headTail hV hc0 hm hx hy

/-- **Theorem 41.3 (the linear test).** Let `N` be a positive even integer, let `D` (the edge
problem `S`) be a twinned Hadamard matrix with entries in `ℚ(ζ_N)`, let the synchronised power,
the map `pw` and the head–tail differences be formed with the exponents of `N`, let `ℓ` be a
period of a choice for `D`, and let the tensors be functions of two tuples of left colours.

* (a) (Soundness.) If a space `V` of such tensors, on which every head–tail difference
  vanishes, contains for the value `f` of every connected gadget of `D` with two distinct left
  terminals of degree `ℓ` a nonzero multiple of `pw(f)` or of its complex conjugate, then `D`
  has finite type.
* (b) (Necessity.) If `D` has finite type, then for the value `f` of every gadget of `D` with two
  left terminals, a table over `ℚ(ζ_N)`, every head–tail difference vanishes at `pw(f)`.

The statement holds whatever the scalar of `D`. -/
theorem linearTest {S : EdgeProblem} {N ℓ : ℕ} (hN : 0 < N) (hE : Even N)
    (hD : ∀ x y, S.entry x y ∈ cycField N) (hℓ : S.IsPeriod ℓ) :
    (∀ V : Submodule ℂ (PowerTensor N), HeadTailVanish S.rows N V →
      S.ContainsPowersAt N ℓ V → S.FRT) ∧
    (S.FRT → ∀ τ : ℕ × ℕ → ℂ, S.TwoLeftValue τ →
      ∃ f : ℕ × ℕ → cycField N, (∀ z, (f z : ℂ) = τ z) ∧ ∀ x y : ℕ × ℕ,
        syncPower N f (replicaHead (mixedPrefix N) x y) =
          syncPower N f (replicaTail (mixedPrefix N) x y)) :=
  ⟨fun _ hV hc => frt_of_linearTest_at hN hE hℓ hV hc,
    fun hS _ hτ => S.exists_headTail_of_frt hS hN hE hD hτ⟩

end SymPlGH.Paper.DoubleSearch
