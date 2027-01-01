module

public import SymPlGH.Structure.Characters.Law
public import SymPlGH.Structure.Cross.OrdinaryTranslation

/-!
# A moment is a character of the bit vector, index by index

Let `B` be a complete bipartite block whose problem is not `#P`-hard, in the
lifted form in which the separation theorem gives it the cross-grid
factorisation `B(x,y) = λ θ_x θ'_y A(a_x, b_y) ∏_ν κ_ν^{[s_ν(x) ≠ u_ν(y)]}`
(`CrossGrid`). The moment of the left class `(a,s)` at degree `n` is the sum
of the `n`th powers of the phases of its colours (`shoreProfile`).

For each index `a` and each degree `n`, the function `s ↦ M_{s,a}(n)` is
zero or a multiple of a sign character of the bit vector; likewise on the
right. The argument is by rank one: the probes make the rank-one binary
`f_a f_a^*` of tensor form, and a rank-one table of tensor form
has its left factor proportional to one character (`rankOne_character`).

* `profile_eq_zero_or_character_of_frames`: the identity, at one index, from
  the first probe conclusion.
* `crossGrid_leftMoment_character_of_probes`,
  `crossGrid_rightMoment_character_of_probes`: the identity on each shore of a
  cross grid with its probe conclusions.
* `exists_crossGrid_moment_character_of_not_hard`: the statement with the
  hardness hypothesis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Structure.Characters SymPlGH.Assembly
open scoped ComplexConjugate

/-- At one index, a profile whose rank-one binary `f_a f_a^*` is of tensor form
`⊗_j (α_j I + β_j J)` (the first probe conclusion) is zero or a multiple of a
sign character. -/
theorem profile_eq_zero_or_character_of_frames {m e : ℕ} (f : Fin m → Word e → ℂ)
    (H : FrameInputs f) (a : Fin m) :
    f a = 0 ∨ ∃ (h : Fin e → Bool) (c : ℂ), ∀ s, f a s = c * chi h s := by
  by_cases ha : f a = 0
  · exact Or.inl ha
  · right
    obtain ⟨c₀, α, β, hZ⟩ := H.first a ha
    have hg : (fun u => conj (f a u)) ≠ 0 := by
      intro h0
      apply ha
      funext u
      simpa using congrFun h0 u
    exact rankOne_character c₀ α β (f a) (fun u => conj (f a u)) hZ hg

/-- On the left shore of a cross grid with its probe conclusions, for each
index `a` and degree `n` the moment `s ↦ M_{s,a}(n)` is zero or a multiple of
a sign character of the bit vector. -/
theorem crossGrid_leftMoment_character_of_probes {l r : ℕ} {D : Fin l → Fin r → ℂ}
    (G : CrossGrid D) (probes : G.Probes) (n : ℕ) (a : Fin G.classes) :
    shoreProfile G.leftLabel G.leftWord G.leftPhase n a = 0 ∨
      ∃ (h : Fin G.bits → Bool) (c : ℂ), ∀ s,
        shoreProfile G.leftLabel G.leftWord G.leftPhase n a s = c * chi h s :=
  profile_eq_zero_or_character_of_frames _ (probes.1 n) a

/-- On the right shore of a cross grid with its probe conclusions, for each
index `b` and degree `n` the moment `u ↦ M'_{u,b}(n)` is zero or a multiple of
a sign character of the bit vector. -/
theorem crossGrid_rightMoment_character_of_probes {l r : ℕ} {D : Fin l → Fin r → ℂ}
    (G : CrossGrid D) (probes : G.Probes) (n : ℕ) (b : Fin G.classes) :
    shoreProfile G.rightLabel G.rightWord G.rightPhase n b = 0 ∨
      ∃ (h : Fin G.bits → Bool) (c : ℂ), ∀ u,
        shoreProfile G.rightLabel G.rightWord G.rightPhase n b u = c * chi h u :=
  profile_eq_zero_or_character_of_frames _ (probes.2 n) b

/-- **A moment is a character of the bit vector.** Let `B` be a lifted
complete bipartite block whose problem is not `#P`-hard. Then `B` has a
cross-grid factorisation in which, for each index `a` and every degree `n`,
the left moment `s ↦ M_{s,a}(n)` is zero or a multiple of a sign character of
the bit vector, and likewise each right moment. -/
theorem exists_crossGrid_moment_character_of_not_hard {l r : ℕ}
    (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (lifted : (EdgeProblem.sorted F B).Lifted)
    (notHard : ¬ IsTuringHard (EdgeProblem.sorted F B).member.2) :
    ∃ G : CrossGrid (EdgeProblem.sorted F B).entry,
      (∀ (n : ℕ) (a : Fin G.classes),
        shoreProfile G.leftLabel G.leftWord G.leftPhase n a = 0 ∨
          ∃ (h : Fin G.bits → Bool) (c : ℂ), ∀ s,
            shoreProfile G.leftLabel G.leftWord G.leftPhase n a s = c * chi h s) ∧
      ∀ (n : ℕ) (b : Fin G.classes),
        shoreProfile G.rightLabel G.rightWord G.rightPhase n b = 0 ∨
          ∃ (h : Fin G.bits → Bool) (c : ℂ), ∀ u,
            shoreProfile G.rightLabel G.rightWord G.rightPhase n b u = c * chi h u := by
  obtain ⟨G, probes⟩ := sortedGridInputs F B lifted notHard
  exact ⟨G, crossGrid_leftMoment_character_of_probes G probes,
    crossGrid_rightMoment_character_of_probes G probes⟩

end SymPlGH.Paper

end
