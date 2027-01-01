module

public import SymPlGH.Structure.Grid.Align
public import SymPlGH.Structure.Characters.Law

/-!
# The Grid theorem from its inputs

See Theorem 24.2: the symmetric grid of an ordinary
edge from the sorted structure of its restriction (the grid of Theorem 22.8 as a `CrossGrid`),
the probe conclusions of Theorem 23.3 on the row shore, and the alignment input
of Lemma 24.1: the two word partitions agree up to a permutation `π`, and the word
matrix `U(s,u) = c ∏ z_j^{s_j ⊕ (π u)_j}` of the positive point `N` (with
`z_j > 0`) is, by Lemma 21.5 applied to the ordinary word palette `{T, U}`, a
positive grid `U₀ ∏ ρ_j^{s_j ⊕ u_j}` in the same coordinates with `ρ_j ≠ 1`.
The forward reduction is then `SymmetricGrid.homSum_factor`.
-/

@[expose] public section

namespace SymPlGH.Structure.Grid

open SymPlGH.Structure SymPlGH.Structure.Characters

/-- **Theorem 24.2**, from the cross grid of the sorted restriction,
the character inputs on the rows and the alignment input of Lemma 24.1. -/
theorem symmetricGrid_of_cross {q : ℕ} {D : Fin q → Fin q → ℂ}
    (symm : ∀ x y, D x y = D y x) (G : CrossGrid D)
    (rows : ∀ n, FrameInputs (shoreProfile G.leftLabel G.leftWord G.leftPhase n))
    (cols : ∀ n, FrameInputs (shoreProfile G.rightLabel G.rightWord G.rightPhase n))
    (π : Word G.bits ≃ Word G.bits) (hπ : ∀ x, G.rightWord x = π (G.leftWord x))
    {c U₀ : ℝ} (hc : 0 < c) (hU₀ : 0 < U₀) (z ρ : Fin G.bits → ℝ) (zpos : ∀ j, 0 < z j)
    (ρpos : ∀ j, 0 < ρ j) (ρne : ∀ j, ρ j ≠ 1)
    (frame : ∀ s u, c * gridFactor z s (π u) = U₀ * gridFactor ρ s u) :
    Nonempty (SymmetricGrid D) := by
  obtain ⟨b₀, hb₀⟩ := exists_translation_of_grid π hc hU₀ z ρ zpos ρpos ρne frame
  obtain ⟨left, right, law⟩ := momentLaw_of_frames G rows cols
  exact symmetricGrid_of_aligned symm G b₀ (fun x => by rw [hπ, hb₀]) law

end SymPlGH.Structure.Grid
