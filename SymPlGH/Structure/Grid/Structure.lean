module

public import SymPlGH.Structure.Fields
public import SymPlGH.Structure.Grid.Theorem

/-!
# `GridStructure` from the three necessity inputs

Theorem 24.2, assembled from Theorems 22.8 and 23.3
and the alignment of Lemma 24.1:

* `SortedGridInputs`: at a nonhard lifted sorted edge, a cross grid (Section 22)
  together with the probe conclusions of Section 23 on both shores at every
  degree (`FrameInputs`, Section 23).
* `OrdinaryGridInputs`: at a nonhard lifted ordinary edge, the same for its
  sorted restriction (Section 24), and the alignment input of Lemma 24.1: the column
  words are the row words permuted by `π`, and the word matrix of the positive
  point, `c ∏ z_j^{s_j ⊕ (π u)_j}`, is by Theorem 21.8 a positive grid
  `U₀ ∏ ρ_j^{s_j ⊕ u_j}` in the same coordinates with `ρ_j ≠ 1`.

`gridStructure_of` proves `GridStructure` from these two
propositions. The deduction uses `momentLaw_of_frames` (Lemma 23.2),
`exists_translation_of_grid` (Lemma 24.1) and `symmetricGrid_of_aligned` (Section 23).
-/

@[expose] public section

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Structure.Characters

/-- The probe conclusions of Characters on both shores of a cross grid. -/
def _root_.SymPlGH.Structure.CrossGrid.Probes {l r : ℕ} {D : Fin l → Fin r → ℂ}
    (G : CrossGrid D) : Prop :=
  (∀ n, FrameInputs (shoreProfile G.leftLabel G.leftWord G.leftPhase n)) ∧
    ∀ n, FrameInputs (shoreProfile G.rightLabel G.rightWord G.rightPhase n)

/-- The alignment input of Lemma 24.1 at a cross grid. -/
def _root_.SymPlGH.Structure.CrossGrid.Aligned {l r : ℕ} {D : Fin l → Fin r → ℂ}
    (G : CrossGrid D) : Prop :=
  ∃ (π : Word G.bits ≃ Word G.bits) (c U₀ : ℝ) (z ρ : Fin G.bits → ℝ),
    (∀ x : Fin l, ∀ y : Fin r, x.val = y.val → G.rightWord y = π (G.leftWord x)) ∧
      0 < c ∧ 0 < U₀ ∧ (∀ j, 0 < z j) ∧ (∀ j, 0 < ρ j) ∧ (∀ j, ρ j ≠ 1) ∧
      ∀ s u, c * gridFactor z s (π u) = U₀ * gridFactor ρ s u

/-- Sections 22 and 23, sorted mode. -/
def SortedGridInputs : Prop :=
  ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
    (EdgeProblem.sorted F B).Lifted → ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
    ∃ G : CrossGrid (EdgeProblem.sorted F B).entry, G.Probes

/-- Section 24, ordinary mode. -/
def OrdinaryGridInputs : Prop :=
  ∀ {q : ℕ} (P : Presentation q),
    (EdgeProblem.ordinary P).Lifted → ¬ IsTuringHard P →
    ∃ G : CrossGrid (EdgeProblem.ordinary P).entry, G.Probes ∧ G.Aligned

/-- **For Theorem 24.2**: `GridStructure` from the necessity
inputs of Cross, Characters and the alignment. -/
theorem gridStructure_of (sorted : SortedGridInputs) (ordinary : OrdinaryGridInputs) :
    GridStructure := by
  intro D lifted notHard
  cases D with
  | ordinary P =>
      obtain ⟨G, ⟨rows, cols⟩, π, c, U₀, z, ρ, hπ, hc, hU₀, zpos, ρpos, ρne, frame⟩ :=
        ordinary P lifted notHard
      have symm : ∀ x y, (EdgeProblem.ordinary P).entry x y =
          (EdgeProblem.ordinary P).entry y x := by
        intro x y
        exact congrArg P.field.complexEmbedding (P.interaction.symmetric x y)
      exact symmetricGrid_of_cross symm G rows cols π (fun x => hπ x x rfl) hc hU₀ z ρ zpos
        ρpos ρne frame
  | sorted F B =>
      obtain ⟨G, rows, cols⟩ := sorted F B lifted notHard
      obtain ⟨left, right, law⟩ := momentLaw_of_frames G rows cols
      exact ⟨G, left, right, law⟩

end SymPlGH.Assembly
