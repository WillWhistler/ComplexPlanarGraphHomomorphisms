module

public import SymPlGH.Structure.Cross.Sorted
public import SymPlGH.Problem.SymmetricToSortedDouble

/-!
# The ordinary grid input from the word translation of (Lemma 24.1)

See Lemma 24.1 and Theorem 24.2. At a nonhard lifted ordinary edge the
sorted restriction is nonhard (Lemma 18.7, `isTuringHard_of_sortedDouble`), so
Cross and Characters give a cross grid with the probe conclusions
(`exists_crossGrid_frame`). Lemma 24.1 shows that the two word labellings of
the dressed grid frame agree up to one translation:
`s_R(x) = s_L(x) + b₀` on every colour. `OrdinaryWordTranslation` states
on the frame type; from it the alignment input `CrossGrid.Aligned`
follows with `π = (· + b₀)` and the positive grid moved by `gridFactor_add`.
`ordinaryGridInputs_of` proves `OrdinaryGridInputs` from this translation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Cross

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Structure.Characters

/-- **The translation of the words** (Lemma 24.1) on the dressed grid frame of a nonhard
ordinary edge: the right cube coordinate of every colour is its left cube
coordinate translated by one fixed point of the cube. The frame is built on
twin-phase data whose original block is the ordinary table divided by a
nonzero scalar. -/
def OrdinaryWordTranslation : Prop :=
  ∀ {q k : ℕ} (P : Presentation q) (D : TwinPhaseCompletionData P.field q q k k)
    (c : P.field.K), c ≠ 0 →
    (∀ x y, D.originalPresentation.block x y = c⁻¹ * P.interaction.table x y) →
    D.HasReducedCore → (∀ i j, D.core i j ≠ 0) → ¬ IsTuringHard P →
    ∀ G : D.DressedCoreGridFrame, ∃ b : Cube G.dimension, ∀ x : Fin q,
      (G.rightCoordinate (rightDomainEquiv q q x)).2 =
        fun j => xor ((G.leftCoordinate (leftDomainEquiv q q x)).2 j) (b j)

/-- A cross grid whose right words are the left words translated by `b` is
aligned (Lemma 24.1, the conclusion consumed by `symmetricGrid_of_cross`). -/
theorem aligned_of_translation {q : ℕ} {D : Fin q → Fin q → ℂ} (G : CrossGrid D)
    (b : Word G.bits) (translate : ∀ x y, x.val = y.val → G.rightWord y = G.leftWord x + b) :
    G.Aligned := by
  let z : Fin G.bits → ℝ := fun _ => 2
  have hz : ∀ j, z j ≠ 0 := fun _ => two_ne_zero
  refine ⟨Equiv.addRight b, 1, flipScale z b, z, flipCoupling z b, ?_, one_pos, ?_,
    fun _ => two_pos, fun j => ?_, fun j => ?_, fun s u => ?_⟩
  · intro x y hxy
    rw [translate x y hxy]
    rfl
  · unfold flipScale
    exact Finset.prod_pos fun j _ => by split_ifs <;> norm_num [z]
  · unfold flipCoupling
    split_ifs <;> norm_num [z]
  · unfold flipCoupling
    split_ifs <;> norm_num [z]
  · rw [one_mul]
    exact gridFactor_add z hz b s u

/-- A grid without bits is aligned. -/
theorem aligned_of_bits_eq_zero {q : ℕ} {D : Fin q → Fin q → ℂ} (G : CrossGrid D)
    (h : G.bits = 0) : G.Aligned :=
  aligned_of_translation G 0 fun x y _ => by
    funext j
    exact absurd j.isLt (by omega)

/-- **(for Theorem 24.2)** from the word translation. -/
theorem ordinaryGridInputs_of (translation : OrdinaryWordTranslation) :
    SymPlGH.Assembly.OrdinaryGridInputs := by
  intro q P lifted notHard
  have sortedNotHard : ¬ IsTuringHard
      (unmarkedPresentation P.field P.interaction.table).symmetricBlockPresentation :=
    fun hard => notHard (isTuringHard_of_sortedDouble P hard)
  change LiftedTable (complexTable P.field P.interaction.table) at lifted
  change ∃ G : CrossGrid (complexTable P.field P.interaction.table), G.Probes ∧ G.Aligned
  by_cases small : q ≤ 1 ∧ q ≤ 1
  · obtain rfl : q = 1 := by have := lifted.1; omega
    obtain ⟨G, probes, bits⟩ := exists_crossGrid_single (lifted.2.2.1 0 0)
    exact ⟨G, probes, aligned_of_bits_eq_zero G bits⟩
  obtain ⟨k, D, c, G, grid, hc, hBlock, reduced, coreNe, probes, words⟩ :=
    exists_crossGrid_frame lifted sortedNotHard small
  obtain ⟨b, hb⟩ := translation P D c hc hBlock reduced coreNe notHard G
  obtain ⟨b', hb'⟩ := words ⟨b, fun x y hxy => by rw [← Fin.ext hxy]; exact hb x⟩
  exact ⟨grid, probes, aligned_of_translation grid b' hb'⟩

end SymPlGH.Structure.Cross
