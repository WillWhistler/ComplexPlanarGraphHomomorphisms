module

public import SymPlGH.Paper.Section17DiagramNormalised

/-!
# Lemma 17.28 (Scale), as printed

For every connected plane graph `G` with at least one edge, the number `c(G)` of Lemma 17.22 is computed in
polynomial time: one program, polynomial time on the bits of the inputs, returns `c(G)` in the record field; read in
`ℂ` it is `m^{|E|/2} ∏_{v ∈ V} ‖μ(deg v)‖` when the test of Lemma 17.9 passes (the lines of the input are collected
into blocks of trivial charge), and it is `0` when the test fails, where `Z(G) = 0`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Scale

open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open SymPlGH.Evaluation.Parity
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Paper.Section17

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (R : PhysRecordField P (physCover T (normedExtra Lf hdiag scale frt hr₀ hrh₀ hW₀ ∪ extra)))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- **Lemma 17.28 (Scale)**: the program of the factor runs in polynomial time and computes `c(G)` of
Lemma 17.22 at every nonempty connected input `G`; for `G` with an edge, read in `ℂ`, it is
`m^{|E|/2} ∏_{v ∈ V} ‖μ(deg v)‖` when the test of Lemma 17.9 passes, and `0` when it fails. -/
theorem lemma_17_28_core :
    SymPlGH.Complexity.PolytimeComputable nonemptyConnectedPublicGraphBits
      R.L.toValueCodecPresentation.bitEncoding
      (publicScalarProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
        Lf.toPeriodicLift.period_pos (normedS T R) (physSingleIn T R) (normedKappa T R)).run ∧
    ∀ G : NonemptyConnectedPublicGraphInput,
      (publicScalarProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
        Lf.toPeriodicLift.period_pos (normedS T R) (physSingleIn T R) (normedKappa T R)).run G =
          normedScalar T R G ∧
      (0 < G.val.val.val.edges.length →
        collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (consumedLines Lf.toPeriodicLift.period_pos (recordTreeCode mapContourProgram G).2.1) ≠ none →
        R.L.complexEmbedding ((publicScalarProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (fintypeBits _) Lf.toPeriodicLift.period_pos (normedS T R) (physSingleIn T R) (normedKappa T R)).run G) =
          (((Lf.order : ℝ) ^ ((G.val.val.val.edges.length : ℝ) / 2) *
            ∏ v, momentNorm Lf ((G.val.val.val.toGraph G.val.val.property.fst).degree v) : ℝ) : ℂ)) ∧
      (collectBlocks (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (consumedLines Lf.toPeriodicLift.period_pos (recordTreeCode mapContourProgram G).2.1) = none →
        (publicScalarProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
          Lf.toPeriodicLift.period_pos (normedS T R) (physSingleIn T R) (normedKappa T R)).run G = 0 ∧
        value P G.val.val = 0) := by
  obtain ⟨-, -, -, hrun, hpoly, -, -, hprinted, hzero⟩ := diagram_normalised_core T R
  refine ⟨hpoly, fun G => ⟨hrun G, fun hE hcol => ?_, fun hG => ?_⟩⟩
  · rw [hrun G]
    exact (hprinted G G.val.val.property.fst hE hcol).1
  · rw [hrun G]
    exact hzero G hG

end SymPlGH.Paper.Section17Scale
