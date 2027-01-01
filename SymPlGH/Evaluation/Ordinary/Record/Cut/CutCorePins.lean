module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutTableFibre
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CodeOpsPins

/-!
# The code maps and the read projections of the palette of the assembly at the cut are algebraic

Lemma 17.29 (the physical coefficients and the algebraic factors extracted in the compilation are kept fixed),
Theorem 17.23 (the identity of a range is `p_T`). The code maps and the read projections of the palette of the
assembly are nonzero multiples of algebraic matrices (`cutGenRead_ray`). In the fibre of the inputs at the cut the
code maps act literally at the opened points, the algebraic controlled projector of a line resolves the read
projection of the line, which is the identity, a line has a coordinate at a pair of labels, and so does the code
letter. So the code maps are algebraic (`opsLiteral_algebraic`, `CutRecordCore.opsB_algebraic`). The read projections
are idempotent in the faithful fibre, so they are idempotent multiples of algebraic matrices, hence algebraic
(`CutRecordCore.RP_algebraic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.nD

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

/-- **The code maps of the palette of the assembly at the cut are algebraic** (Lemma 17.26): their literal action at
the opened points of the fibre of the inputs fixes their scalars. -/
theorem CutRecordCore.opsB_algebraic [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀}
    (I : CutRecordCore T) :
    (∀ i j, IsAlgebraic ℚ ((cutOpsB I.toCutPalData).counit i j)) ∧
      (∀ i j, IsAlgebraic ℚ ((cutOpsB I.toCutPalData).copy i j)) ∧
      (∀ i j, IsAlgebraic ℚ ((cutOpsB I.toCutPalData).crossKK i j)) ∧
      ∀ y i j, IsAlgebraic ℚ ((cutOpsB I.toCutPalData).crossKY y i j) := by
  classical
  have hline : ∀ a c, I.Rg.map ⟨I.RP (compiledLetterIdx Lf.period (.ofLine (0, false))),
      I.toCutPalData.RP_memB _⟩ a c = 1 := fun a c => by
    have e : (⟨I.RP (compiledLetterIdx Lf.period (.ofLine (0, false))), I.toCutPalData.RP_memB _⟩ :
        (cutPalB I.toCutPalData).homSpan _ _) = ⟨1, (cutPalB I.toCutPalData).one_mem _⟩ :=
      Subtype.ext (I.hRPline (0, false))
    rw [e, I.Rg.map_one]
  obtain ⟨i₀⟩ : Nonempty (I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine (0, false)))) I.x₀
      (I.lineR (0, false) I.x₀)) := by
    have hcard : Fintype.card (I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine (0, false)))) I.x₀
        (I.lineR (0, false) I.x₀)) = 1 := by
      rw [I.hlines]
      simp
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k₀⟩ : Nonempty (I.Rg.Idx codeLetter I.x₀ I.x₀) := by
    have hD : 0 < I.Dp := by
      have := Fintype.card_congr I.e
      simp only [Fintype.card_fin] at this
      rw [← this]
      exact Nat.pos_of_ne_zero (NeZero.ne _)
    exact Fintype.card_pos_iff.mp ((I.C.pv_card I.x₀).symm ▸ hD)
  exact opsLiteral_algebraic I.C (cutOpsB I.toCutPalData) I.hO (cutGenRead_ray I.toCutPalData .counit)
    (cutGenRead_ray I.toCutPalData .copy) (cutGenRead_ray I.toCutPalData .crossKK)
    (fun y => cutGenRead_ray I.toCutPalData (.crossKY y))
    (I.toCutPalData.RQ_memB (compiledLetterIdx Lf.period (.ofLine (0, false))))
    (I.hRQalg (compiledLetterIdx Lf.period (.ofLine (0, false))))
    (fun a c => (Equiv.sum_comp I.e _).symm.trans
      ((I.hRQsum (compiledLetterIdx Lf.period (.ofLine (0, false))) a c).trans (hline a c)))
    (I.Rg.index_nonempty i₀).some (I.Rg.index_nonempty k₀).some

/-- **The read projections of the palette of the assembly at the cut are algebraic** (Section 17): a read
projection is a nonzero multiple of an algebraic matrix, and it is idempotent, as its fibres are. -/
theorem CutRecordCore.RP_algebraic [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀}
    (I : CutRecordCore T) (x : Fin (Fintype.card (CompiledLetter Lf.period))) : ∀ i j, IsAlgebraic ℚ (I.RP x i j) := by
  obtain ⟨s, A, hA, hMA⟩ := ray_of_scaled (cutGenRead_ray I.toCutPalData (.proj x))
  exact algebraic_of_idem_ray hA hMA (I.Rg.mul_self_of_map (I.toCutPalData.RP_memB x) (I.hRPidem x))

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
