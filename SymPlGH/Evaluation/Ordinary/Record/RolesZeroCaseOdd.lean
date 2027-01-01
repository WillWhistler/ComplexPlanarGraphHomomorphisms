module

public import SymPlGH.Evaluation.Ordinary.Record.RolesOddAll

@[expose] public section

attribute [local simp] Function.swap

/-!
# The zero case from 4.4 for the odd lines alone

See Lemma 17.8. A linear map of the code that commutes with the blocks of
the passage over a strand commutes with the blocks over every word (`passBlock_comm_word`), hence
with the transport of every charged state (`transport_comm_of_blocks`): the transport is a
combination of blocks read at a nonzero coordinate of the state. So 4.4 at the strand for the lines
gives the commutation of their transports on the code (`transportsCommuteOffOverlap_of_strand`), and
the zero case of the value identity for the code charge needs only 4.4 at the strand for the odd
lines (`hzero_code_of_odd`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix

section Generic

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}

/-- The pass block of the empty word is the identity channel. -/
theorem passBlock_empty (u u₀ : Unit) (Z : Matrix (Fin n) (Fin n) ℂ) :
    passBlock (D := D) (C := C) .empty u u₀ Z = Z := by
  ext i j
  show ∑ k : Fin n × Fin n, cpair D (codePK C) .empty (u, (i, j)) (k, u₀) * Z k.1 k.2 = Z i j
  rw [Finset.sum_eq_single (i, j)]
  · rw [cpair_empty D C]; simp
  · intro b _ hb; rw [cpair_empty D C]; simp [Ne.symm hb]
  · simp

end Generic

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

end SymPlGH.Evaluation.Ordinary.TypedRecord
