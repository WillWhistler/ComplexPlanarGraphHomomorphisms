module

public import SymPlGH.Core.GramComponentProjectorPhase

/-!
# Transposing an exact component projection

Transposing a Gram table with symmetric norms conjugates its
component phases. Its top projection is transposed as well.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (Qbar qbarComplexPhase)
open scoped Classical Matrix

variable {X I : Type} [Fintype X]

/-- The transposed matrix uses the same components and conjugate phases. -/
def GramComponentPhaseChart.transpose {H : Matrix X X ℂ}
    (C : GramComponentPhaseChart H I) (normSymm : ∀ x y, ‖H y x‖ = ‖H x y‖) :
    GramComponentPhaseChart Hᵀ I where
  component := C.component
  onto := C.onto
  phase x := star (C.phase x)
  unitPhase x := by rw [star_star,mul_comm,C.unitPhase]
  phased x y := (C.phased y x).trans (by rw [Matrix.transpose_apply,star_star]; ring)
  support x y := (C.support y x).trans eq_comm
  cap := C.cap
  positiveCap := C.positiveCap
  rowCap x := (Finset.sum_congr rfl (fun y _ => normSymm x y)).trans (C.rowCap x)

/-- Transposition preserves the component size read on each nonzero entry. -/
theorem qbarGramTopProjection_transpose (H : Matrix X X Qbar)
    (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I) :
    qbarGramTopProjection Hᵀ = (qbarGramTopProjection H)ᵀ := by
  have support (x y : X) : H x y ≠ 0 ↔ C.component x = C.component y :=
    (map_ne_zero qbarComplexEmbedding).symm.trans (C.support x y)
  ext x y
  change qbarComplexPhase (H y x) / ((gramRowSupport Hᵀ x).card : Qbar) =
    qbarComplexPhase (H y x) / ((gramRowSupport H y).card : Qbar)
  by_cases live : H y x = 0
  · simp only [live,map_zero,zero_div]
  have same := (support y x).mp live
  have row : gramRowSupport Hᵀ x = gramRowSupport H y := by
    ext z
    simp only [gramRowSupport,Finset.mem_filter,Finset.mem_univ,true_and,
      Matrix.transpose_apply,support,same]
    exact eq_comm
  rw [row]

end SymPlGH.Core
