module

public import SymPlGH.Core.GradedRightCarryClassRead
public import SymPlGH.Problem.Marked.MarkedChartSewing

/-!
# Restrict a marked probe to its neutral class chart

The neutral projector and the charged identity are placed at
both cuts. Each of the two probe scales and two carry scales
occurs once in the field multiplier of the restricted passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {probe : Fin a → Bool} {carry : Fin b → Bool} {p : Fin b → R.PortCurrent}

/-- Compress the original marked probe at the two ordered cuts. -/
def placedClassProbeRestriction
    (Q : MarkedRectangularOperator R probe probe 0 0)
    (E : MarkedRectangularOperator R carry carry p p)
    (G : MarkedRectangularOperator R (Fin.append probe carry) (Fin.append carry probe)
      (Fin.append (0 : Fin a → R.PortCurrent) p) (Fin.append p (0 : Fin a → R.PortCurrent))) :
    MarkedRectangularOperator R (Fin.append probe carry) (Fin.append carry probe)
      (Fin.append (0 : Fin a → R.PortCurrent) p) (Fin.append p (0 : Fin a → R.PortCurrent)) :=
  ((Q.parallel E).series G).series (E.parallel Q)

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K] [DecidableEq K]

local notation "Colour" => Fin l ⊕ Fin r

/-- The complete table reads the compression between the original
neutral and charged charts at the product of the five field scales. -/
theorem table_map_placedClassProbeRestriction
    (Q : MarkedRectangularOperator R probe probe 0 0)
    (E : MarkedRectangularOperator R carry carry p p)
    (G : MarkedRectangularOperator R (Fin.append probe carry) (Fin.append carry probe)
      (Fin.append (0 : Fin a → R.PortCurrent) p) (Fin.append p (0 : Fin a → R.PortCurrent)))
    (embed : P.field.K →+* ℂ)
    (H : Matrix (Fin a → Colour) I ℂ) (V : Matrix I J ℂ)
    (W : Matrix (Fin b → Colour) K ℂ)
    (hIso : Hᴴ * H = 1) (wIso : Wᴴ * W = 1)
    (A : Matrix (K × I) (I × K) ℂ) (q e g : P.field.K)
    (readQ : Q.table.map embed = embed q • ((H * V) * (H * V)ᴴ))
    (readE : E.table.map embed = embed e • (W * Wᴴ))
    (readG : G.table.map embed = embed g •
      (orderedProductChart W H * A * (orderedProductChart H W)ᴴ)) :
    let D := H * V
    (placedClassProbeRestriction Q E G).table.map embed = embed ((e * q) * (g * (q * e))) •
      (orderedProductChart W D * rightCarryClassPassage V A * (orderedProductChart D W)ᴴ) := by
  intro D
  let I₀ := (1 : Matrix K K ℂ)
  have idle : E.table.map embed = embed e • (W * I₀ * Wᴴ) := by
    simpa only [I₀, Matrix.mul_one] using readE
  have incoming : Q.table.map embed = embed q • (H * V * Dᴴ) := readQ
  have outgoing : Q.table.map embed = embed q • (D * Vᴴ * Hᴴ) := by
    rw [readQ, Matrix.conjTranspose_mul]
    simp only [D, Matrix.mul_assoc]
  have pre := table_map_parallel_supported Q E embed D H W W V I₀ q e incoming idle
  have post := table_map_parallel_supported E Q embed W W H D I₀ Vᴴ e q idle outgoing
  have middle := table_map_series_supported (Q.parallel E) G embed
    (orderedProductChart D W) (orderedProductChart H W) (orderedProductChart W H)
    (V ⊗ₖ I₀) A (q * e) g (orderedProductChart_isometry H W hIso wIso) pre readG
  simpa only [placedClassProbeRestriction, rightCarryClassPassage, I₀, Matrix.mul_assoc] using
    table_map_series_supported ((Q.parallel E).series G) (E.parallel Q) embed
      (orderedProductChart D W) (orderedProductChart W H) (orderedProductChart W D)
      (A * (V ⊗ₖ I₀)) (I₀ ⊗ₖ Vᴴ) (g * (q * e)) (e * q)
      (orderedProductChart_isometry W H wIso hIso) middle post

end SymPlGH.TwoSorted.MarkedRectangularOperator
