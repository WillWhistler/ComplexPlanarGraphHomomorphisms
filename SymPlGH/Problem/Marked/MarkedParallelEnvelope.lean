module

public import SymPlGH.Problem.Marked.MarkedParallelSupportedCut

/-!
# Exact occupied factors of two placed carriers

The tensor of two occupied chart reads is the complete matrix of
the disjoint ordered placement on the indicated cuts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Kronecker

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {s : Fin a → Bool} {t : Fin b → Bool} {v : Fin c → Bool} {w : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {u : Fin c → R.PortCurrent} {z : Fin d → R.PortCurrent}
  {X Y U V I J : Type*} [Fintype I] [Fintype J]

local notation "Colour" => Fin l ⊕ Fin r

/-- The full parallel read carries the adjoints of both input charts. -/
theorem table_parallelEnvelope
    (G : MarkedRectangularOperator R s t p q) (H : MarkedRectangularOperator R v w u z)
    (embed : P.field.K →+* ℂ)
    (outL : Y → Fin b → Colour) (inL : X → Fin a → Colour)
    (outR : V → Fin d → Colour) (inR : U → Fin c → Colour)
    (leftInput : Matrix X I ℂ) (leftOutput : Matrix Y I ℂ)
    (rightInput : Matrix U J ℂ) (rightOutput : Matrix V J ℂ) (m n : ℂ)
    (left : (G.table.submatrix outL inL).map embed = m • (leftOutput*leftInputᴴ))
    (right : (H.table.submatrix outR inR).map embed = n • (rightOutput*rightInputᴴ)) :
    ((G.parallel H).table.submatrix (fun y : Y×V => Fin.append (outL y.1) (outR y.2))
      (fun x : X×U => Fin.append (inL x.1) (inR x.2))).map embed =
      (m*n) • ((leftOutput ⊗ₖ rightOutput)*(leftInput ⊗ₖ rightInput)ᴴ) := by
  rw [table_map_parallel_submatrix,left,right,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,
    Matrix.conjTranspose_kronecker,Matrix.mul_kronecker_mul]

end SymPlGH.TwoSorted.MarkedRectangularOperator
