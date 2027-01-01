module

public import SymPlGH.Problem.Marked.MarkedRectangularParallel
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Supported coordinates of an ordered parallel placement

The common indexing is the left cut followed by the right
cut. Each selected coordinate retains its original physical
colours and currents in the two disjoint diagrams.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Kronecker

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {s : Fin a → Bool} {t : Fin b → Bool} {v : Fin c → Bool} {w : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {u : Fin c → R.PortCurrent} {z : Fin d → R.PortCurrent}
  {X Y U V : Type*}

local notation "Colour" => Fin l ⊕ Fin r

/-- On the selected physical cuts, disjoint placement reads the
Kronecker product of the two placed matrices. -/
theorem table_map_parallel_submatrix
    (G : MarkedRectangularOperator R s t p q) (H : MarkedRectangularOperator R v w u z)
    (embed : P.field.K →+* ℂ)
    (outL : Y → Fin b → Colour) (inL : X → Fin a → Colour)
    (outR : V → Fin d → Colour) (inR : U → Fin c → Colour) :
    ((G.parallel H).table.submatrix (fun y : Y×V => Fin.append (outL y.1) (outR y.2))
      (fun x : X×U => Fin.append (inL x.1) (inR x.2))).map embed =
      (G.table.submatrix outL inL).map embed ⊗ₖ (H.table.submatrix outR inR).map embed := by
  ext ⟨y,v⟩ ⟨x,u⟩
  change embed ((G.parallel H).table (Fin.append (outL y) (outR v)) (Fin.append (inL x) (inR u))) =
    embed (G.table (outL y) (inL x)) * embed (H.table (outR v) (inR u))
  rw [table_parallel,map_mul]

end SymPlGH.TwoSorted.MarkedRectangularOperator
