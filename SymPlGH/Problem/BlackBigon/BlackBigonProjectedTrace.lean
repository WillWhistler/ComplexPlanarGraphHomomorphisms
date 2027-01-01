module

public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedFactorCut
public import SymPlGH.Problem.Projected.ProjectedHostRootValue

/-!
# Compare the actual bare projected trace with its two opened arcs

The two live colours stay at their original projector marks.
Associativity and cyclicity place the two ordered arc products
between those projectors without changing any paid strip factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted SymPlGH.CopyPartition Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℂ)

abbrev BlackBigonProjectedTrace.Strip := ArchivedHostStrip (K := ℂ) (C := Matrix I I ℂ) (A := fun _ => I → ℂ)
  (fun side => hostRegularVector (checkerboardRegularHost H side))
open BlackBigonProjectedTrace

variable (strips : ℕ → Strip H) (fringe : ArchivedHostFringe → I → ℂ) (colour : LiveHostProjectorMark → I)

local notation "Eval" => LayeredHostProduct.value (K := ℂ) (C := Matrix I I ℂ) (A := fun _ => I → ℂ)
    strips ProjectedHostLeaf.shore (projectedHostLeafRead fringe colour)
local notation "Saved" => LayeredHostProduct.value (K := ℂ) (C := Matrix I I ℂ) (A := fun _ => I → ℂ)
    strips (Prod.fst ∘ Prod.snd : ArchivedHostFringe → Bool) fringe

private def corner (mark : LiveHostProjectorMark) : Matrix I I ℂ :=
  if mark.1 then checkerboardColumnProjection H (colour mark) else checkerboardRowProjection (colour mark)

end SymPlGH.Record
