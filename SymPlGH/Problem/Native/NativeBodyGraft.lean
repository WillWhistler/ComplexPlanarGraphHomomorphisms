module

public import SymPlGH.Problem.Native.NativeBodyAdjacentCap
public import SymPlGH.Problem.Native.NativeBodyWordAssociation

/-!
# Sew a paid child at the measured contour gap

The child's exposed input travels across the old suffix exactly
once. The incoming mate joins the original outgoing port, and
both contour intervals retain their order in the paid successor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBodyPort

open SymPlGH.CopyPartition SymPlGH.NativeOwner
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I]

local notation "Port" => NativeBodyPort R embed I

variable {U Z : Type} {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed}
  {s t : U} {n : ℕ} {u : Fin n → Bool} {p : Fin n → R.PortCurrent} [Fintype Z] [DecidableEq Z]

end SymPlGH.TwoSorted.NativeBodyPort
