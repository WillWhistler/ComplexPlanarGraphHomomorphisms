module

public import SymPlGH.Problem.Native.NativeBodyAdjacentCap
public import SymPlGH.Problem.Numbered.NumberedBodyCapTrace
public import SymPlGH.Problem.NativeSource.NativeSourceOnePassageTape

/-!
# Apply the measured residual cap history to a signed paid body

Every residual edge has the original native packet on one dart and
its actual signed mate on the other. The printed deletion offsets
select those ports and preserve the order of the remaining word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBodyPort

open PlanarHom MultiGraph BodyContour Kasteleyn

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U E B : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (old : E → NativeSourceOneSegment sources one) (boundary : B → NativeBodyPort R embed I)

local notation "Port" => NativeBodyPort R embed I
local notation "Name" => Dart E ⊕ B

/-- Assign each original directed occurrence its own old packet
and each lead its original retained cut. -/
def contourPort : Name → Port
  | .inl (e,side) => directed (old e).val.packet side
  | .inr b => boundary b

local notation "Word" => word (contourPort old boundary)

variable [DecidableEq E] [DecidableEq B]

end SymPlGH.TwoSorted.NativeBodyPort
