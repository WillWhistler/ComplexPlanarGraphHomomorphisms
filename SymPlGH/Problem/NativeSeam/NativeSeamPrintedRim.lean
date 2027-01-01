module

public import SymPlGH.Problem.NativeSeam.NativeSeamRegionReplacement
public import SymPlGH.Problem.Ordered.OrderedMeasuredRimPatch
public import SymPlGH.Problem.BasedRimChart
public import SymPlGH.Problem.Body.BodyExteriorPaths
public import SymPlGH.Problem.RoundRimRows
public import SymPlGH.Problem.RoundRimRecut
public import Mathlib.Data.Finset.Max
public import SymPlGH.Source.FinRotateFirstReturn
public import SymPlGH.Problem.BasedBodyOrientation
public import SymPlGH.Problem.RoundRimReverse
public import SymPlGH.Complexity.Structured.FramedList

/-!
# Mount a native piece in its printed order on the same measured rim
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace PlanarHom.MultiGraph.RoundRimRow

open Set unitInterval PlaneOrientation SymPlGH.Source.Permutation

variable {J : Type} {point : J → Plane} {H : Plane ≃ₜ Plane}
  (row : RoundRimRow H point)

private def reversed : RoundRimRow (reflectHeight.trans H) point where
  base := row.base⁻¹
  fresh := by
    have unchanged := roundRimTraversal_reverse H row.base 0
    rw [unitInterval.symm_zero,roundRimTraversal_one,roundRimTraversal_zero] at unchanged
    exact unchanged ▸ row.fresh
  label := Fin.revPerm.trans row.label
  time i := unitInterval.symm (row.time i.rev)
  ordered := fun _ _ before => unitInterval.symm_lt_symm.mpr (row.ordered (Fin.rev_lt_rev.mpr before))
  inside i := (inside_symm_iff _).mpr (row.inside i.rev)
  read i := by
    rw [← roundRimTraversal_reverse H row.base,unitInterval.symm_symm]
    exact row.read i.rev

end PlanarHom.MultiGraph.RoundRimRow

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph Set unitInterval

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} (A : NativeSeamPlacement R Port Wire) (selected : Set C)

/-- Directed wire names distinguish the exposed sockets of a cut. -/
theorem cutSocketNames_injective :
    Function.Injective (fun b : A.CutSocket selected => (b.val.1.val,b.val.2)) := by
  intro p q same
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (congrArg (fun e : Wire × Bool => e.1) same))
    (congrArg (fun e : Wire × Bool => e.2) same)

end SymPlGH.TwoSorted.NativeSeamPlacement
