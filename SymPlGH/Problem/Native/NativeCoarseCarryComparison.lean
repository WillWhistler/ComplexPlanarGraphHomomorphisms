module

public import SymPlGH.Problem.Native.NativeReferenceResidual
public import SymPlGH.Problem.Marked.MarkedSelfDualProbe
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnComposition

/-!
# Compare the two actual reads of the coarse code

The restriction of the fine passage and the cabled read have the
same matched column on each coarse class. The cofacial argument
applies at the same physical site, using its native COPY.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeProbeExchange

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C] [Nonempty I] [Nonempty C]
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {word : Fin b → Bool} {K : Matrix (Fin b → Fin l ⊕ Fin r) C ℂ}

local notation "site" => (fun _ : Fin 1 => side)
local notation "H" => physicalPinChart (singleHostNumbering colour)

/-- A matched physical colour in every coarse class compares
the original two marked representatives with both field scales. -/
theorem eq_of_matchedCoarseRows
    (X Y : NativeProbeExchange R embed site word H K)
    (kIso : Kᴴ * K = 1)
    (label : I → C) (onto : Function.Surjective label)
    (xMatch : ∀ i, X.exchange *ᵥ Pi.single (i,label i) 1 = Pi.single (label i,i) 1)
    (yMatch : ∀ i, Y.exchange *ᵥ Pi.single (i,label i) 1 = Pi.single (label i,i) 1)
    (copy : MarkedRectangularOperator R site (Fin.append site site) 0 0)
    (s : P.field.K) (live : s ≠ 0)
    (read : copy.table.map embed = embed s • (orderedProductChart H H * coordinateCopy (C := I) * Hᴴ))
    (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append site site)
      (Fin.append site site))).Finite) :
    X.exchange = Y.exchange ∧ Y.scale • X.placement.table = X.scale • Y.placement.table := by
  choose rep readRep using onto
  have dual : reverseDualProbeChart H = H := reverseDualProbeChart_oneSite H fun p i => by
    simp only [physicalPinChart, Matrix.of_apply]
    split_ifs <;> simp
  apply X.eq_of_cofacialPlacedAnchors Y (physicalPinChart_isometry _) kIso rfl dual
    copy s live read mirror conj compatible edge left right finite rep
  intro c
  simpa only [readRep] using (xMatch (rep c)).trans (yMatch (rep c)).symm

end SymPlGH.TwoSorted.NativeProbeExchange
