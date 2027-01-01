module

public import SymPlGH.Source.Checkerboard.CheckerboardBigonDeletion
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoRootContour
public import SymPlGH.Source.Map.MapForwardOrbitTour
public import SymPlGH.Problem.White.WhiteBigonClearedTrace
public import SymPlGH.Problem.Numbered.NumberedWhiteBigonHostSplice

/-!
# The open white-bigon trace on its retained host slots

The two surviving corner colours are looked up at the original
retained flags. Each cut splits the remaining original slots in
their host order. Open reads use the actual cleared coupon and
the two physical passage reads in those same coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.Source
open CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut

variable {n : ℕ} {S : PermutationSystem (Fin n)} (cut : S.faceDual.DegreeTwoCut)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {W₀ W₁ A₀ : MarkedOwnerCut.Category R embed}
  (J : Chart R embed W₀) (K : Chart R embed W₁) (L : Chart R embed A₀)
  {colour : L.Index ↪ (Fin l ⊕ Fin r)} {u v : ℕ}
  {incoming : Fin u → Bool} {outgoing : Fin v → Bool}

local notation "M" => Matrix (Chart.Index L) (Chart.Index L) ℂ

end SymPlGH.TwoSorted

namespace SymPlGH.Source.MapCode

open SymPlGH.TwoSorted SymPlGH.Algorithm.Pfaffian

variable {source current next : MapCode} {well : source.WellFormed}
  {valid : current.WellFormed} {nextValid : next.WellFormed} {old : NumericCheckerboardScheduleState}
  {origin : Fin current.dartCount → Fin source.dartCount}
  {nextOrigin : Fin next.dartCount → Fin source.dartCount}
  {root d : Fin current.dartCount}
  {colour : (current.componentPermutationSystem valid).CheckerboardColouring}
  (move : (current.componentPermutationSystem valid).BigonMove root d)

local notation "Cut" => SymPlGH.Source.PermutationSystem.CheckerboardColouring.bigonCut colour move

end SymPlGH.Source.MapCode
