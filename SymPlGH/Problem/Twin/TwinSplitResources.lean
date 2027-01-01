module

public import SymPlGH.Problem.Twin.TwinSplitMomentGauge

/-!
# Algebraic resources for twin splitting

The class-equality edge `1_tw`, its parallel product `N₀`, and the
inverse class-size vertex weight have exact tables under a normalized
twin-split datum. These equations are independent of how the resources
are made available as actual planar gadgets or effective signatures.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open Classical

/-- The class-equality edge on the original colour labels. -/
def TwinSplitDatum.twinIndicator {q m : ℕ}
    {P : Presentation q} (D : TwinSplitDatum P m) :
    SymmetricInteraction P.field.K q where
  table i j := if D.classOf i = D.classOf j then 1 else 0
  symmetric i j := by
    by_cases h : D.classOf i = D.classOf j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · have hj : D.classOf j ≠ D.classOf i := Ne.symm h
      change (if D.classOf i = D.classOf j then 1 else 0) =
        (if D.classOf j = D.classOf i then 1 else 0)
      rw [ite_eq_right h, ite_eq_right hj]

/-- Parallel use of the original interaction and class-equality edge. -/
def TwinSplitDatum.classDiagonal {q m : ℕ}
    {P : Presentation q} (D : TwinSplitDatum P m) :
    SymmetricInteraction P.field.K q where
  table i j := P.interaction.table i j * D.twinIndicator.table i j
  symmetric i j := by
    rw [P.interaction.symmetric i j,
      D.twinIndicator.symmetric i j]

/-- Number of original colours in a quotient class. -/
def TwinSplitDatum.fibreSize {q m : ℕ}
    {P : Presentation q} (D : TwinSplitDatum P m)
    (c : Fin m) : ℕ :=
  (Finset.univ.filter (fun i : Fin q => D.classOf i = c)).card

end SymPlGH.GHStatement
