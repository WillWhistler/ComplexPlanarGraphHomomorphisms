module

public import SymPlGH.Core.GradedRightCarryBalance
public import SymPlGH.Problem.Native.NativeCoarseCarryComparison
public import SymPlGH.Problem.Native.NativeGradedRightCarryReader

/-!
# The balanced passage from its two placed coarse reads

The neutral code on the coarse classes is read on the physical
site by both the cable and the restricted fine passage. The
matched columns identify those two reads before they are
contracted against the same neutral cup.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I J C : Type} [Fintype I] [Fintype J] [Fintype C]
  [DecidableEq I] [DecidableEq J] [DecidableEq C] [Nonempty I]
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart side R colour embed d J C)

local notation "site" => (fun _ : Fin 1 => side)
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "δ" => carryCoarseDelta

/-- The unphased coarse class code on the same physical site as
the charged coarse and fine class projectors. -/
abbrev neutralCoarseChart :=
  H * phasedClassChart (T.parent ∘ T.fine) T.coarseWidth (fun _ => 1)

/-- The independently placed coarse cable and class restriction
can be used in the two action laws. Matched rows identify them,
and the shared cup proves the balanced support square of the
carry and hence its COPY block laws. -/
theorem carryPassage_blocks_of_coarseReads
    (L : Matrix (C × I) (I × C) ℂ) (M : Matrix (J × I) (I × J) ℂ)
    (firstBlocks : CheckerboardBlockProjections L) (lastBlocks : CheckerboardBlockProjections M)
    (cable restricted : NativeProbeExchange R embed site site H T.neutralCoarseChart)
    (cableMatch : ∀ i, cable.exchange *ᵥ Pi.single (i,T.parent (T.fine i)) 1 =
      Pi.single (T.parent (T.fine i),i) 1)
    (restrictedMatch : ∀ i, restricted.exchange *ᵥ Pi.single (i,T.parent (T.fine i)) 1 =
      Pi.single (T.parent (T.fine i),i) 1)
    (copy : MarkedRectangularOperator R site (Fin.append site site) 0 0)
    (s : P.field.K) (live : s ≠ 0)
    (read : copy.table.map embed = embed s • (orderedProductChart H H * coordinateCopy (C := I) * Hᴴ))
    (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append site site)
      (Fin.append site site))).Finite)
    (rightAction : ∀ (z y : I) (co ci h : C),
      passageBlock L z y co ci * δ ci h =
        ∑ k, passageBlock L k y co ci * passageBlock cable.exchange z k co h)
    (leftAction : ∀ (z y : I) (jo ji : J) (h : C),
      passageBlock M z y jo ji * δ (T.parent ji) h =
        ∑ k, passageBlock restricted.exchange k y (T.parent jo) h * passageBlock M z k jo ji)
    (cup : ∀ (z y : I) (c d : C),
      (∑ a : I, ∑ h : C, passageBlock restricted.exchange a y c h *
        passageBlock restricted.exchange z a d h) = if z = y then δ c d else 0) :
    CheckerboardBlockProjections
      (rightCarryPassage T.parent (embed ∘ T.transition) (successiveCarrierPassage L M)) := by
  let _ : Nonempty C := ‹Nonempty I›.map (T.parent ∘ T.fine)
  have onto : Function.Surjective (T.parent ∘ T.fine) := by
    intro c
    have positive : 0 < (Finset.univ.filter fun x => T.parent (T.fine x) = c).card := by
      rw [T.coarseCount]
      exact T.coarsePositive
    obtain ⟨i, hi⟩ := Finset.card_pos.mp positive
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have chartIso : T.neutralCoarseChartᴴ * T.neutralCoarseChart = 1 :=
    physicalChart_isometry (colour := colour) _
      (phasedClassChart_isometry _ _ T.coarsePositive T.coarseCount _ (by simp))
  obtain ⟨same, _⟩ := cable.eq_of_matchedCoarseRows restricted chartIso
    (T.parent ∘ T.fine) onto cableMatch restrictedMatch copy s live read
    mirror conj compatible edge left right finite
  rw [same] at rightAction
  exact T.carryPassage_blocks L M firstBlocks lastBlocks
    (successiveRightCarry_support_of_coarseActions T.parent (embed ∘ T.transition) T.transitionUnit
      L M restricted.exchange rightAction leftAction cup)

end SymPlGH.TwoSorted.NativeCarryChart
