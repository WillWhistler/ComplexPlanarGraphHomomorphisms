module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFourTerminalCap

/-!
# Boundary support of the literal XZZ Fig. 3 chain

Every anchored main part `B_s` has a vertical edge at both exposed
terminal pairs. Hence no vertex cover can set both corners of either
pair to zero. This is why Equation (5) may print zero coefficients
on those states even though the physical cap's raw hub weight is one.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph

noncomputable section

/-- A four-terminal block with an edge joining its two left terminals has no covers with both left
    terminals unselected. -/
theorem xzzFourCoverCount_zero_of_leftEdge {I F : Type*}
    [Fintype I] (block : XZZFourBlock I F) (edge : F)
    (hsrc : block.src edge = .inl (false, 0))
    (hdst : block.dst edge = .inl (false, 1))
    (right : XZZPairState) :
    xzzFourCoverCount block ![false, false] right = 0 := by
  classical
  have hempty : IsEmpty {internal : I → Bool //
      XzzFourCover block ![false, false] right internal} :=
    ⟨fun selected => by
      have he := selected.2 edge
      simp only [hsrc, hdst, xzzFourColor] at he
      cases he <;> contradiction⟩
  unfold xzzFourCoverCount
  simp only [Nat.card_eq_fintype_card]
  exact (Fintype.card_eq_zero_iff).2 hempty

/-- The device of Figure 3 has no covers with both left terminals unselected. -/
theorem xzzFig3Device_firstPair00_zero (right : XZZPairState) :
    xzzFourCoverCount xzzFig3Device ![false, false] right = 0 :=
  xzzFourCoverCount_zero_of_leftEdge xzzFig3Device (4 : Fin 18)
    (by decide +kernel) (by decide +kernel) right

/-- The swapped device of Figure 3 has no covers with both right terminals unselected. -/
theorem xzzFig3Device_swapped_rightPair00_zero (left : XZZPairState) :
    xzzFourCoverCount (xzzFourSwapDevice xzzFig3Device)
      left ![false, false] = 0 := by
  rw [xzzFourSwapDevice_coverCount]
  exact xzzFig3Device_firstPair00_zero left

private theorem xzzFig3Anchored_leftPair00_zero (right : XZZPairState) :
    xzzFourCoverCount
      (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
      ![false, false] right = 0 := by
  rw [xzzFourAnchoredDevice_coverCount]
  simp

private theorem xzzFig3Anchored_rightPair00_zero (left : XZZPairState) :
    xzzFourCoverCount
      (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
      left ![false, false] = 0 := by
  rw [xzzFourAnchoredDevice_coverCount]
  simp [xzzFig3Device_swapped_rightPair00_zero]

/-- The cover count vanishes when the left pair is in state `00`. -/
theorem xzzFig3Part_leftPair00_zero (n : ℕ) (right : XZZPairState) :
    xzzFourCoverCount
      (xzzFourIteratedGraph
        (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
        (xzzFourSwapDevice xzzFig3Device) n)
      ![false, false] right = 0 := by
  induction n generalizing right with
  | zero => exact xzzFig3Anchored_leftPair00_zero right
  | succ n ih =>
      change xzzFourCoverCount
        (xzzFourSeries
          (xzzFourIteratedGraph
            (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
            (xzzFourSwapDevice xzzFig3Device) n)
          (xzzFourSwapDevice xzzFig3Device))
        ![false, false] right = 0
      rw [xzzFourCoverCount_series]
      simp [ih]

/-- The cover count vanishes when the right pair is in state `00`. -/
theorem xzzFig3Part_rightPair00_zero (n : ℕ) (left : XZZPairState) :
    xzzFourCoverCount
      (xzzFourIteratedGraph
        (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
        (xzzFourSwapDevice xzzFig3Device) n)
      left ![false, false] = 0 := by
  cases n with
  | zero => exact xzzFig3Anchored_rightPair00_zero left
  | succ n =>
      change xzzFourCoverCount
        (xzzFourSeries
          (xzzFourIteratedGraph
            (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
            (xzzFourSwapDevice xzzFig3Device) n)
          (xzzFourSwapDevice xzzFig3Device))
        left ![false, false] = 0
      rw [xzzFourCoverCount_series]
      simp [xzzFig3Device_swapped_rightPair00_zero]

end

end SymPlGH.Bridge
