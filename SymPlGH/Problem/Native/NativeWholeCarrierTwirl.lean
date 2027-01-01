module

public import SymPlGH.Core.OldCarrierTwoRailPassage
public import SymPlGH.Problem.Native.NativeMixedProbeChannel
public import SymPlGH.Problem.Native.NativeWholeCarrierKrausRange

/-!
# The native channel of an old word's two-rail passage

The current and the carrier projection are placed on the
original cuts. The physical COPY and its unit law control the
normalized trace through the carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D Z : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype Z] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} (C : NativeUniformCodeModel R side colour embed)

local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "K" => physicalPinChart pins

/-- The actual reflected cable and supported carrier projection
give a normalized anchored channel on the original host. Its
occupied Kraus span is exactly the opposite side of the transported
current, of the same dimension as the input current. -/
theorem native_whole_carrier_twirl
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (A : Matrix (I × D) (D × I) ℂ)
    (iso : Aᴴ*A = 1) (coiso : A*Aᴴ = 1)
    (hermitian : ∀ z i, (oldCarrierPassageBlock A z i).IsHermitian)
    (rows : ∀ z, ∑ i, oldCarrierPassageBlock A z i = 1)
    (columns : ∀ i, ∑ z, oldCarrierPassageBlock A z i = 1)
    (U : Matrix (I × I) Z ℂ) (fullRank : (krausColumnFactor U).rank = C.split.blockCount)
    {mass : ℕ} (positive : 0 < mass)
    (source : NativeAnchoredChannel R host pins embed (normalizedGramChannel U mass))
    (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ) (jIso : Jᴴ*J = 1)
    (E : MarkedRectangularOperator R probe probe 0 0)
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
    (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (e s : P.field.K) (eLive : e ≠ 0) (sLive : s ≠ 0)
    (readE : E.table.map embed = embed e • (J * Jᴴ))
    (readL : L.table.map embed = embed s • (orderedProductChart K J *
      (mixedProbePassage A (oppositeProbePassage A)).map (starRingEnd ℂ) * (orderedProductChart J K)ᴴ)) :
    let V := mixedProbeFactor A (oppositeProbePassage A) U
    let T := normalizedGramChannel V (mass * Fintype.card D)
    let cable := mixedProbePassage A (oppositeProbePassage A)
    NativeAnchoredChannel R host pins embed T ∧ NativeAnchoredChannel R host pins embed Tᴴ ∧
      (krausColumnFactor V).rank = C.split.blockCount ∧ cableᴴ * cable = 1 ∧ cable * cableᴴ = 1 ∧
      (cable *ᵥ ·) '' (probeCurrent (D := D) (krausColumnSpan U) : Set (D × (I × I) → ℂ)) =
        {v | ∀ j, (fun p => v (p,j)) ∈ krausColumnSpan V} := by
  let B := oppositeProbePassage A
  obtain ⟨bIso,bCoiso⟩ := oppositeProbePassage_unitary A iso coiso
  obtain ⟨placed, mate⟩ := NativeAnchoredChannel.mixedProbeChannel_of_companion colour embed complete
    A B B bIso bCoiso bIso bCoiso (oppositeProbe_companion A hermitian)
    (oldCarrierPassage_hostUnit A rows) (oldCarrierPassage_turnedHostUnit A columns)
    U positive source J jIso E L mirror conjugate compatible edge left right e s eLive sLive readE readL
  exact ⟨placed,mate,C.native_whole_carrier_kraus_range complete ‹Nonempty I› finite A B iso coiso
    bIso bCoiso U fullRank positive placed mate⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
