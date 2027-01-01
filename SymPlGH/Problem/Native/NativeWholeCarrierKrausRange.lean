module

public import SymPlGH.Core.MixedProbeTransportRank
public import SymPlGH.Problem.Native.NativeKrausRankBound

/-!
# The transported whole-carrier Kraus range

Apply the finite-cut maximal-code bound to the actual twirled
channel. Full rank of the input current then forces the whole
two-rail passage onto the Kraus range on the opposite side.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Classical ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D Z : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D] [Fintype Z]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "host" => MarkedRectangularOperator.neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour

/-- A saturated input and an actual anchored twirl determine
an output of the same full rank. The reverse passage recovers
the complete input carrier. -/
theorem native_whole_carrier_kraus_range
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour) (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (A B : Matrix (I × D) (D × I) ℂ)
    (aIso : Aᴴ*A = 1) (aCoiso : A*Aᴴ = 1) (bIso : Bᴴ*B = 1) (bCoiso : B*Bᴴ = 1)
    (U : Matrix (I × I) Z ℂ) (inputRank : (krausColumnFactor U).rank = C.split.blockCount)
    {mass : ℕ} (positive : 0 < mass)
    (placed : NativeAnchoredChannel R host pins embed
      (normalizedGramChannel (mixedProbeFactor A B U) (mass * Fintype.card D)))
    (mate : NativeAnchoredChannel R host pins embed
      (normalizedGramChannel (mixedProbeFactor A B U) (mass * Fintype.card D))ᴴ) :
    let V := mixedProbeFactor A B U
    let cable := mixedProbePassage A B
    (krausColumnFactor V).rank = C.split.blockCount ∧ cableᴴ * cable = 1 ∧ cable * cableᴴ = 1 ∧
      (cable *ᵥ ·) '' (probeCurrent (D := D) (krausColumnSpan U) : Set (D × (I × I) → ℂ)) =
        {v | ∀ j, (fun p => v (p,j)) ∈ krausColumnSpan V} := by
  let V := mixedProbeFactor A B U
  obtain ⟨iso,coiso⟩ := mixedProbePassage_unitary A B aIso aCoiso bIso bCoiso
  have upper := C.nativeKrausRank_le_blockCount complete inhabited finite V
    (Nat.mul_pos positive Fintype.card_pos) placed mate
  have keeps := mixedProbeBlock_mem_mixedKrausSpan A B U
  have low := mixedProbeTransport_finrank_le A B (krausColumnSpan U) (krausColumnSpan V) iso keeps
  have rank (X : Type) [Fintype X] (F : Matrix (I × I) X ℂ) :
      Module.finrank ℂ (krausColumnSpan F) = (krausColumnFactor F).rank :=
    (Matrix.finrank_span_range_col _)
  rw [rank, rank, inputRank] at low
  have exactRank := Nat.le_antisymm upper low
  have dims : Module.finrank ℂ (krausColumnSpan U) = Module.finrank ℂ (krausColumnSpan V) := by
    rw [rank, rank, inputRank, exactRank]
  exact ⟨exactRank,iso,coiso,mixedProbePassage_image_target A B _ _ iso keeps dims⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
