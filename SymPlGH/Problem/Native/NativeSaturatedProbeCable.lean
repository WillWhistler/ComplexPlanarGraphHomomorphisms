module

public import SymPlGH.Core.MixedProbeCableRange
public import SymPlGH.Problem.Native.NativeKrausRankBound

/-!
# Probe passages on a native saturated current

The exact native mixed channel gives the rank bound. Together
with the unit flips this identifies its Kraus span and makes
the full cabled passage onto the same saturated current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Classical ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "hostWord[" s "]" => MarkedRectangularOperator.neutralChannelWord s

/-- The actual mixed twirl supplies the upper rank bound needed
for the probe coefficients to preserve the saturated current. -/
theorem native_saturated_probe_cable {D Z : Type} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype Z]
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour hostWord[side] hostWord[side])).Finite)
    (A B : Matrix (I×D) (D×I) ℂ)
    (aIso : Aᴴ*A = 1) (aCoiso : A*Aᴴ = 1) (bIso : Bᴴ*B = 1) (bCoiso : B*Bᴴ = 1)
    (unitA : ∀ k, ∑ i, passageBlock A k i = 1) (unitB : ∀ k, ∑ j, passageBlock B k j = 1)
    (U : Matrix (I×I) Z ℂ) (saturated : (krausColumnFactor U).rank = C.split.blockCount)
    {mass : ℕ} (positive : 0 < mass)
    (native : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed
      (normalizedGramChannel (mixedProbeFactor A B U) (mass * Fintype.card D)))
    (mate : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed
      (normalizedGramChannel (mixedProbeFactor A B U) (mass * Fintype.card D))ᴴ) :
    let W := mixedProbePassage A B
    Wᴴ*W = 1 ∧ W*Wᴴ = 1 ∧
      (W *ᵥ ·) '' (probeCurrent (D := D) (krausColumnSpan U) : Set (D×(I×I) → ℂ)) =
        {v | ∀ j, (fun p => v (p,j)) ∈ krausColumnSpan U} := by
  have bound := C.nativeKrausRank_le_blockCount complete inhabited finite (mixedProbeFactor A B U)
    (Nat.mul_pos positive Fintype.card_pos) native mate
  rw [← saturated] at bound
  have unitary := mixedProbePassage_unitary A B aIso aCoiso bIso bCoiso
  exact ⟨unitary.1,unitary.2,
    mixedProbePassage_image_current A B (krausColumnSpan U) unitary.1
      (mixedProbeBlock_preserves_krausColumnSpan A B U unitA unitB bound)⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
