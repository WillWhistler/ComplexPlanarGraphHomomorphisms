module

public import SymPlGH.Core.OldCarrierSourceCube
public import SymPlGH.Core.OldCarrierProbeNaturality
public import SymPlGH.Core.OldCarrierTwoRailPassage
public import SymPlGH.Core.ProbeHalfBraidDualRail

/-!
# The opposite strand through a transported matrix host

The two host rails have independently labeled source cubes.
On the second rail the source crossings turn by genuine duality,
while Hermiticity of the old-carrier blocks preserves its physical
passage. The resulting square keeps all ports of the old carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {I O D : Type*} [Fintype I] [Fintype O] [Fintype D]
  [DecidableEq I] [DecidableEq O] [DecidableEq D]

omit [Fintype I] [Fintype O] [Fintype D] [DecidableEq I] [DecidableEq O] [DecidableEq D] in
private theorem bendInverseRail_oldCarrier
    (A : Matrix (I × D) (D × I) ℂ)
    (hermitian : ∀ z i, (oldCarrierPassageBlock A z i).IsHermitian) :
    bendInverseRail A = A := by
  ext ⟨z, d⟩ ⟨k, i⟩
  exact congrFun (congrFun (hermitian z i).eq d) k

omit [Fintype I] [Fintype O] [Fintype D] [DecidableEq I] [DecidableEq O] [DecidableEq D] in
private theorem oppositeProbePassage_turn_twice
    (A : Matrix (I × D) (D × I) ℂ) :
    oppositeProbePassage (oppositeProbePassage A) = A := by
  ext ⟨i, d⟩ ⟨k, z⟩
  rfl

/-- The source cube on each physical rail gives the opposite
square on the whole matrix host. The two source crossings at
each end are retained in their given order. -/
theorem oldCarrierOppositeTransport_raw
    (A : Matrix (I × D) (D × I) ℂ) (W : Matrix (D × O) (O × D) ℂ)
    (S₀ S₁ T₀ T₁ : Matrix (I × O) (O × I) ℂ)
    (first : OldCarrierSourceCube A W S₀ T₀) (second : OldCarrierSourceCube A W S₁ T₁)
    (aIso : Aᴴ * A = 1) (aCoiso : A * Aᴴ = 1)
    (sIso : S₁ᴴ * S₁ = 1) (sCoiso : S₁ * S₁ᴴ = 1)
    (tIso : T₁ᴴ * T₁ = 1) (tCoiso : T₁ * T₁ᴴ = 1)
    (aHermitian : ∀ z i, (oldCarrierPassageBlock A z i).IsHermitian)
    (sHermitian : ∀ z i, (passageBlock S₁ z i).IsHermitian)
    (tHermitian : ∀ z i, (passageBlock T₁ z i).IsHermitian) :
    let cable := mixedProbePassage A (oppositeProbePassage A)
    successiveCarrierPassage (mixedProbePassage S₀ S₁) W * ((1 : Matrix O O ℂ) ⊗ₖ cable) =
      (cable ⊗ₖ (1 : Matrix O O ℂ)) * successiveCarrierPassage W (mixedProbePassage T₀ T₁) := by
  intro cable
  have left := (oldCarrier_slide_iff_probeNatural A W S₀ T₀).mp (first.slide aIso aCoiso)
  have right := (oldCarrier_slide_iff_probeNatural A W S₁ T₁).mp (second.slide aIso aCoiso)
  have source := successiveCablePassage_unitary S₁ A sIso sCoiso aIso aCoiso
  have target := successiveCablePassage_unitary A T₁ aIso aCoiso tIso tCoiso
  have turned := bendInverseRail_natural right source.2 target.1
  rw [bendInverseRail_successiveCablePassage, bendInverseRail_successiveCablePassage,
    bendInverseRail_eq_opposite sHermitian, bendInverseRail_eq_opposite tHermitian,
    bendInverseRail_oldCarrier A aHermitian] at turned
  have paired := left.successiveCarrier turned
  rw [successiveCarrierPassage_successiveCablePassage,
    successiveCarrierPassage_successiveCablePassage] at paired
  apply (oldCarrier_slide_iff_probeNatural cable W
    (mixedProbePassage S₀ S₁) (mixedProbePassage T₀ T₁)).mpr
  change MatrixPassNatural
    (successiveCablePassage (successiveCarrierPassage S₀ (oppositeProbePassage S₁))
      (successiveCarrierPassage A (oppositeProbePassage (oppositeProbePassage A))))
    (successiveCablePassage (successiveCarrierPassage A (oppositeProbePassage (oppositeProbePassage A)))
      (successiveCarrierPassage T₀ (oppositeProbePassage T₁))) W
  rw [oppositeProbePassage_turn_twice]
  exact paired

end SymPlGH.CopyPartition
