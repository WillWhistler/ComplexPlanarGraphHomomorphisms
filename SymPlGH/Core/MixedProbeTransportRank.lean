module

public import SymPlGH.Core.MixedProbeCableRange

/-!
# Rank of a current transported by a whole carrier

Every slice of the cabled current belongs to the Kraus span of
its normalized channel. The two-rail isometry compares the two
dimensions without specifying any state of the carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open ChannelProjection (entries)
open scoped Matrix Classical

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (A B : Matrix (I × D) (D × I) ℂ)

private def probeCurrentEquiv (S : Submodule ℂ ((I × I) → ℂ)) :
    probeCurrent (D := D) S ≃ₗ[ℂ] (D → S) where
  toFun v i := ⟨fun p => v.val (i,p), v.prop i⟩
  invFun f := ⟨fun p => (f p.1).val p.2, fun i => (f i).prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq D] [DecidableEq I] in
private theorem probeCurrent_finrank (S : Submodule ℂ ((I × I) → ℂ)) :
    Module.finrank ℂ (probeCurrent (D := D) S) =
      Fintype.card D * Module.finrank ℂ S := by
  rw [(probeCurrentEquiv (D := D) S).finrank_eq, Module.finrank_pi_fintype]
  simp

private abbrev swappedCable :=
  (mixedProbePassage A B).submatrix (Equiv.prodComm D (I × I)) (Equiv.refl _)

variable (S T : Submodule ℂ ((I × I) → ℂ))

private def mapBetweenProbeCurrents
    (keeps : ∀ i j X, entries X ∈ S → entries (mixedProbeBlock A B i j X) ∈ T) :
    probeCurrent (D := D) S →ₗ[ℂ] probeCurrent (D := D) T :=
  ((swappedCable A B).mulVecLin.comp (probeCurrent (D := D) S).subtype).codRestrict _
    (fun v j => mixedProbePassage_mapsTo_target A B S T keeps v.val v.prop j)

private theorem mapBetweenProbeCurrents_injective
    (iso : (mixedProbePassage A B)ᴴ * mixedProbePassage A B = 1)
    (keeps : ∀ i j X, entries X ∈ S → entries (mixedProbeBlock A B i j X) ∈ T) :
    Function.Injective (mapBetweenProbeCurrents A B S T keeps) := by
  let K := swappedCable A B
  have ki : Kᴴ * K = 1 := by
    dsimp only [K, swappedCable]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, iso, Matrix.submatrix_one_equiv]
  intro u v h
  apply Subtype.ext
  have read := congrArg Subtype.val h
  change K *ᵥ u.val = K *ᵥ v.val at read
  have unmoved := congrArg (Kᴴ *ᵥ ·) read
  rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,ki,Matrix.one_mulVec,Matrix.one_mulVec] at unmoved

/-- The image of a whole current has at least the original
current dimension on the opposite side of a nonzero carrier. -/
theorem mixedProbeTransport_finrank_le [Nonempty D]
    (iso : (mixedProbePassage A B)ᴴ * mixedProbePassage A B = 1)
    (keeps : ∀ i j X, entries X ∈ S → entries (mixedProbeBlock A B i j X) ∈ T) :
    Module.finrank ℂ S ≤ Module.finrank ℂ T := by
  have dim := LinearMap.finrank_le_finrank_of_injective
    (mapBetweenProbeCurrents_injective A B S T iso keeps)
  rw [probeCurrent_finrank, probeCurrent_finrank] at dim
  exact Nat.le_of_mul_le_mul_left dim Fintype.card_pos

/-- Matching dimensions give the entire target current tensored
with the carrier, with both sides in their original order. -/
theorem mixedProbePassage_image_target
    (iso : (mixedProbePassage A B)ᴴ * mixedProbePassage A B = 1)
    (keeps : ∀ i j X, entries X ∈ S → entries (mixedProbeBlock A B i j X) ∈ T)
    (dim : Module.finrank ℂ S = Module.finrank ℂ T) :
    (mixedProbePassage A B *ᵥ ·) '' (probeCurrent (D := D) S : Set (D × (I × I) → ℂ)) =
      {v | ∀ j, (fun p => v (p,j)) ∈ T} := by
  have same : Module.finrank ℂ (probeCurrent (D := D) S) =
      Module.finrank ℂ (probeCurrent (D := D) T) := by
    rw [probeCurrent_finrank, probeCurrent_finrank, dim]
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank same).mp
    (mapBetweenProbeCurrents_injective A B S T iso keeps)
  ext v
  constructor
  · rintro ⟨u, source, rfl⟩ j
    exact mixedProbePassage_mapsTo_target A B S T keeps u source j
  · intro target
    let w : probeCurrent (D := D) T := ⟨fun p => v (p.2,p.1), target⟩
    obtain ⟨u, hu⟩ := onto w
    refine ⟨u.val, u.prop, ?_⟩
    funext ⟨p,j⟩
    exact congrFun (congrArg Subtype.val hu) (j,p)

end SymPlGH.CopyPartition
