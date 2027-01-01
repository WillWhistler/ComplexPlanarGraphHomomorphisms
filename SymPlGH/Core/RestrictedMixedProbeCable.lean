module

public import SymPlGH.Core.MixedProbeCablePoint
public import SymPlGH.Core.RestrictedProbePassageLaw
public import SymPlGH.Core.RestrictedProbePassageUnitary

/-!
# Common restriction of the literal mixed probe cables

The current image of the physical cable is tested on one
probe label at a time. Its range gives the blockwise slide
in the same coordinates for all probes on the matrix host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open ChannelProjection (entries)
open scoped Matrix Classical

variable {I D E Y : Type*} [Fintype I] [Fintype D] [Fintype E] [Fintype Y]
  [DecidableEq D] [DecidableEq E] [DecidableEq Y]

omit [Fintype E] [DecidableEq E] [DecidableEq Y] in
/-- The actual current image becomes invariant blocks in every
occupied chart of that same current. -/
theorem mixedProbePassage_restrict_keeps
    (S : Submodule ℂ ((I×I) → ℂ)) (J : Matrix (I×I) Y ℂ)
    (chart : ∀ v, v ∈ S ↔ ∃ w : Y → ℂ, J *ᵥ w = v)
    (A B : Matrix (I×D) (D×I) ℂ)
    (image : (mixedProbePassage A B *ᵥ ·) '' (probeCurrent (D := D) S : Set (D×(I×I) → ℂ)) =
      {v | ∀ j, (fun p => v (p,j)) ∈ S}) (a b : D) (v : Y → ℂ) :
    ∃ w : Y → ℂ, passageBlock (mixedProbePassage A B) a b *ᵥ (J *ᵥ v) = J *ᵥ w := by
  let X : Matrix I I ℂ := Matrix.of fun i j => (J *ᵥ v) (i,j)
  have occupied : entries X ∈ S := (chart _).2 ⟨v,rfl⟩
  have kept := mixedProbeBlock_mem_of_cableImage A B S image X occupied b a
  obtain ⟨w,hw⟩ := (chart _).1 kept
  exact ⟨w,(mixedProbePassage_block_mulVec A B b a X).trans hw.symm⟩

/-- Two literal mixed cables preserving one current inherit
the same crossing in its occupied coordinates. -/
theorem ProbeHalfBraid.restrict_mixedProbeImages
    {cross : Matrix (E×D) (D×E) ℂ}
    {A B : Matrix (I×D) (D×I) ℂ} {C F : Matrix (I×E) (E×I) ℂ}
    (braid : ProbeHalfBraid cross (mixedProbePassage A B) (mixedProbePassage C F))
    (S : Submodule ℂ ((I×I) → ℂ)) (J : Matrix (I×I) Y ℂ) (iso : Jᴴ*J = 1)
    (chart : ∀ v, v ∈ S ↔ ∃ w : Y → ℂ, J *ᵥ w = v)
    (imageD : (mixedProbePassage A B *ᵥ ·) '' (probeCurrent (D := D) S : Set (D×(I×I) → ℂ)) =
      {v | ∀ j, (fun p => v (p,j)) ∈ S})
    (imageE : (mixedProbePassage C F *ᵥ ·) '' (probeCurrent (D := E) S : Set (E×(I×I) → ℂ)) =
      {v | ∀ j, (fun p => v (p,j)) ∈ S}) :
    ProbeHalfBraid cross (restrictProbePassage J (mixedProbePassage A B))
      (restrictProbePassage J (mixedProbePassage C F)) :=
  braid.restrict_ranges J iso
    (mixedProbePassage_restrict_keeps S J chart A B imageD)
    (mixedProbePassage_restrict_keeps S J chart C F imageE)

end SymPlGH.CopyPartition
