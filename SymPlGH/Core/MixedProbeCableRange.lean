module

public import SymPlGH.Core.MixedProbeCableUnitary

/-!
# The mixed cable is onto its preserved current

The coefficients act on all vectors in the supported matrix
host. Reindexing the target puts both copies of the support
in the same finite-dimensional subspace. The unitary then
restricts to an invertible map of that subspace.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open ChannelProjection (entries)
open scoped Matrix Classical

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]
  (A B : Matrix (I×D) (D×I) ℂ) (S : Submodule ℂ ((I×I) → ℂ))

omit [DecidableEq D] [Fintype D] [Fintype I] in
/-- Vectors of a probe next to the matrix host with every occupied
probe slice in the same current. -/
def probeCurrent : Submodule ℂ (D×(I×I) → ℂ) where
  carrier := {v | ∀ i, (fun p => v (i,p)) ∈ S}
  zero_mem' _ := S.zero_mem
  add_mem' a b i := S.add_mem (a i) (b i)
  smul_mem' c _a h i := S.smul_mem c (h i)

local notation "L" => mixedProbePassage A B

/-- Coefficientwise containment suffices for every superposition
of probe labels on the whole input host. -/
theorem mixedProbePassage_mapsTo_target
    (T : Submodule ℂ ((I×I) → ℂ))
    (preserves : ∀ i j X, entries X ∈ S → entries (mixedProbeBlock A B i j X) ∈ T)
    (v : D×(I×I) → ℂ) (mem : v ∈ probeCurrent (D := D) S) (j : D) :
    (fun p => (L *ᵥ v) (p,j)) ∈ T := by
  let X (i : D) : Matrix I I ℂ := Matrix.of fun a b => v (i,(a,b))
  let part (i : D) : D×(I×I) → ℂ := fun p => if p.1 = i then entries (X i) p.2 else 0
  have split : v = ∑ i, part i := by
    funext ⟨i,p⟩
    simp only [Finset.sum_apply,part]
    rw [Finset.sum_eq_single i]
    · simp [X,entries]
    · intro k _ off
      simp [Ne.symm off]
    · simp
  have sumRead : (fun p => (L *ᵥ v) (p,j)) = ∑ i, entries (mixedProbeBlock A B i j (X i)) := by
    funext ⟨a,b⟩
    change ((L).mulVecLin v) ((a,b),j) = _
    rw [split, map_sum]
    simp only [Finset.sum_apply, Matrix.mulVecLin_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact mixedProbePassage_mulVec_single A B i j (X i) a b
  rw [sumRead]
  exact Submodule.sum_mem T (fun i _ => preserves i j (X i) (mem i))

/-- Coefficientwise preservation suffices for every superposition
of probe labels on the whole input host. -/
theorem mixedProbePassage_mapsTo_current
    (preserves : ∀ i j X, entries X ∈ S → entries (mixedProbeBlock A B i j X) ∈ S)
    (v : D×(I×I) → ℂ) (mem : v ∈ probeCurrent (D := D) S) (j : D) :
    (fun p => (L *ᵥ v) (p,j)) ∈ S :=
  mixedProbePassage_mapsTo_target A B S S preserves v mem j

variable [DecidableEq I]

/-- A unitary mixed cable is onto the supported target when all its
coefficients preserve the source current on each probe slice. -/
theorem mixedProbePassage_image_current
    (iso : Lᴴ*L = 1)
    (preserves : ∀ i j X, entries X ∈ S → entries (mixedProbeBlock A B i j X) ∈ S) :
    (L *ᵥ ·) '' (probeCurrent (D := D) S : Set (D×(I×I) → ℂ)) =
      {v | ∀ j, (fun p => v (p,j)) ∈ S} := by
  let T := probeCurrent (D := D) S
  let switch := Equiv.prodComm D (I×I)
  let K := (L).submatrix switch (Equiv.refl (D×(I×I)))
  have ki : Kᴴ * K = 1 := by
    rw [show K = (L).submatrix switch (Equiv.refl (D×(I×I))) from rfl,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, iso, Matrix.submatrix_one_equiv]
  have stable (x : T) : (K.mulVecLin.comp T.subtype) x ∈ T := by
    intro j
    exact mixedProbePassage_mapsTo_current A B S preserves x.1 x.2 j
  let f : T →ₗ[ℂ] T := (K.mulVecLin.comp T.subtype).codRestrict T stable
  have injective : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    have h := congrArg Subtype.val eq
    change K *ᵥ x.1 = K *ᵥ y.1 at h
    have unmoved := congrArg (Kᴴ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ki, Matrix.one_mulVec, Matrix.one_mulVec] at unmoved
  have onto := LinearMap.injective_iff_surjective.mp injective
  ext v
  constructor
  · rintro ⟨x,mem,rfl⟩ j
    exact mixedProbePassage_mapsTo_current A B S preserves x mem j
  · intro mem
    let x : T := ⟨fun p => v (p.2,p.1),mem⟩
    obtain ⟨u,eq⟩ := onto x
    refine ⟨u.1,u.2,?_⟩
    funext ⟨p,i⟩
    exact congrFun (congrArg Subtype.val eq) (i,p)

end SymPlGH.CopyPartition
