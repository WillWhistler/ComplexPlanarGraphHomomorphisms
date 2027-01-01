module

public import SymPlGH.Problem.Native.NativeSaturatedSpatial
public import SymPlGH.Core.SplitExpectationAtomNormalizer

/-!
# The physical saturated current normalizes its common code

The two returns have the same expectation, so the verification
unitary carries the fixed algebra onto itself. The physical
Choi chart uses the conjugated unitary. The common expectation
is real, so the same normalizer proof applies to that chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "E" => C.expectation
local notation "codeFactor" => transportedKrausFactor C.split.unitary
  (splitBlockKrausFactor C.split.size C.split.multiplicity)

/-- The common expectation is fixed by coefficient conjugation. -/
theorem expectation_mapStar_eq : (E).map (starRingEnd ℂ) = E := by
  ext i j
  change star (E i j) = E i j
  have hermitian : Eᴴ = E := C.member.2.1
  exact (congrFun (congrFun hermitian j) i).trans (congrFun (congrFun C.transpose i) j)

private theorem expectation_fixed_mapStar (X : Matrix I I ℂ)
    (fixed : E *ᵥ entries X = entries X) :
    E *ᵥ entries (X.map (starRingEnd ℂ)) = entries (X.map (starRingEnd ℂ)) := by
  funext p
  have h := congrArg (starRingEnd ℂ) (congrFun fixed p)
  rw [(starRingEnd ℂ).map_mulVec,C.expectation_mapStar_eq] at h
  exact h

private theorem spatialCurrent_fixedPreimages
    (S : Matrix (I×I) (I×I) ℂ) (initial : Sᴴ*S = E) (final : S*Sᴴ = E)
    (W : Matrix I I ℂ) (spatial : S = normalizedGramChannel (leftKrausFactor W codeFactor) 1) :
    ∀ X : Matrix I I ℂ, E *ᵥ entries X = entries X →
      ∃ Y : Matrix I I ℂ, E *ᵥ entries Y = entries Y ∧ X = W*Y*Wᴴ := by
  have hermitian : Eᴴ = E := C.member.2.1
  have projector : IsIdempotentElem (Sᴴ*S) := initial.symm ▸ C.member.2.2
  have absorb : S*E = S := initial ▸ mul_adjointProduct_eq_of_idempotent S projector
  have adjoint : E*Sᴴ = Sᴴ := by
    simpa only [Matrix.conjTranspose_mul,hermitian] using congrArg Matrix.conjTranspose absorb
  intro X fixed
  let Y : Matrix I I ℂ := Matrix.of fun i j => (Sᴴ *ᵥ entries X) (i,j)
  have keeps : E *ᵥ entries Y = entries Y := by
    change E *ᵥ (Sᴴ *ᵥ entries X) = Sᴴ *ᵥ entries X
    rw [Matrix.mulVec_mulVec,adjoint]
  refine ⟨Y,keeps,?_⟩
  have onto : S *ᵥ entries Y = entries X := by
    change S *ᵥ (Sᴴ *ᵥ entries X) = entries X
    rw [Matrix.mulVec_mulVec,final,fixed]
  have unchanged : applyNormalizedGramChannel codeFactor 1 Y = Y := by
    rw [C.split.read] at keeps
    ext i j
    exact congrFun keeps (i,j)
  rw [spatial] at onto
  change entries (applyNormalizedGramChannel (leftKrausFactor W codeFactor) 1 Y) = entries X at onto
  rw [apply_leftKrausFactor,unchanged] at onto
  ext i j
  exact (congrFun onto (i,j)).symm

/-- The unitary in the physical Choi chart sends each common
atom to exactly one common atom with coefficient one. -/
theorem spatialCurrent_atomPermutation (inhabited : Nonempty I)
    (S : Matrix (I×I) (I×I) ℂ) (initial : Sᴴ*S = E) (final : S*Sᴴ = E)
    (W : Matrix I I ℂ) (iso : Wᴴ*W=1)
    (spatial : S = normalizedGramChannel (leftKrausFactor W codeFactor) 1) :
    let V := W.map (starRingEnd ℂ)
    ∃ σ : Equiv.Perm (Fin C.split.blockCount), ∀ a, V * C.split.codeAtom a * Vᴴ = C.split.codeAtom (σ a) := by
  let V := W.map (starRingEnd ℂ)
  let starMap := starRingEnd ℂ
  have starConj (X : Matrix I I ℂ) : Xᴴ.map starMap = (X.map starMap)ᴴ :=
    Matrix.conjTranspose_map starMap (fun _ => rfl)
  have vi : Vᴴ*V=1 := by
    have h := congrArg (fun X : Matrix I I ℂ => X.map starMap) iso
    rwa [Matrix.map_mul,starConj,Matrix.map_one _ (map_zero _) (map_one _)] at h
  obtain ⟨a, _⟩ := C.split.exists_multiplicity_one_of_uniform inhabited C.member.1.uniform
  apply C.split.exists_atomPermutation_of_fixedPreimages C.oneMultiplicity (C.split.size a)
    (C.split.size_pos a) (fun b => C.uniformSize b a) V vi
  intro X fixed
  obtain ⟨Y,kept,read⟩ := C.spatialCurrent_fixedPreimages S initial final W spatial _
    (C.expectation_fixed_mapStar X fixed)
  refine ⟨Y.map starMap,C.expectation_fixed_mapStar Y kept,?_⟩
  have reflected := congrArg (fun Z : Matrix I I ℂ => Z.map starMap) read
  have involution : (X.map starMap).map starMap = X := by
    ext i j
    exact star_star _
  rwa [involution,Matrix.map_mul,Matrix.map_mul,starConj] at reflected

/-- In the original channel coefficients, the same implementing
unitary permutes the common code atoms. -/
theorem spatialCurrent_atomPermutation_on_host (inhabited : Nonempty I)
    (S : Matrix (I×I) (I×I) ℂ) (initial : Sᴴ*S = E) (final : S*Sᴴ = E)
    (W : Matrix I I ℂ) (iso : Wᴴ*W=1)
    (spatial : S = normalizedGramChannel (leftKrausFactor W codeFactor) 1) :
    ∃ σ : Equiv.Perm (Fin C.split.blockCount), ∀ a, W * C.split.codeAtom a * Wᴴ = C.split.codeAtom (σ a) := by
  obtain ⟨a, _⟩ := C.split.exists_multiplicity_one_of_uniform inhabited C.member.1.uniform
  exact C.split.exists_atomPermutation_of_fixedPreimages C.oneMultiplicity (C.split.size a)
    (C.split.size_pos a) (fun b => C.uniformSize b a) W iso
    (C.spatialCurrent_fixedPreimages S initial final W spatial)

end SymPlGH.TwoSorted.NativeUniformCodeModel
