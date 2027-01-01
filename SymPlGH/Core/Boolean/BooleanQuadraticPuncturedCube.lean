module

public import SymPlGH.Core.Boolean.BooleanQuadraticCoordinatePolynomial

/-!
# Quadratic restrictions to all zero-coordinate slices

The coordinate samples determine a global candidate quadratic. On
every zero-coordinate slice its basis samples are those of the
supplied quadratic restriction. The candidate therefore agrees
with the table everywhere except possibly at the all-ones word.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

noncomputable section

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The linear subspace of words vanishing at the chosen coordinate. -/
def booleanZeroCoordinate (i : I) : Submodule (ZMod 2) (I → ZMod 2) :=
  LinearMap.ker (LinearMap.proj i)

/-- Forget the vanishing coordinate, with inverse given by inserting
zero at that coordinate. -/
def booleanZeroCoordinateEquiv (i : I) :
    booleanZeroCoordinate i ≃ₗ[ZMod 2] ({ j : I // j ≠ i } → ZMod 2) where
  toFun x := fun j => x.val j.val
  invFun y := ⟨fun j => if h : j ≠ i then y ⟨j,h⟩ else 0, by
    change (if h : i ≠ i then y ⟨i,h⟩ else 0) = 0
    simp⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    change (if h : j ≠ i then x.val j else 0) = x.val j
    by_cases different : j ≠ i
    · simp [different]
    · have equal : j = i := not_ne_iff.mp different
      subst j
      have zero : x.val i = 0 := x.property
      simp [zero]
  right_inv y := by
    funext j
    change (if h : j.val ≠ i then y ⟨j.val,h⟩ else 0) = y j
    simp [j.property]
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private theorem exists_booleanQuadratic_matching_samples (f : (I → ZMod 2) → ZMod 2)
    (vacuum : f 0 = 0) :
    ∃ (B : BilinForm (ZMod 2) (I → ZMod 2)) (phase : BooleanQuadraticRefinement B),
      (∀ i, phase (booleanBasisVector i) = f (booleanBasisVector i)) ∧
      (∀ i j, phase (booleanBasisVector i + booleanBasisVector j) =
        f (booleanBasisVector i + booleanBasisVector j)) := by
  have twice : ∀ a : ZMod 2, a + a = 0 := by decide
  have sample : ∀ a b c : ZMod 2, a + b + (c + a + b) = c := by decide
  let linear (i : I) := f (booleanBasisVector i)
  let cross (i j : I) := f (booleanBasisVector i + booleanBasisVector j) + linear i + linear j
  let phase := booleanCoordinateQuadratic linear cross
  have atSingle (i : I) : phase (booleanBasisVector i) = f (booleanBasisVector i) :=
    booleanCoordinateQuadratic_single linear cross i
  have atPair (i j : I) : phase (booleanBasisVector i + booleanBasisVector j) =
      f (booleanBasisVector i + booleanBasisVector j) := by
    have ordered (i j : I) (lt : i < j) :
        phase (booleanBasisVector i + booleanBasisVector j) =
          f (booleanBasisVector i + booleanBasisVector j) := by
      rw [show phase = booleanCoordinateQuadratic linear cross from rfl,
        booleanCoordinateQuadratic_pair linear cross i j lt]
      exact sample _ _ _
    rcases lt_trichotomy i j with less | equal | greater
    · exact ordered i j less
    · subst j
      have zero : booleanBasisVector i + booleanBasisVector i = 0 := by
        funext k
        exact twice _
      rw [zero, phase.map_zero, vacuum]
    · rw [add_comm]
      exact ordered j i greater
  exact ⟨_, phase, atSingle, atPair⟩

private theorem boolean_nonzero_is_one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

/-- Every normalized Boolean phase on at most two coordinates
has degree at most two. -/
theorem exists_booleanQuadratic_of_card_le_two (f : (I → ZMod 2) → ZMod 2)
    (vacuum : f 0 = 0) (small : Fintype.card I ≤ 2) :
    ∃ (B : BilinForm (ZMod 2) (I → ZMod 2)) (phase : BooleanQuadraticRefinement B),
      ∀ x, phase x = f x := by
  classical
  obtain ⟨B, phase, atSingle, atPair⟩ := exists_booleanQuadratic_matching_samples f vacuum
  refine ⟨B, phase, fun word => ?_⟩
  let support := Finset.univ.filter (fun i : I => word i ≠ 0)
  have coordinates (i : I) : word i = if i ∈ support then 1 else 0 := by
    by_cases zero : word i = 0
    · simp [support, zero]
    · simp [support, boolean_nonzero_is_one _ zero]
  have card : support.card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using small)
  by_cases empty : support.card = 0
  · have zero : word = 0 := by
      funext i
      rw [coordinates, Finset.card_eq_zero.mp empty]
      simp
    rw [zero, phase.map_zero, vacuum]
  by_cases one : support.card = 1
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp one
    have basis : word = booleanBasisVector i := by
      funext j
      rw [coordinates, hi]
      by_cases equal : j = i
      · simp [booleanBasisVector, equal]
      · simp [booleanBasisVector, equal, Pi.single_eq_of_ne]
    rw [basis]
    exact atSingle i
  have two : support.card = 2 := by omega
  obtain ⟨i, j, different, hij⟩ := Finset.card_eq_two.mp two
  have basis : word = booleanBasisVector i + booleanBasisVector j := by
    funext k
    rw [coordinates, hij]
    by_cases first : k = i
    · subst k
      simp [booleanBasisVector, Pi.single_eq_of_ne different]
    by_cases second : k = j
    · subst k
      simp [booleanBasisVector, Pi.single_eq_of_ne first]
    · simp [booleanBasisVector, first, second]
  rw [basis]
  exact atPair i j

/-- If all zero-coordinate sections are quadratic, one shared
quadratic agrees with the original table on their union. -/
theorem exists_booleanQuadratic_agree_on_proper_words (f : (I → ZMod 2) → ZMod 2)
    (vacuum : f 0 = 0)
    (sections : ∀ i : I, ∃ (B : BilinForm (ZMod 2) (booleanZeroCoordinate i))
      (phase : BooleanQuadraticRefinement B), ∀ x, phase x = f x.val) :
    ∃ (B : BilinForm (ZMod 2) (I → ZMod 2)) (phase : BooleanQuadraticRefinement B),
      ∀ x, (∃ i, x i = 0) → phase x = f x := by
  obtain ⟨G, phase, atSingle, atPair⟩ := exists_booleanQuadratic_matching_samples f vacuum
  refine ⟨G, phase, fun word omitted => ?_⟩
  obtain ⟨i, zero⟩ := omitted
  obtain ⟨B, localPhase, table⟩ := sections i
  classical
  let equiv := booleanZeroCoordinateEquiv i
  let basis := (Pi.basisFun (ZMod 2) { j : I // j ≠ i }).map equiv.symm
  have embeddedBasis (j : { j : I // j ≠ i }) : (basis j).val = booleanBasisVector j.val := by
    funext k
    change (if h : k ≠ i then (Pi.basisFun (ZMod 2) { j : I // j ≠ i } j) ⟨k,h⟩ else 0) = _
    by_cases hk : k ≠ i
    · simp [hk, Pi.basisFun_apply, booleanBasisVector, Pi.single_apply, Subtype.ext_iff]
    · have equal : k = i := not_ne_iff.mp hk
      subst k
      simp [booleanBasisVector, j.property.symm]
  let inclusion := (booleanZeroCoordinate i).subtype
  let restricted : BooleanQuadraticRefinement (G.comp inclusion inclusion) := {
    toFun := fun x => phase x.val
    polar := by
      intro x y
      exact phase.polar x.val y.val }
  have singles (j : { j : I // j ≠ i }) : restricted (basis j) = localPhase (basis j) := by
    change phase (basis j).val = localPhase (basis j)
    rw [table, embeddedBasis]
    exact atSingle j.val
  have pairs (j k : { j : I // j ≠ i }) :
      restricted (basis j + basis k) = localPhase (basis j + basis k) := by
    change phase ((basis j).val + (basis k).val) = localPhase (basis j + basis k)
    rw [table]
    change phase ((basis j).val + (basis k).val) = f ((basis j).val + (basis k).val)
    rw [embeddedBasis, embeddedBasis]
    exact atPair j.val k.val
  let point : booleanZeroCoordinate i := ⟨word, zero⟩
  calc
    phase word = restricted point := rfl
    _ = localPhase point := BooleanQuadraticRefinement.eq_of_basis_samples basis restricted localPhase singles pairs point
    _ = f word := table point

private theorem boolean_ne_from_flip : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide

/-- A nonquadratic table with quadratic zero-coordinate sections
is one quadratic with its all-ones entry toggled. -/
theorem exists_booleanQuadratic_with_top_defect (f : (I → ZMod 2) → ZMod 2)
    (vacuum : f 0 = 0)
    (sections : ∀ i : I, ∃ (B : BilinForm (ZMod 2) (booleanZeroCoordinate i))
      (phase : BooleanQuadraticRefinement B), ∀ x, phase x = f x.val)
    (nonquadratic : ¬ ∃ (B : BilinForm (ZMod 2) (I → ZMod 2))
      (phase : BooleanQuadraticRefinement B), ∀ x, phase x = f x) :
    ∃ (B : BilinForm (ZMod 2) (I → ZMod 2)) (phase : BooleanQuadraticRefinement B),
      ∀ x, f x = phase x + (if x = (fun _ => 1) then 1 else 0) := by
  classical
  obtain ⟨B, phase, proper⟩ := exists_booleanQuadratic_agree_on_proper_words f vacuum sections
  have omitted (word : I → ZMod 2) (different : word ≠ fun _ => 1) : ∃ i, word i = 0 := by
    by_contra! full
    exact different (funext (fun i => boolean_nonzero_is_one _ (full i)))
  have changed : f (fun _ => 1) ≠ phase (fun _ => 1) := by
    intro equal
    apply nonquadratic
    refine ⟨B, phase, fun word => ?_⟩
    by_cases full : word = fun _ => 1
    · rw [full, equal]
    · exact proper word (omitted word full)
  refine ⟨B, phase, fun word => ?_⟩
  by_cases full : word = fun _ => 1
  · rw [ite_eq_left full, full]
    exact boolean_ne_from_flip _ _ changed
  · rw [ite_eq_right full, add_zero]
    exact (proper word (omitted word full)).symm

end

end SymPlGH.Core
