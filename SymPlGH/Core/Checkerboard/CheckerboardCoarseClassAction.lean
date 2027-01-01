module

public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndDiagonal

/-!
# The fine passage on its invariant coarse classes

The uniform inclusion of the coarse classes turns the block
intertwining equation into an exact fibre sum. Multiplication
on the fine class COPY gives the left action and the second
COPY law on the restricted coarse passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {I J C : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype C] [DecidableEq C]

local notation "δ" => carryCoarseDelta

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
/-- The coarse block is the sum across the input fibre, at any
fine coordinate in the specified output fibre. -/
theorem coarseClassPassage_fibre_sum
    (parent : J → C) (W : Matrix J C ℂ) (scalar : ℂ) (live : scalar ≠ 0)
    (placement : ∀ j c, W j c = if parent j = c then scalar else 0)
    (M : Matrix (J × I) (I × J) ℂ) (iso : Wᴴ * W = 1)
    (keeps : ∀ z y (v : C → ℂ), ∃ w : C → ℂ,
      passageBlock M z y *ᵥ (W *ᵥ v) = W *ᵥ w)
    (z y : I) (j : J) (h : C) :
    passageBlock (restrictProbePassage W M) z y (parent j) h =
      ∑ k : J, if parent k = h then passageBlock M z y j k else 0 := by
  have slide := restrictProbePassage_block_slide W iso M keeps z y
  have read := congrArg (fun N : Matrix J C ℂ => N j h) slide
  rw [Matrix.mul_apply, Matrix.mul_apply] at read
  rw [show (∑ k : C, W j k * passageBlock (restrictProbePassage W M) z y k h) =
      scalar * passageBlock (restrictProbePassage W M) z y (parent j) h by
    simp only [placement, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]] at read
  apply mul_left_cancel₀ live
  rw [← read, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases same : parent k = h <;> simp [placement, same, mul_comm]

/-- Naturality of multiplication with the restricted coarse
passage gives the literal left action on the fine class. -/
theorem coarseClassPassage_leftAction
    (parent : J → C) (W : Matrix J C ℂ) (scalar : ℂ) (live : scalar ≠ 0)
    (placement : ∀ j c, W j c = if parent j = c then scalar else 0)
    (M : Matrix (J × I) (I × J) ℂ) (iso : Wᴴ * W = 1)
    (keeps : ∀ z y (v : C → ℂ), ∃ w : C → ℂ,
      passageBlock M z y *ᵥ (W *ᵥ v) = W *ᵥ w)
    (copy : let S := secondProbeExchange M
      MatrixPassNatural (successiveCablePassage S S) S (coordinateCopy (C := J))ᴴ)
    (z y : I) (jo ji : J) (h : C) :
    passageBlock M z y jo ji * δ (parent ji) h =
      ∑ k, passageBlock (restrictProbePassage W M) k y (parent jo) h * passageBlock M z k jo ji := by
  let S := secondProbeExchange M
  have product := (matrixPassNatural_copyProduct_iff S).mp copy
  rw [show (∑ k, passageBlock (restrictProbePassage W M) k y (parent jo) h * passageBlock M z k jo ji) =
      ∑ k, ∑ j, if parent j = h then passageBlock M z k jo ji * passageBlock M k y jo j else 0 by
    simp_rw [coarseClassPassage_fibre_sum parent W scalar live placement M iso keeps, Finset.sum_mul,
      ite_mul, zero_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_comm]]
  rw [Finset.sum_comm]
  have factor (j : J) :
      (∑ k, if parent j = h then passageBlock M z k jo ji * passageBlock M k y jo j else 0) =
        if parent j = h then (passageBlock S jo ji * passageBlock S jo j) z y else 0 := by
    by_cases hp : parent j = h
    · simp only [hp, ite_true, Matrix.mul_apply]
      rfl
    · simp [hp]
  simp_rw [factor, product]
  by_cases hit : parent ji = h
  · rw [Finset.sum_eq_single ji]
    · simp [hit, carryCoarseDelta, S, secondProbeExchange, passageBlock]
    · intro j _ different
      simp [different.symm]
    · simp
  · simp only [carryCoarseDelta, hit, ite_false, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro j _
    by_cases same : ji = j
    · subst j
      simp [hit]
    · simp [same]

/-- COPY on the new class coordinate follows from the fine COPY
and the fact that every coarse output has a fine representative. -/
theorem coarseClassPassage_copyRight
    (parent : J → C) (onto : Function.Surjective parent)
    (W : Matrix J C ℂ) (scalar : ℂ) (live : scalar ≠ 0)
    (placement : ∀ j c, W j c = if parent j = c then scalar else 0)
    (M : Matrix (J × I) (I × J) ℂ) (iso : Wᴴ * W = 1)
    (keeps : ∀ z y (v : C → ℂ), ∃ w : C → ℂ,
      passageBlock M z y *ᵥ (W *ᵥ v) = W *ᵥ w)
    (copy : let S := secondProbeExchange M
      MatrixPassNatural (successiveCablePassage S S) S (coordinateCopy (C := J))ᴴ) :
    let G := secondProbeExchange (restrictProbePassage W M)
    MatrixPassNatural (successiveCablePassage G G) G (coordinateCopy (C := C))ᴴ := by
  intro G
  apply (matrixPassNatural_copyProduct_iff G).mpr
  intro co h₁ h₂
  ext z y
  obtain ⟨j,rfl⟩ := onto co
  let U := restrictProbePassage W M
  have read (u v : I) (h : C) := coarseClassPassage_fibre_sum parent W scalar live placement M iso keeps u v j h
  change (∑ k, passageBlock U z k (parent j) h₁ * passageBlock U k y (parent j) h₂) = _
  have sumAction (k : I) :
      passageBlock U z k (parent j) h₁ * passageBlock U k y (parent j) h₂ =
        ∑ i, if parent i = h₁ then
          passageBlock U k y (parent j) h₂ * passageBlock M z k j i else 0 := by
    rw [show passageBlock U z k (parent j) h₁ = _ from read z k h₁, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hit : parent i = h₁ <;> simp [hit, mul_comm]
  simp_rw [sumAction]
  rw [Finset.sum_comm]
  have inner (i : J) :
      (∑ k, if parent i = h₁ then passageBlock U k y (parent j) h₂ * passageBlock M z k j i else 0) =
        if parent i = h₁ then passageBlock M z y j i * δ (parent i) h₂ else 0 := by
    by_cases hit : parent i = h₁
    · simp only [ite_eq_left hit]
      exact (coarseClassPassage_leftAction parent W scalar live placement M iso keeps
        copy z y j i h₂).symm
    · simp [hit]
  simp_rw [inner]
  rw [Matrix.ite_apply]
  change (∑ i, if parent i = h₁ then passageBlock M z y j i * δ (parent i) h₂ else 0) =
    if h₁ = h₂ then passageBlock U z y (parent j) h₁ else 0
  by_cases same : h₁ = h₂
  · subst h₂
    rw [ite_eq_left rfl, read]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hit : parent i = h₁ <;> simp [hit, carryCoarseDelta]
  · rw [ite_eq_right same]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hit : parent i = h₁ <;> simp [hit, carryCoarseDelta, same]

/-- The second unit flip is the sum of all fine inputs, grouped
into the actual coarse fibres. -/
theorem coarseClassPassage_units
    (parent : J → C) (onto : Function.Surjective parent)
    (W : Matrix J C ℂ) (scalar : ℂ) (live : scalar ≠ 0)
    (placement : ∀ j c, W j c = if parent j = c then scalar else 0)
    (M : Matrix (J × I) (I × J) ℂ) (iso : Wᴴ * W = 1)
    (keeps : ∀ z y (v : C → ℂ), ∃ w : C → ℂ,
      passageBlock M z y *ᵥ (W *ᵥ v) = W *ᵥ w)
    (laws : CheckerboardBlockProjections M)
    (units : ProbeExchangeUnits M) :
    ProbeExchangeUnits (restrictProbePassage W M) := by
  constructor
  · intro co z ci
    have blocks := laws.restrictProbe W iso keeps
    simpa only [Matrix.sum_apply, Matrix.one_apply, passageBlock] using
      congrArg (fun A : Matrix C C ℂ => A co ci) (blocks.rowSum z)
  · intro co z y
    obtain ⟨j,rfl⟩ := onto co
    change (∑ h, passageBlock (restrictProbePassage W M) z y (parent j) h) = _
    simp_rw [coarseClassPassage_fibre_sum parent W scalar live placement M iso keeps]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, passageBlock] using units.second j z y

end SymPlGH.CopyPartition
