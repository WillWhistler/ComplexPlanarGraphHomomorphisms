module

public import SymPlGH.Evaluation.Odd.Structure.RaisedMask
public import SymPlGH.Problem.Placed.PlacedFineClassProjection
public import SymPlGH.Problem.Placed.PlacedMaskedReturn

/-!
# The two-mask palette (Theorem 15.11)

Theorem 15.11 (the mixed half-braid of `O_L` and `O_R`, Section 15,
needs both outer codes in one palette) and Section 15.

`twoMaskPalette` is the palette of the two placed neutral masks `1_T` (left) and `1_S` (right),
and `raisedTwoMaskPalette` the same with both moduli raised to a period `N` of the interaction.
Its gadgets are legal for the original palette, so finite raw type passes to it; its two fields
are real, so the identity on labels is a marked mirror (`twoMaskMirror`); the literal masks are
placed neutral fields of it and of its transpose.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

section TwoMask

variable (tableL tableR : Fin q → P.field.K)
  (placedL : PlacedUnaryField R false 0 (tableL ∘ leftUnaryIndex))
  (placedR : PlacedUnaryField R true 0 (tableR ∘ rightUnaryIndex))

/-- The palette of two placed neutral masks, one on each shore. -/
def twoMaskPalette : PlacedUnaryPalette R where
  leftFields := [tableL]
  rightFields := [tableR]
  left_grade := fun _ => ⟨0, R.leftPositive⟩
  right_grade := fun _ => ⟨0, R.rightPositive⟩
  leftPlacement := fun j => by
    change Fin 1 at j
    have only : j = 0 := Subsingleton.elim _ _
    subst j
    change PlacedUnaryField R false ((0 : ℕ) : ZMod (R.shoreOrder false)) (tableL ∘ leftUnaryIndex)
    rw [Nat.cast_zero]
    exact placedL
  rightPlacement := fun j => by
    change Fin 1 at j
    have only : j = 0 := Subsingleton.elim _ _
    subst j
    change PlacedUnaryField R true ((0 : ℕ) : ZMod (R.shoreOrder true)) (tableR ∘ rightUnaryIndex)
    rw [Nat.cast_zero]
    exact placedR

variable (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)

/-- The two-mask palette with both moduli raised to `N`. -/
abbrev raisedTwoMaskPalette :
    ResiduePalette (twoMaskPalette tableL tableR placedL placedR).presentation :=
  (twoMaskPalette tableL tableR placedL placedR).residuePalette.raised N positive leftDivides
    rightDivides

/-- Finiteness of the rays of a word passes to the raised two-mask palette. -/
theorem raisedTwoMask_finite {n : ℕ} {word : Fin n → Bool}
    (finite : (ResidueBoundaryGadget.rays R word).Finite) :
    (ResidueBoundaryGadget.rays
      (raisedTwoMaskPalette tableL tableR placedL placedR N positive leftDivides rightDivides)
      word).Finite :=
  ResidueBoundaryGadget.finite_rays_raised _ _ _ _ _
    ((twoMaskPalette tableL tableR placedL placedR).finite_rays_of_original finite)

/-- The literal right mask, placed at the raised two-mask palette. -/
def twoMaskRightPlacement :
    PlacedUnaryField (raisedTwoMaskPalette tableL tableR placedL placedR N positive leftDivides
      rightDivides) true 0 (tableR ∘ rightUnaryIndex) := by
  let B := raisedTwoMaskPalette tableL tableR placedL placedR N positive leftDivides rightDivides
  let label : ShoreMark (twoMaskPalette tableL tableR placedL placedR).presentation true :=
    (⟨0, by decide⟩ : Fin 1)
  let F := PlacedUnaryField.ofWord B true [label]
  refine ⟨F.gadget, F.scale, F.scaleLive, ?_, ?_⟩
  · rw [F.compensated]
    have zero : EffectiveProduct.markGrade B true [label] = 0 := rfl
    rw [zero, Nat.cast_zero]
  · intro x
    rw [F.read]
    rcases x with ⟨a | b, typed⟩
    · cases typed
    · congr 1
      change (List.map _ [label]).prod = _
      rw [List.map_singleton, List.prod_singleton]
      rfl

/-- The marked mirror of the raised two-mask palette: period `N`, identity on labels. -/
def twoMaskMirror : MarkedMirrorPlacement
    (raisedTwoMaskPalette tableL tableR placedL placedR N positive leftDivides rightDivides) where
  period := N
  positive := positive
  leftDivides := dvd_refl N
  rightDivides := dvd_refl N
  leftLabel := id
  rightLabel := id
  left_grade _ := by
    change ((0 : ℕ) : ZMod N) = -((0 : ℕ) : ZMod N)
    simp
  right_grade _ := by
    change ((0 : ℕ) : ZMod N) = -((0 : ℕ) : ZMod N)
    simp

/-- The literal left mask, placed as the right field of the transposed raised two-mask palette. -/
def twoMaskLeftPlacement :
    PlacedUnaryField (raisedTwoMaskPalette tableL tableR placedL placedR N positive leftDivides
      rightDivides).transpose true 0 (tableL ∘ rightUnaryIndex) := by
  let B := (raisedTwoMaskPalette tableL tableR placedL placedR N positive leftDivides
    rightDivides).transpose
  let label : ShoreMark (twoMaskPalette tableL tableR placedL placedR).presentation.transpose true :=
    (⟨0, by decide⟩ : Fin 1)
  let F := PlacedUnaryField.ofWord B true [label]
  refine ⟨F.gadget, F.scale, F.scaleLive, ?_, ?_⟩
  · rw [F.compensated]
    have zero : EffectiveProduct.markGrade B true [label] = 0 := rfl
    rw [zero, Nat.cast_zero]
  · intro x
    rw [F.read]
    rcases x with ⟨a | b, typed⟩
    · cases typed
    · congr 1
      change (List.map _ [label]).prod = _
      rw [List.map_singleton, List.prod_singleton]
      rfl

end TwoMask

/-- At a period `N` of the interaction, `H^(N-1) = conj H` entrywise (a negative incidence is a
bundle of `N − 1` edges, Section 15). -/
theorem complexEmbedding_pow_pred {l r : ℕ} (Q : Presentation l r) {N : ℕ} (positive : 0 < N)
    (torsion : ∀ a b, Q.block a b ^ N = 1) (a : Fin l) (b : Fin r) :
    Q.field.complexEmbedding (Q.block a b ^ (N - 1)) = star (Q.field.complexEmbedding (Q.block a b)) := by
  have root : Q.field.complexEmbedding (Q.block a b) ^ N = 1 := by rw [← map_pow, torsion, map_one]
  have unit : Q.field.complexEmbedding (Q.block a b) * star (Q.field.complexEmbedding (Q.block a b)) = 1 := by
    have norm : ‖Q.field.complexEmbedding (Q.block a b)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one root positive.ne'
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm]
    simp
  have split : Q.field.complexEmbedding (Q.block a b) ^ (N - 1) * Q.field.complexEmbedding (Q.block a b) = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel positive, root]
  rw [map_pow]
  calc
    _ = Q.field.complexEmbedding (Q.block a b) ^ (N - 1) *
        (Q.field.complexEmbedding (Q.block a b) * star (Q.field.complexEmbedding (Q.block a b))) := by
      rw [unit, mul_one]
    _ = _ := by rw [← mul_assoc, split, one_mul]

end SymPlGH.TwoSorted
