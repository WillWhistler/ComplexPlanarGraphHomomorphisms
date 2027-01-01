module

public import SymPlGH.Source.Permutation.PermutationSelectedSubdivision
public import SymPlGH.Source.Permutation.PermutationEulerBound
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Euler measure of selected edge subdivision

A selected edge becomes a two-edge path. The original and
subdivided systems have equivalent components, with one added
vertex per subdivided edge and the original face count.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.Permutation

open scoped Classical

variable {A : Type} (take : A → Bool)
variable (mate : Equiv.Perm A) (stable : ∀ d, take (mate d) = take d)
variable (involutive : Function.Involutive mate) (rotate : Equiv.Perm A)

def PermutationSelectedSubdivisionEuler.originalDart : SubdividedDart take → A
  | .inl d => d
  | .inr d => d.val
open PermutationSelectedSubdivisionEuler

abbrev PermutationSelectedSubdivisionEuler.oldSystem := eulerComponentSystem rotate mate
abbrev PermutationSelectedSubdivisionEuler.newSystem := eulerComponentSystem
  (selectedSubdivisionRotation take mate stable rotate) (selectedSubdivisionMate take mate stable involutive)

/-- Contracting each new two-edge path recovers the original
connected component. -/
def selectedSubdivisionComponentEquiv :
    (newSystem take mate stable involutive rotate).ComponentQuotient ≃
      (oldSystem mate rotate).ComponentQuotient := by
  let before := oldSystem mate rotate
  let after := newSystem take mate stable involutive rotate
  let original := originalDart take
  let keep : A → SubdividedDart take := Sum.inl
  have rotateNew (d : SelectedDart take) :
      after.Connected (Sum.inr d) (Sum.inr (selectedOldMate take mate stable d)) :=
    Relation.EqvGen.rel _ _ (Or.inl rfl)
  have pairedNew (d : SelectedDart take) : after.Connected (.inr d) (keep d.val) :=
    Relation.EqvGen.rel _ _ (Or.inr rfl)
  have forward (d e : SubdividedDart take) (step : after.Step d e) :
      before.Connected (original d) (original e) := by
    rcases step with moved | paired
    · change selectedSubdivisionRotation take mate stable rotate d = e at moved
      subst e
      rcases d with d | d
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    · change selectedSubdivisionMate take mate stable involutive d = e at paired
      subst e
      rcases d with d | d
      · rw [selectedSubdivisionMate_old]
        split
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · exact Relation.EqvGen.refl _
  have backward (d e : A) (step : before.Step d e) : after.Connected (keep d) (keep e) := by
    rcases step with moved | paired
    · change rotate d = e at moved
      subst e
      exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · change mate d = e at paired
      subst e
      by_cases chosen : take d = true
      · let port : SelectedDart take := ⟨d,chosen⟩
        apply Relation.EqvGen.trans _ (.inr port) _
        · exact Relation.EqvGen.symm _ _ (pairedNew port)
        · apply Relation.EqvGen.trans _ (.inr (selectedOldMate take mate stable port)) _
          · exact rotateNew port
          · exact pairedNew (selectedOldMate take mate stable port)
      · have still := (selectedSubdivisionMate_old take mate stable involutive d)
        rw [dite_eq_right chosen] at still
        exact Relation.EqvGen.rel _ _ (Or.inr still)
  refine
    { toFun := Quotient.lift (fun d => ⟦original d⟧)
        (fun _ _ h => Quotient.sound (eqvGen_map_of_rel original forward h))
      invFun := Quotient.lift (fun d => ⟦keep d⟧)
        (fun _ _ h => Quotient.sound (eqvGen_map_of_rel keep backward h))
      left_inv := ?_
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }
  intro q
  refine Quotient.inductionOn q (fun d => ?_)
  rcases d with d | d
  · rfl
  · exact Quotient.sound (Relation.EqvGen.symm _ _ (pairedNew d))

private theorem two_mul_orbitCount_of_involutive {B : Type} [Fintype B] [DecidableEq B]
    (p : Equiv.Perm B) (involutive : Function.Involutive p) (fixedFree : ∀ d, p d ≠ d) :
    2 * orbitCount p = Fintype.card B := by
  have fixed : IsEmpty {d : B // p d = d} := ⟨fun d => fixedFree d.val d.property⟩
  have support : p.supportFinset = Finset.univ := by
    ext d
    simp [fixedFree]
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have square : p ^ 2 = 1 := by
    rw [pow_two]
    exact Equiv.ext involutive
  have allTwo := Equiv.Perm.cycleType_of_pow_prime_eq_one square
  have card : p.cycleType.sum = Fintype.card B := by
    rw [Equiv.Perm.sum_cycleType,support,Finset.card_univ]
  have count : p.cycleType.sum = 2 * p.cycleType.card := by
    conv_lhs => rw [allTwo]
    simp [Nat.mul_comm]
  unfold orbitCount
  rw [Fintype.card_eq_zero,add_zero]
  exact count.symm.trans card

variable [Fintype A] [DecidableEq A]

/-- Selected edge subdivision preserves the Euler expression with
the same component count, including disconnected inputs. -/
theorem selectedSubdivision_euler (fixedFree : ∀ d, mate d ≠ d) :
    let rotation := selectedSubdivisionRotation take mate stable rotate
    let pairing := selectedSubdivisionMate take mate stable involutive
    (orbitCount rotation : ℤ) + orbitCount (rotation * pairing) -
      (Fintype.card (SubdividedDart take) / 2 : ℕ) =
    (orbitCount rotate : ℤ) + orbitCount (rotate * mate) -
      (Fintype.card A / 2 : ℕ) := by
  intro rotation pairing
  let extra := selectedOldMate take mate stable
  have newCount : 2 * orbitCount extra = Fintype.card (SelectedDart take) := by
    apply two_mul_orbitCount_of_involutive
    · intro d
      exact Subtype.ext (involutive d.val)
    · intro d same
      exact fixedFree d.val (congrArg Subtype.val same)
  have divide : Fintype.card (SubdividedDart take) / 2 =
      Fintype.card A / 2 + orbitCount extra := by
    have card : Fintype.card (SubdividedDart take) = Fintype.card A + Fintype.card (SelectedDart take) :=
      Fintype.card_sum
    rw [card,← newCount]
    omega
  rw [divide,selectedSubdivision_faceCount]
  change (orbitCount (rotate.sumCongr extra) : ℤ) + orbitCount (rotate * mate) - _ = _
  rw [orbitCount_sumCongr]
  push_cast
  ring

end SymPlGH.Source.Permutation
