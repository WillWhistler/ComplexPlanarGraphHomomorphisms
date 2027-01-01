module

public import SymPlGH.Paper.Section13CarriedPassage

/-!
# A passage carried through a wire (Lemma 14.24 (D), Step D)

Let `A`, `B` be label wires, `S` a passage of `A` through `B` between label wires, and `f`, `g`
passages of `A` and `B` through a wire `X`, with `F_AB = (f ⊗ 1)(1 ⊗ g)` and
`F_BA = (g ⊗ 1)(1 ⊗ f)` (`successiveCablePassage`).

* `carried_unique`: there is at most one map `S^X` with `F_BA (S ⊗ 1) = (1 ⊗ S^X) F_AB`;
* `carried_exists`: at finite type of the five wires (`CarriedFinite`) the carried passage is such a
  map, and it is a passage of `A` through `B` between label wires;
* `carried_injective`: `S ↦ S^X` is injective;
* `stepD`: the three together.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCarriedThrough

open SymPlGH.CopyPartition Matrix SymPlGH.Paper.CarriedPassage
open scoped Matrix Kronecker

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]

theorem carriedOne_kron_injective [Nonempty X] {M M' : Matrix (B × A) (A × B) ℂ}
    (h : (1 : Matrix X X ℂ) ⊗ₖ M = (1 : Matrix X X ℂ) ⊗ₖ M') : M = M' := by
  obtain ⟨x⟩ := ‹Nonempty X›
  ext p q
  have := congrFun (congrFun h (x, p)) (x, q)
  simpa using this

theorem carriedKron_one_injective [Nonempty X] {M M' : Matrix (B × A) (A × B) ℂ}
    (h : M ⊗ₖ (1 : Matrix X X ℂ) = M' ⊗ₖ (1 : Matrix X X ℂ)) : M = M' := by
  obtain ⟨x⟩ := ‹Nonempty X›
  ext p q
  have := congrFun (congrFun h (p, x)) (q, x)
  simpa using this

variable {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ}

/-- **At most one carried passage**: `F_BA (S ⊗ 1) = (1 ⊗ T) F_AB` determines `T`. -/
theorem carried_unique [Nonempty X] (hf : CheckerboardBlockProjections f)
    (hg : CheckerboardBlockProjections g) {S T T' : Matrix (B × A) (A × B) ℂ}
    (h : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S T)
    (h' : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S T') :
    T = T' := by
  have unitU := successiveCablePassage_unitary f g hf.unitary.1 hf.unitary.2 hg.unitary.1 hg.unitary.2
  unfold TypedReferenceNatural at h h'
  have e : (1 : Matrix X X ℂ) ⊗ₖ T * successiveCablePassage f g =
      (1 : Matrix X X ℂ) ⊗ₖ T' * successiveCablePassage f g := by rw [← h, ← h']
  have e2 := congrArg (· * (successiveCablePassage f g)ᴴ) e
  simp only [Matrix.mul_assoc, unitU.2, Matrix.mul_one] at e2
  exact carriedOne_kron_injective e2

/-- **The carried passage exists** at finite type of the five wires, and it is a passage of `A`
through `B` between label wires. -/
theorem carried_exists [Nonempty A] [Nonempty B] [Nonempty X] (hf : CheckerboardBlockProjections f)
    (hg : CheckerboardBlockProjections g) {S : Matrix (B × A) (A × B) ℂ} (hS : IsLabelPassage S)
    (finite : CarriedFinite f g S) :
    IsLabelPassage (carriedPassage f g S) ∧
      TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S
        (carriedPassage f g S) :=
  carriedPassage_isLabelPassage hf hg hS finite

/-- **The carried passage is injective in `S`.** -/
theorem carried_injective [Nonempty X] (hf : CheckerboardBlockProjections f)
    (hg : CheckerboardBlockProjections g) {S S' T : Matrix (B × A) (A × B) ℂ}
    (h : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S T)
    (h' : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S' T) :
    S = S' := by
  have unitV := successiveCablePassage_unitary g f hg.unitary.1 hg.unitary.2 hf.unitary.1 hf.unitary.2
  unfold TypedReferenceNatural at h h'
  have e : successiveCablePassage g f * (S ⊗ₖ (1 : Matrix X X ℂ)) =
      successiveCablePassage g f * (S' ⊗ₖ (1 : Matrix X X ℂ)) := by rw [h, h']
  have e2 := congrArg ((successiveCablePassage g f)ᴴ * ·) e
  simp only [← Matrix.mul_assoc, unitV.1, Matrix.one_mul] at e2
  exact carriedKron_one_injective e2

/-- **Step D** (Lemma 14.24 (D)): at finite type of the five wires there is exactly one map
`S^X` with `F_BA (S ⊗ 1) = (1 ⊗ S^X) F_AB`; it is a passage of `A` through `B` between label wires; and
`S ↦ S^X` is injective. -/
theorem stepD [Nonempty A] [Nonempty B] [Nonempty X] (hf : CheckerboardBlockProjections f)
    (hg : CheckerboardBlockProjections g) {S : Matrix (B × A) (A × B) ℂ} (hS : IsLabelPassage S)
    (finite : CarriedFinite f g S) :
    (∃! T, TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S T) ∧
      IsLabelPassage (carriedPassage f g S) ∧
      (∀ {S' T : Matrix (B × A) (A × B) ℂ},
        TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S T →
        TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S' T → S = S') := by
  obtain ⟨lab, slide⟩ := carried_exists hf hg hS finite
  exact ⟨⟨_, slide, fun T hT => carried_unique hf hg hT slide⟩, lab,
    fun h h' => carried_injective hf hg h h'⟩

end SymPlGH.Paper.StepsCarriedThrough
