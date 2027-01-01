module

public import SymPlGH.Problem.Odd.OddDerivativeCubeFourier
public import SymPlGH.Problem.Odd.OddDerivativeCubeSummation

/-!
# The derivative-cube read at a complete character factor

With the signed edge tables and conjugate corner fields identified,
the tensor is the affine corner sum times one factor of the group
order per face. This gives both the coset zero case and the exact
phase on its live terminal colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube

open SymPlGH.TwoSorted.StarCube (Face Corner Axis evenCorner)
open scoped BigOperators ComplexConjugate Classical

/-- A product over the eight cube corners written out term by term. -/
theorem prod_corner_terms {K : Type*} [CommMonoid K] (f : Corner → K) :
    ∏ i : Corner, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
  change f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * (f 7 * 1))))))) = _
  simp only [mul_one,mul_assoc]

private theorem excludes_port {c : Corner} (not0 : c ≠ 0) (not4 : c ≠ 4) :
    Sum.inr c ∉ Set.range ports := by
  rintro ⟨i,hi⟩
  fin_cases i
  · exact not0 ((Sum.inr.inj hi).symm)
  · exact not4 ((Sum.inr.inj hi).symm)

variable {l r : ℕ} {P : Presentation l r}
variable (embed : P.field.K →+* ℂ)

/-- Under the stated readings of the positive and negative mark products, the embedded product of
    the pinned corner weights is the signed corner field when corners 0 and 4 carry the pin
    colours, and 0 otherwise. -/
theorem mapped_corner_weights {A : Type*}
    (state : Fin r → A) (f : A → ℂ) (colour : Fin 2 → Fin r)
    (pos neg : List (Fin P.rightFields.length))
    (posRead : ∀ j, embed ((pos.map fun i => P.rightFields.get i j).prod) = f (state j))
    (negRead : ∀ j, embed ((neg.map fun i => P.rightFields.get i j).prod) = conj (f (state j)))
    (v : Corner → Fin r) :
    (∏ c, embed (pinnedMarkWeight P.rightFields.get
      (cornerMarks pos neg c) (pinCorners colour c) (v c))) =
      if v 0 = colour 0 ∧ v 4 = colour 1 then signedCornerField f (state ∘ v) else 0 := by
  let weight (c : Corner) := embed (pinnedMarkWeight P.rightFields.get
    (cornerMarks pos neg c) (pinCorners colour c) (v c))
  have interior (c : Corner) (not0 : c ≠ 0) (not4 : c ≠ 4) : weight c =
      if evenCorner c then f (state (v c)) else conj (f (state (v c))) := by
    dsimp only [weight]
    rw [cornerMarks,ite_eq_right (excludes_port not0 not4)]
    by_cases h : evenCorner c = true
    · simpa [pinnedMarkWeight,pinCorners,not0,not4,h] using posRead (v c)
    · simpa [pinnedMarkWeight,pinCorners,not0,not4,h] using negRead (v c)
  have first : weight 0 = if v 0 = colour 0 then 1 else 0 := by
    have hit : Sum.inr (0 : Corner) ∈ Set.range ports := ⟨0,rfl⟩
    dsimp only [weight]
    rw [cornerMarks,ite_eq_left hit]
    by_cases same : v 0 = colour 0 <;> simp [pinnedMarkWeight,pinCorners,same]
  have last : weight 4 = if v 4 = colour 1 then 1 else 0 := by
    have hit : Sum.inr (4 : Corner) ∈ Set.range ports := ⟨1,rfl⟩
    dsimp only [weight]
    rw [cornerMarks,ite_eq_left hit]
    by_cases same : v 4 = colour 1 <;> simp [pinnedMarkWeight,pinCorners,same]
  change (∏ c, weight c) = _
  rw [prod_corner_terms,first,last,interior 1 (by decide) (by decide),interior 2 (by decide) (by decide),
    interior 3 (by decide) (by decide),interior 5 (by decide) (by decide),interior 6 (by decide) (by decide),
    interior 7 (by decide) (by decide)]
  by_cases e0 : v 0 = colour 0 <;> by_cases e4 : v 4 = colour 1 <;>
    simp [signedCornerField,e0,e4,show evenCorner 1 = false by decide,show evenCorner 2 = false by decide,
      show evenCorner 3 = true by decide,show evenCorner 5 = true by decide,
      show evenCorner 6 = true by decide,show evenCorner 7 = false by decide]

end SymPlGH.TwoSorted.DerivativeCube
