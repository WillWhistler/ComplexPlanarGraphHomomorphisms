module

public import SymPlGH.Core.Finite.FiniteProductFactorProportional

/-!
# Compare tied products through two pin coordinates

The two values at a pin coordinate give two facets. Each facet of
one pin intersects both facets of the other at a live entry. The
left and right factors therefore have one ratio in each group.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open scoped BigOperators Classical

variable {I G X K : Type*} [Fintype I] [Field K]

/-- Proportional reads on the four facets of two coordinates give
one ratio. Every cross-facet intersection has one live entry. -/
theorem exists_factorRatio_of_twoPinFacets (f h : X → K) (left right : X → Bool)
    (overlap : ∀ b b', ∃ x, left x = b ∧ right x = b' ∧ f x ≠ 0)
    (leftRead : ∀ b, ∃ ratio : Kˣ, ∀ x, left x = b → f x = (ratio : K) * h x)
    (rightRead : ∀ b, ∃ ratio : Kˣ, ∀ x, right x = b → f x = (ratio : K) * h x) :
    ∃ ratio : Kˣ, ∀ x, f x = (ratio : K) * h x := by
  choose lRatio lRead using leftRead
  choose rRatio rRead using rightRead
  have sameRatio (b b' : Bool) : lRatio b = rRatio b' := by
    obtain ⟨x,atLeft,atRight,live⟩ := overlap b b'
    have hLive : h x ≠ 0 := right_ne_zero_of_mul (lRead b x atLeft ▸ live)
    apply Units.ext
    exact mul_right_cancel₀ hLive ((lRead b x atLeft).symm.trans (rRead b' x atRight))
  refine ⟨rRatio false,fun x => ?_⟩
  rw [lRead (left x) x rfl, sameRatio (left x) false]

private theorem exists_pinFactorRatio (group : I → G) (onto : Function.Surjective group)
    (f h : G → X → K) (c e : Kˣ) (pin : X → Bool) (b : Bool)
    (point : X) (atPoint : pin point = b) (live : ∀ g, f g point ≠ 0)
    (read : ∀ s : I → X, (∀ i, pin (s i) = b) →
      (c : K) * (∏ i, f (group i) (s i)) = (e : K) * (∏ i, h (group i) (s i)))
    (g : G) :
    ∃ ratio : Kˣ, ∀ x, pin x = b → f g x = (ratio : K) * h g x := by
  let Pin := {x : X // pin x = b}
  let anchor : I → Pin := fun _ => ⟨point,atPoint⟩
  let left (i : I) (x : Pin) := f (group i) x.val
  let right (i : I) (x : Pin) := h (group i) x.val
  have same (s : I → Pin) :
      (c : K) * (∏ i, left i (s i)) = (e : K) * (∏ i, right i (s i)) :=
    read (fun i => (s i).val) (fun i => (s i).property)
  have nonzero : (c : K) * (∏ i, left i (anchor i)) ≠ 0 :=
    mul_ne_zero c.ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => live (group i))
  obtain ⟨i,atGroup⟩ := onto g
  obtain ⟨ratio, readFactor⟩ := exists_proportional_of_scaledProduct_eq left right _ _ anchor same nonzero i
  exact ⟨ratio, fun x atPin => by simpa only [left,right,atGroup] using readFactor ⟨x,atPin⟩⟩

/-- Equality on the four globally pinned facets of two coordinates
determines the whole product, including every mixed choice of
pin bits within and between groups. -/
theorem scaledTiedProduct_eq_of_twoPins (group : I → G) (onto : Function.Surjective group)
    (f h : G → X → K) (c e : Kˣ) (left right : X → Bool)
    (overlap : ∀ b b', ∃ x, left x = b ∧ right x = b' ∧ ∀ g, f g x ≠ 0)
    (readLeft : ∀ b (s : I → X), (∀ i, left (s i) = b) →
      (c : K) * (∏ i, f (group i) (s i)) = (e : K) * (∏ i, h (group i) (s i)))
    (readRight : ∀ b (s : I → X), (∀ i, right (s i) = b) →
      (c : K) * (∏ i, f (group i) (s i)) = (e : K) * (∏ i, h (group i) (s i))) :
    ∀ s : I → X,
      (c : K) * (∏ i, f (group i) (s i)) = (e : K) * (∏ i, h (group i) (s i)) := by
  have leftExists (g : G) (b : Bool) : ∃ r : Kˣ, ∀ x, left x = b → f g x = (r : K) * h g x := by
    obtain ⟨x,atLeft,_,live⟩ := overlap b false
    exact exists_pinFactorRatio group onto f h c e left b x atLeft live (readLeft b) g
  have rightExists (g : G) (b : Bool) : ∃ r : Kˣ, ∀ x, right x = b → f g x = (r : K) * h g x := by
    obtain ⟨x,_,atRight,live⟩ := overlap false b
    exact exists_pinFactorRatio group onto f h c e right b x atRight live (readRight b) g
  have factors (g : G) := exists_factorRatio_of_twoPinFacets
    (f g) (h g) left right
    (fun b b' => by
      obtain ⟨x,atLeft,atRight,live⟩ := overlap b b'
      exact ⟨x,atLeft,atRight,live g⟩)
    (leftExists g) (rightExists g)
  choose ratio factorEq using factors
  let weight : K := c * ∏ i, (ratio (group i) : K)
  have weighted (s : I → X) :
      (c : K) * (∏ i, f (group i) (s i)) = weight * (∏ i, h (group i) (s i)) := by
    simp only [factorEq, Finset.prod_mul_distrib, ← mul_assoc, weight]
  obtain ⟨x,atLeft,_,live⟩ := overlap false false
  have read := readLeft false (fun _ => x) (fun _ => atLeft)
  have fLive : (c : K) * (∏ i, f (group i) x) ≠ 0 :=
    mul_ne_zero c.ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => live (group i))
  have hLive : (∏ i, h (group i) x) ≠ 0 := right_ne_zero_of_mul (read ▸ fLive)
  have equal : weight = (e : K) :=
    mul_right_cancel₀ hLive ((weighted (fun _ => x)).symm.trans read)
  intro s
  rw [weighted, equal]

end SymPlGH.Core
