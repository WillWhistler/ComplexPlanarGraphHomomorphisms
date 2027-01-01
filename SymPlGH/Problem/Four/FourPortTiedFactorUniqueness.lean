module

public import SymPlGH.Core.TiedProductPinEquality
public import SymPlGH.Problem.Four.FourPortTiedFacetGluing

/-!
# Identify a tied four-port product from two unchanged legs
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped BigOperators Classical

variable {G K : Type} [Field K] {d : ℕ}

/-- Agreement at two different tied legs identifies the whole
product when its even entries are all nonzero. -/
theorem fourPortTiedProduct_eq_of_two_tiedLegs (group : Fin d → G)
    (onto : Function.Surjective group) (f h : G → Cube 4 → K) (j k : Fin 4) (apart : j ≠ k)
    (live : ∀ g (x : FourPortParityWord false), f g x.val ≠ 0)
    (read : ∀ s, (IsTiedFourPortLeg group j s ∨ IsTiedFourPortLeg group k s) →
      fourPortTiedProduct group f s = fourPortTiedProduct group h s) :
    fourPortTiedProduct group f = fourPortTiedProduct group h := by
  have overlap (b b' : Bool) :
      ∃ x : Cube 4, x j = b ∧ x k = b' ∧ ∀ g, f g x ≠ 0 := by
    obtain ⟨x,aLeft,aRight⟩ := exists_evenEdgeOverlap (j,b) (k,b') apart
    exact ⟨x.val,aLeft,aRight,fun g => live g x⟩
  funext s
  simpa only [Units.val_one, one_mul, fourPortTiedProduct] using
    scaledTiedProduct_eq_of_twoPins group onto f h 1 1 (fun x => x j) (fun x => x k) overlap
      (fun b x atLeft => by
        simpa only [Units.val_one, one_mul, fourPortTiedProduct] using read x (Or.inl ⟨fun _ => b,atLeft⟩))
      (fun b x atRight => by
        simpa only [Units.val_one, one_mul, fourPortTiedProduct] using read x (Or.inr ⟨fun _ => b,atRight⟩)) s

end SymPlGH.SheetSelector
