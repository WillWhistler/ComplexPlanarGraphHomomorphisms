module

public import SymPlGH.Core.Finite.FinitePrimaryPrintedBlockInclusion

/-!
# Cardinality decrease after a printed primary block split

The printed unit Gram block gives an actual product equivalence. Its
cardinality identity supplies a well-founded measure for repeated
cyclic and two-generator elimination. An ambient exponent bound also
passes to the orthogonal remainder.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

/-- A printed residue block of rank `r` removes exactly `m ^ r`
elements from the ambient finite group. -/
theorem printedBlock_card_of_addEquiv
    {A B : Type*} [Fintype A] [Fintype B]
    [AddCommGroup A] [AddCommGroup B]
    (m r : ℕ) (hm : 0 < m)
    (equiv : ((Fin r → ZMod m) × B) ≃+ A) :
    Fintype.card A = m ^ r * Fintype.card B := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hcard := (Fintype.card_congr equiv.toEquiv).symm
  simpa [Fintype.card_prod, Fintype.card_fun] using hcard

end SymPlGH.Core
