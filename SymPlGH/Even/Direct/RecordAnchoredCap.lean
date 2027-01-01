module

public import SymPlGH.Even.Direct.RecordAnchored

/-!
# Sums over concatenated colourings and re-reading an output word

Lemma 14.35: a sum
over the colourings of a concatenated word is a double sum, and a placed operator may be
re-read on a literally equal output word.

* `sum_append`: a sum over colourings of a concatenated word is a double sum.
* `exists_recast`: a placed operator on an output word with the same list of port types and
  currents as another word is a placed operator on that word with the same table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  (ι : P.field.K →+* K')

/-- A sum over appended indices is a double sum. -/
theorem sum_append {α M : Type} [Fintype α] [DecidableEq α] [AddCommMonoid M] {m n : ℕ} (F : (Fin (m+n) → α) → M) :
    ∑ y, F y = ∑ y₁ : Fin m → α, ∑ y₂ : Fin n → α, F (Fin.append y₁ y₂) := by
  rw [← (Fin.appendEquiv m n).sum_comp,Fintype.sum_prod_type]
  rfl

variable {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'}

/-- **Re-reading the output word** of a placed operator along a literal equality of the lists
of port types and currents. -/
theorem exists_recast {a b b' : ℕ} {u : Fin a → Bool} {pu : Fin a → R.PortCurrent} {v : Fin b → Bool}
    {pv : Fin b → R.PortCurrent} {v' : Fin b' → Bool} {pv' : Fin b' → R.PortCurrent}
    (G : MarkedRectangularOperator R u v pu pv) (hv : List.ofFn v = List.ofFn v')
    (hp : List.ofFn pv = List.ofFn pv') :
    ∃ (h : b' = b) (G' : MarkedRectangularOperator R u v' pu pv'),
      ∀ y x, G'.table y x = G.table (y ∘ Fin.cast h.symm) x := by
  have h : b' = b := by simpa using (congrArg List.length hv).symm
  subst h
  have hv' : v = v' := List.ofFn_injective hv
  have hp' : pv = pv' := List.ofFn_injective hp
  subst hv' hp'
  exact ⟨rfl,G,fun _ _ => rfl⟩

end SymPlGH.Record.Direct
