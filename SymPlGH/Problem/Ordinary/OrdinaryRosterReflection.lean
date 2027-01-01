module

public import SymPlGH.Problem.Ordinary.OrdinaryRosterAssembly

/-!
# Reflect an exact ordinary roster expression

Each coupon keeps its ordered boundary and conjugates its
coefficient table. The chosen list of reflected coupons is
finite, and the structural COPY is unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedRosterAssembly

open Matrix SymPlGH
open scoped Classical BigOperators

variable {K C : Type} [Field K] [Fintype C]
  {conjugate : K →+* K} {roster : Finset (OrderedCoupon C K)}
  {copies : Finset (Finset C)}
  {one : Set (Matrix (Fin 1 → C) (Fin 1 → C) K)}
  {two : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)}

/-- Enlarge the admitted coefficient and Gram sets, keeping the
same literal ordered contractions. -/
theorem weaken {roster' : Finset (OrderedCoupon C K)}
    {one' : Set (Matrix (Fin 1 → C) (Fin 1 → C) K)}
    {two' : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)}
    (includeRoster : roster ⊆ roster') (includeOne : one ⊆ one') (includeTwo : two ⊆ two')
    {n : ℕ} {f : (Fin n → C) → K} (source : OrderedRosterAssembly conjugate roster copies one two n f) :
    OrderedRosterAssembly conjugate roster' copies one' two' n f := by
  induction source with
  | coupon mem => exact .coupon (includeRoster mem)
  | copy mem n => exact .copy mem n
  | reindex e _ ih => exact .reindex e ih
  | juxtapose _ _ first second => exact .juxtapose first second
  | join left right _ _ first second => exact .join (includeOne left) (includeOne right) first second
  | cap gram _ ih => exact .cap (includeTwo gram) ih

end SymPlGH.OrderedRosterAssembly
