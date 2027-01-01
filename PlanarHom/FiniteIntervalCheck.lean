/-
Adapted from `planar-homomorphisms-lean/PlanarHom/FiniteIntervalCheck.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.Data.Fin.Basic
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-! Join independently kernel-checked finite intervals without normalizing one
large nested universal decision tree. -/

@[expose] public section

namespace PlanarHom.FiniteIntervalCheck
 theorem append (P : ℕ → Prop) (a n m : ℕ)
    (hl : ∀i : Fin n,P (a+i.val)) (hr : ∀i : Fin m,P (a+n+i.val)) :
    ∀i : Fin (n+m),P (a+i.val) := by
  intro i
  refine Fin.addCases (fun j => hl j) (fun j => ?_) i
  change P (a+(n+j.val))
  simpa only [Nat.add_assoc] using hr j
end PlanarHom.FiniteIntervalCheck
