module

public import SymPlGH.Core.Native.NativeSourceOneNetworkValue
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Read short directed socket rows in the closed entrance

The closed value uses dependent assignments on the original wire
occurrences. A split or cup uses the same assignments written at
the original directed socket names, in their measured order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open scoped Matrix BigOperators Kronecker Classical

variable {Port : Type}

/-- The first and second original named sockets determine the
two entries of a placed pair of carrier cuts. -/
def orderedSocketPair (order : Fin 2 ≃ Port) (D : Port → Type) : (∀ p, D p) ≃ D (order 0) × D (order 1) :=
  (Equiv.piCongrLeft D order).symm.trans (piFinTwoEquiv (D ∘ order))

variable [Fintype Port] {A B : Port → Type}

variable {E V : Type} [Fintype E] [DecidableEq V] {X Y Z : E → Type}
  [∀ e, Fintype (X e)] (outVertex inVertex : E → V) (v : V)

local notation "out" => {e : E // outVertex e = v}
local notation "input" => {e : E // inVertex e = v}

variable (A₀ : ∀ e, Matrix (Y e) (X e) ℂ) (B₀ : ∀ e, Matrix (Z e) (X e) ℂ)
  (T : ∀ v, EntranceCoupon outVertex inVertex X v)

end SymPlGH.NativeOwner
