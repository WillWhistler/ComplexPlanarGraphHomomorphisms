module

public import SymPlGH.Problem.Tied.TiedBinarySupport
public import SymPlGH.Problem.Tied.TiedBinaryKernel

@[expose] public section

attribute [local simp] Function.swap

/-!
# Fourier form of every member of a tied binary frame

The live diagonal factor is a tied character, which translates
Fourier labels. The remaining normalized kernel contributes the
tied product weights, including all entries that vanish.
-/

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube xor)
open SymPlGH.Core
open scoped BigOperators Classical Matrix

variable {K G : Type} [Field K] {d : ℕ}
variable {group : Fin d → G}

variable [CharZero K] (F : TiedBinaryFrame group K)

end SymPlGH.IsingProbes
