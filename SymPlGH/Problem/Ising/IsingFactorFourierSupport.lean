module

public import SymPlGH.Problem.Ising.IsingFanStateValue
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateSmallParity

/-!
# Fourier support of a complement eigenvector

Complementing the summation word is a bijection. Its factor
sign equals the Fourier character's value on the all-ones word
at any live coefficient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube xor)
open SymPlGH SymPlGH.Core SymPlGH.Bridge SymPlGH.Core.CaiFu
open scoped Classical

variable {n : ℕ} {K : Type} [Field K]

private def complementEquiv (n : ℕ) : Cube n ≃ Cube n where
  toFun x j := !(x j)
  invFun x j := !(x j)
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp

end SymPlGH.IsingProbes
