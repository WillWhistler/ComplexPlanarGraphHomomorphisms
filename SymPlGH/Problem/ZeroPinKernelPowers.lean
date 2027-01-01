module

public import SymPlGH.Problem.ZeroPinPartitionPolynomial
public import PlanarHom.Boolean
public import SymPlGH.Problem.Tied.TiedGridProductMaps

/-!
# Realize positive sample powers with a single tied binary

One coordinate kernel multiplies its nonconstant eigenvalue under
series composition. For a selected group the seed has eigenvalue
two. The spectator coordinates have eigenvalue zero, which stays
zero through every positive path length.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.TwoSorted (tiedBinaryWeight)
open scoped BigOperators Classical Matrix

variable {K : Type} [Field K] [CharZero K] {d : ℕ}

/-- Any number of consecutive positive powers of two are distinct
in the supplied characteristic-zero field. -/
theorem zeroPinSampleNodes_injective (count : ℕ) :
    Function.Injective (fun i : Fin count => (2 : K)^(i.val+1)) := by
  intro i j equal
  have natural : (2 : ℕ)^(i.val+1) = 2^(j.val+1) := by
    apply Nat.cast_injective (R := K)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using equal
  apply Fin.ext
  exact Nat.succ.inj (Nat.pow_right_injective (by decide) natural)

end SymPlGH.SheetSelector
