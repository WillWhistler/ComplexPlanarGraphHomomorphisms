/-
Adapted from `planar-homomorphisms-lean/PlanarHom/UnaryNatConversionMachine.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.RestrictedIterationMachine
public import PlanarHom.GraphParallelCode

/-! Actual unary-to-canonical-binary conversion by bounded successor iteration. -/

@[expose] public section

namespace PlanarHom.UnaryNatConversionMachine
open Turing Polynomial PlanarHom.Complexity PlanarHom.BinaryArithmetic

theorem successor_iterate (n : ℕ) : (fun x : ℕ=>x+1)^[n] 0=n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [Function.iterate_succ_apply',ih]

noncomputable def computer :
    TM2ComputableInPolyTime BitEncoding.unaryNat.toFinEncoding.encode BitEncoding.nat.toFinEncoding.encode id:=by
  let c:=PlanarHom.BoundedIterationMachine.fromSeedComputer BitEncoding.nat (fun x=>x+1) 0
    successorComputable X (fun n i hi=>by
      simpa only [successor_iterate,Polynomial.eval_X] using (encodeNat_length_le i).trans hi)
  have he : (fun n=>(fun x : ℕ=>x+1)^[n] 0)=id:=funext successor_iterate
  rw [he] at c
  exact c

theorem fp_conversion : FP BitEncoding.unaryNat BitEncoding.nat id:=⟨computer⟩

end PlanarHom.UnaryNatConversionMachine
