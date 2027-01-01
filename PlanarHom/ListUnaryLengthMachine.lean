/-
Adapted from `planar-homomorphisms-lean/PlanarHom/ListUnaryLengthMachine.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ListCodecMachines
public import PlanarHom.BoundedUnaryMachines
public import PlanarHom.ArithmeticCircuitPrimitives

/-! Explicit unary list lengths, bounded by their materialized input codewords. -/

@[expose] public section

namespace PlanarHom.ListUnaryLengthMachine
open PlanarHom.Complexity

theorem fp_length {α : Type} (e : BitEncoding α) :
    FP e.list BitEncoding.unaryNat List.length:=by
  have hN : FP e.list BitEncoding.unaryNat (fun xs=>(e.list.encode xs).length):=
    ⟨PlanarHom.InputLengthMachine.computer e.list⟩
  have hn:=PlanarHom.Complexity.ListCodecMachines.fp_length e
  have h:=((hN.pair hn).comp (show FP (BitEncoding.unaryNat.prod BitEncoding.nat)
    BitEncoding.unaryNat (fun p=>min p.1 p.2) from ⟨PlanarHom.BoundedUnaryMachines.computer⟩))
  exact h.congr (fun xs=>min_eq_right (BitEncoding.list_length_le e xs))

end PlanarHom.ListUnaryLengthMachine
