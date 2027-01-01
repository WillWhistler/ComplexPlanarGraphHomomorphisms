module

public import SymPlGH.Core.CaiFuMinimalParityFace

/-!
# Parity readout of Cai–Fu's pinned support face

An even-parity equality vertex, attached to every ordered port of a
signature and leaving one port open, sums the even and odd support
sectors into a unary. On the two-point pinned face from Cai–Fu
Lemma 3.1, the two output entries are exactly the two original
nonzero table values, with no cancellation. This file proves that
local contraction algebra. It does not claim an actual planar gadget
or adaptive reduction in a fixed palette.
-/

@[expose] public section

namespace SymPlGH.Core.CaiFu

open SymPlGH.Statement

variable {K : Type} [AddCommMonoid K]

/-- The state that makes an assignment plus the open output have
even total parity. -/
def parityBit {n : ℕ} (bits : Fin n → Fin 2) : Fin 2 :=
  ⟨booleanHammingWeight bits % 2, Nat.mod_lt _ (by omega)⟩

/-- Algebraic contraction with an even-parity tensor on all input
ports and one open unary port. -/
def evenParityReadout
    (signature : Signature K 2)
    (output : Fin 2) : K :=
  ∑ bits : Fin signature.arity → Fin 2,
    if (booleanHammingWeight bits + output.val) % 2 = 0 then
      signature.table bits else 0

end SymPlGH.Core.CaiFu

namespace SymPlGH.Core.CaiFu

open SymPlGH.Statement

end SymPlGH.Core.CaiFu
