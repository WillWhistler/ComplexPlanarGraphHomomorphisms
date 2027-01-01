module

public import SymPlGH.Encoding.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib

/-!
# Fixed finite-type bit encodings

A selected finite conical alphabet is a fixed type after the palette
and target are fixed. Enumerate it with `Fintype.equivFin`, then use
the canonical finite binary code. Its maximum encoded letter size
has an explicit finite bound independent of the source instance.
-/

@[expose] public section

namespace SymPlGH

/-- A canonical bit encoding of any fixed finite type through its
enumeration by `Fin (card α)`. -/
noncomputable def finiteTypeBitEncoding
    (α : Type) [Fintype α] [DecidableEq α] : BitEncoding α := by
  let equiv := Fintype.equivFin α
  let bits := finBitEncoding (Fintype.card α)
  exact {
    encode := fun a => bits.encode (equiv a)
    decode := fun word => (bits.decode word).map equiv.symm
    decode_encode := by
      intro a
      simp }

/-- A source-independent size bound for every letter of a fixed
finite alphabet. The sum is used only to exhibit a finite constant. -/
theorem finiteTypeBitEncoding_size_le_uniform
    (α : Type) [Fintype α] [DecidableEq α]
    (a : α) :
    (finiteTypeBitEncoding α).size a ≤
      ∑ b : α, (finiteTypeBitEncoding α).size b := by
  exact Finset.single_le_sum
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

end SymPlGH
