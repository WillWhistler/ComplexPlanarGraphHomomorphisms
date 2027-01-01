/-
Copied from `planar-homomorphisms-lean/PlanarHom/ListHeaderNormalization.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ValidEncodedLists
public import PlanarHom.StructuralCodeNormalizers

/-! Normalize a raw accepted list's length header while retaining all original
item words, making generic typed list mapping available for recursive decoding. -/

@[expose] public section

namespace PlanarHom.Complexity.BitEncoding
open Turing PlanarHom.MachineComposition PlanarHom.MachinePairing
open ValidWord

noncomputable def listRawPair {α : Type} (e : BitEncoding α) (w : ValidWord e.list) : Bits × Bits:=
  ((listParts e w).header,frames ((listParts e w).items.map ValidWord.raw))

/-- This is a literal input-codeword view, not a free runtime decoder. -/
theorem listRawPair_encode {α : Type} (e : BitEncoding α) (w : ValidWord e.list) :
    (bits.prod bits).encode (listRawPair e w)=(ValidWord.encoding e.list).encode w:=
  (listParts e w).raw_eq.symm

/-- The natural-header decoder runs on the real raw bits. Accepted item words
are preserved as distinct typed valid-word values until the next map stage. -/
noncomputable def listHeaderComputer {α : Type} (e : BitEncoding α) :
    TM2ComputableInPolyTime (ValidWord.encoding e.list).toFinEncoding.encode
      (ValidWord.encoding e).list.toFinEncoding.encode (fun w=>(listParts e w).items):=by
  let headerMap:=productMapComputers PlanarHom.NatCanonicalizationMachine.decodeComputer
    (idComputableInPolyTime bits.toFinEncoding.encode)
  let c:=transportInputComputer (ValidWord.encoding e.list) (bits.prod bits) (nat.prod bits)
    (listRawPair e) (listRawPair_encode e) headerMap
  apply transportOutputComputer (ValidWord.encoding e.list) (nat.prod bits) (ValidWord.encoding e).list
    (computer:=c)
  intro w
  change (nat.prod bits).encode
      (Computability.decodeNat (listParts e w).header,
        frames ((listParts e w).items.map ValidWord.raw)) =
    ((ValidWord.encoding e).list).encode (listParts e w).items
  rw [(listParts e w).count_eq]
  rfl

end PlanarHom.Complexity.BitEncoding
