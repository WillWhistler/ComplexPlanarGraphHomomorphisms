module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramGraph
public import SymPlGH.Paper.Witnesses.PinnedInputs

/-!
# The twist of order sixteen as a sorted sheet

The twist of order sixteen with pins on one face (Section 49), as a sorted test for the one-face theorem of
Section 48. The twist `H = twist16` carries a twin bit on
every colour of each shore: the left colour `2a + u` and the right colour
`2b + v`, with `a, b` indices of `H` and `u, v` bits, are joined by the entry
`(-1)^(u+v) H(a, b)` of a block on thirty-two colours per shore. A common
edge scalar `c` multiplies every entry. The sorted sheet of this block has as
public matrix its bipartite double on sixty-four colours, which is `c` times
the twinned double `M(H)`.

* `twistTwinBlock`: the block of the twist with twin bits.
* `symmetricBlock_twistTwinBlock`: its bipartite double is the table
  `twistDoubleTable` of the twinned double on the states
  `32 · shore + 2 · index + twin bit`, the left shore first.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH.Paper.RealHadamard SymPlGH.Paper.Example

/-- The block of the twist of order sixteen with twin bits: the entry
`(-1)^(u+v) H(a, b)` between the left colour `2a + u` and the right colour
`2b + v`, with `H = twist16`. -/
def twistTwinBlock (r s : Fin 32) : ℤ :=
  (-1) ^ (r.val % 2 + s.val % 2) *
    twist16 ⟨r.val / 2, by omega⟩ ⟨s.val / 2, by omega⟩

theorem twistDoubleTable_castAdd_natAdd (r s : Fin 32) :
    twistDoubleTable (Fin.castAdd 32 r) (Fin.natAdd 32 s) = twistTwinBlock r s := by
  revert r s
  decide

theorem twistDoubleTable_natAdd_castAdd (r s : Fin 32) :
    twistDoubleTable (Fin.natAdd 32 s) (Fin.castAdd 32 r) = twistTwinBlock r s := by
  revert r s
  decide

theorem twistDoubleTable_castAdd_castAdd (r s : Fin 32) :
    twistDoubleTable (Fin.castAdd 32 r) (Fin.castAdd 32 s) = 0 := by
  revert r s
  decide

theorem twistDoubleTable_natAdd_natAdd (r s : Fin 32) :
    twistDoubleTable (Fin.natAdd 32 r) (Fin.natAdd 32 s) = 0 := by
  revert r s
  decide

/-- **The bipartite double of the twist block** is the twinned double of the
twist: on the sixty-four states `32 · shore + 2 · index + twin bit`, with the
left shore first, its entries are those of `twistDoubleTable`, times the
common edge scalar `c`. -/
theorem symmetricBlock_twistTwinBlock {K : Type} [CommRing K] (c : K) (i j : Fin (32 + 32)) :
    SymPlGH.TwoSorted.symmetricBlock (fun r s => c * (twistTwinBlock r s : K)) i j =
      c * (twistDoubleTable i j : K) := by
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  unfold SymPlGH.TwoSorted.symmetricBlock
  simp only [Equiv.symm_apply_apply]
  rcases x with r | r <;> rcases y with s | s <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      twistDoubleTable_castAdd_castAdd, twistDoubleTable_castAdd_natAdd,
      twistDoubleTable_natAdd_castAdd, twistDoubleTable_natAdd_natAdd, Int.cast_zero, mul_zero]

end SymPlGH.Paper.Witnesses
