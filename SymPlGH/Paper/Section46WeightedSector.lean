module

public import SymPlGH.Paper.Section46WeightedBip
public import SymPlGH.Paper.Section46MatchgateJoining

/-!
# Contractions of matchgate signatures on concentric sectors
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical

open SymPlGH.Bridge

/-- A table on a linearly ordered interval of bits, satisfying the matchgate identities. -/
structure Signature (b : ℕ) where
  table : Finset (Fin b) → ℂ
  valid : CaiFuMatchgateIdentities table

namespace Signature

def change {a b : ℕ} (h : a = b) (X : Signature a) : Signature b := h ▸ X

/-- Bring the last `r` bits to the front in cyclic order. -/
def rotate {b : ℕ} (r : ℕ) (X : Signature b) : Signature b :=
  ⟨(cyclicShift^[r]) X.table, by
    induction r with
    | zero => exact X.valid
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact caiFu_cyclicShift ih⟩

def reverse {b : ℕ} (X : Signature b) : Signature b :=
  ⟨reversal X.table, caiFu_reversal X.valid⟩

/-- Glue the last `s` blocks of `X` to the first `s` of `Y` in facing order,
reversing the entire joined interval, including the bits inside the blocks. -/
def join (l a s b : ℕ) (X : Signature ((a+s)*l)) (Y : Signature ((s+b)*l)) :
    Signature ((a+b)*l) :=
  let X' := X.change (Nat.add_mul a s l)
  let Y' := Y.change (Nat.add_mul s b l)
  change (Nat.add_mul a b l).symm
    ⟨planeJoin (k := s*l) X'.table Y'.table, caiFu_planeJoin X'.valid Y'.valid⟩

end Signature

/-- One family of matchgate signatures, with fixed readings at the vertices of
degrees two, six and ten. Only these three degrees occur on the concentric graphs. -/
structure SectorData (l : ℕ) where
  direct : Bool
  edge : Signature (2*l)
  two : Signature (2*l)
  six : Signature (6*l)
  ten : Signature (10*l)

namespace SectorData
variable {l : ℕ} (G : SectorData l)

/-- Change a direct joining to a plane joining by reversing the bits inside **both**
blocks of the edge signature. This is a full reversal followed by the block exchange. -/
def line : Signature (2*l) :=
  if G.direct then G.edge.reverse.rotate l else G.edge

/-- The horizontal path with `n` internal vertices, ending in a free edge block.
Its first edge meets the marked vertex and its last edge meets the next sector. -/
def path : ℕ → Signature (2*l)
  | 0 => G.line
  | n+1 => Signature.join l 1 1 1 (Signature.join l 1 1 1 G.line G.two) (path n)

/-- Attach the outgoing path, then each of the downward radial edges. After each
attachment move the resulting block to the front so that the next attachment is
again at the last block. The final rotation restores the original order
(upward radial blocks, input, downward radial blocks, output). -/
def row (up down n : ℕ) (V : Signature ((up + 1 + down + 1) * l)) :
    Signature ((up + 1 + down + 1) * l) :=
  let a := up + 1 + down
  let start := (Signature.join l a 1 1 V (G.path n)).rotate l
  let step := fun X => (Signature.join l a 1 1 X G.line).rotate l
  ((step^[down]) start).rotate ((up+1)*l)

/-- Add one row below a strip along its four exposed radial edges. The resulting
order is all outputs from bottom to top, all inputs from top to bottom, then
the new downward edges. -/
def extend {l : ℕ} (r down : ℕ) (X : Signature ((2*r+4)*l))
    (Y : Signature ((4+1+down+1)*l)) : Signature ((2*(r+1)+down)*l) :=
  let Z := Signature.join l (2*r) 4 (1+down+1) X
    (Y.change (by rw [show 4+1+down+1 = 4+(1+down+1) by omega]))
  (Z.rotate l).change (by rw [show 2*r+(1+down+1) = 2*(r+1)+down by omega])

/-- Top row followed by `t` interior rows, still open at the bottom. -/
def prefixRows (n : ℕ → ℕ) : (t : ℕ) → Signature ((2*(t+1)+4)*l)
  | 0 => (G.row 0 4 (n 0) G.six).rotate l
  | t+1 => extend (t+1) 4 (prefixRows n t) (G.row 4 4 (n (t+1)) G.ten)

/-- Close the strip with its bottom row. The two free intervals consist of the
inputs in row order and the outputs in reverse row order. Here `t + 2` is the number
of rows and `n i` counts the internal vertices on the path in row `i`. -/
def sector (n : ℕ → ℕ) (t : ℕ) : Signature (2*((t+2)*l)) :=
  let Z := extend (t+1) 0 (G.prefixRows n t) (G.row 4 0 (n (t+1)) G.six)
  (Z.rotate ((t+2)*l)).change (by rw [Nat.add_zero, Nat.mul_assoc])

/-- One sector as a matrix. The reversal built into `gammaMatrix` accounts for
the order of the rows and the bit order at every horizontal seam. -/
def transfer (n : ℕ → ℕ) (t : ℕ) : Transfer ((t+2)*l) :=
  gammaMatrix _ (G.sector n t).table

theorem transfer_mem (n : ℕ → ℕ) (t : ℕ) :
    G.transfer n t ∈ matchgateClass ((t+2)*l) :=
  (matchgateIdentities_iff_mem_matchgateClass _).mp (G.sector n t).valid

end SectorData

end SymPlGH.Paper.MatchgateCycles.Weighted

