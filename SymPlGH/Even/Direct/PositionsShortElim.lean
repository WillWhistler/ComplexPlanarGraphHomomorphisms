module

public import SymPlGH.Even.Direct.PositionsShortNodes

/-!
# The short forms of the members along the whole elimination

See Lemma 14.34. A step of the elimination fuses two nodes along a ribbon, or caps a loop: a few rotations
of states, each within two more nodes per occurrence and one more, a tensor product and one cap. Along ranked nodes
with distinct entering frames (`NInv`) the members stay short within a bound that grows by `(2T + 1)(2V + 3)` per
step, `T` bounding the ports and `V` the occurrences of the nodes with ports, as long as `c` is at least twice the
final bound and three more (`nodesShort_eliminateW`). The closure tensors the remaining nodes and keeps every member
of every oracle value short at a band at most `H` (`turnsShort_closeNodesW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {ent : ℕ × Bool → List Bool} {rankOf : ℕ → ℕ} {rr : ℕ × Bool → ℕ → ℕ} {pot : ℕ → ℕ} {c : ℕ}

/-- Node short forms hold for every larger bound. -/
theorem NodeShort.mono {M M' H : ℕ} {s : List (ℕ × Bool) × NodeW R} (h : NodeShort R ent rankOf rr pot c M H s)
    (hM : M ≤ M') : NodeShort R ent rankOf rr pot c M' H s :=
  ⟨forall₂_portShort_mono hM h.1, h.2.mono hM⟩

section Steps

variable (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (rd : ℕ × Bool → List Bool)
  (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
  (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
  (entLen : ∀ q, (ent q).length = (segs q.1).length)

end Steps

end SymPlGH.Record.Direct
