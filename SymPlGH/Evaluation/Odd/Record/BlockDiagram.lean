module

public import SymPlGH.Evaluation.Odd.Record.RouteTransport
public import SymPlGH.Evaluation.Odd.Record.SiteEven
public import SymPlGH.Evaluation.Odd.Record.DensityKron
public import SymPlGH.Evaluation.Odd.Record.BendingDensity
public import SymPlGH.Evaluation.Odd.Phase.CheckEntries

@[expose] public section

attribute [local simp] Function.swap

/-!
# The positions of the blocks of a list of blocks

Theorem 15.20 and Lemma 15.24 (the graded place permutations).

For a list of blocks (block index, positions) whose positions cover the word of pieces `U` once and
whose sites fit the pieces of `U`: the concatenated sites of the blocks (`blockWord`), the product of
the block spinors on them (`blockTensorSpinor`), the bijection of the concatenated positions onto the
positions of the word (`posEquiv`), the product spinor read at the positions of the blocks
(`blockTensorSpinor_eq`), and the sign of the routing of the blocks as the inversion sign of their
positions (`routeExp_posEquiv`), which is the sign of `blockProductC`. Structural maps are diagrams
(`structural_mem_diagrams`), and fibre images of actual maps are even (`siteEven_nmorω`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron sgn)
open RecordDatum

namespace VerificationData
open VerShared (degAt degAt_eq eFun eFun_val idxAt routeExp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The concatenated sites of a list of blocks. -/
def blockWord (bl : List (Fin V.blockCount × List ℕ)) : List (Fin V.pieces) :=
  bl.flatMap fun b => V.blockSites b.1

/-- **The fibre image of an actual map is even.** -/
theorem siteEven_nmorω {U W : List (Fin V.pieces)} (f : V.NMor U W) : SiteEven f.ω :=
  siteEven_of_comm (V.omega_even f.1 f.2)

/-! ## The positions of the blocks -/

end VerificationData

end SymPlGH.Evaluation.Odd.Record
