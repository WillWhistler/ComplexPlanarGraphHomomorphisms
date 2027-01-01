module

public import SymPlGH.Evaluation.Odd.Record.BlockDiagram
public import SymPlGH.Evaluation.Odd.Record.RouteTransport
public import SymPlGH.Evaluation.Odd.Record.BendingDensityVertex

@[expose] public section

attribute [local simp] Function.swap

/-!
# The marginal of a block-product state at one of its blocks

Theorem 15.20 and Lemma 15.24 (the graded place
permutations).

For blocks covering a word of pieces once, with their sites, the routing of the positions back to the concatenated
sites of the blocks carries the graded density of the product of the block spinors to the density of their tensor
product (`exists_routeBack`); the positive traces of the letter algebras on the sites of the other blocks contract that
density to the product of their squared norms times the density of the remaining block (`exists_contractMor`). The
composite is a structural map (`exists_marginalMor`). So an actual state, or a diagram, whose fibre image is a multiple
of the density of a block product gives an actual state, or a diagram, on the sites of any of its blocks, whose fibre
image is that multiple times the squared norms of the other blocks times the density of the block
(`actual_block_of_product`, `diagram_block_of_product`). The squared norm of a block vanishes only at a zero spinor
(`blockNormSq_ne_zero`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix WordSiteIdx siteKron siteAdj siteUnit siteTrace sgn)
open RecordDatum
open scoped BigOperators Kronecker

namespace VerificationData
open VerShared (eFun eFun_val gradedRoute gradedRoute_apply gradedRoute_id gradedRoute_mul idxAt idxAt_lt idxAt_ofIdx
  idx_ext ofIdx ofRowCol ordOf routeExp routeValid_eFun)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-! ## Squared norms and parities of block spinors -/

/-- **The block spinor of a block is homogeneous** for the parities of the pieces. -/
def BlockHomog (k : Fin V.blockCount) : Prop :=
  Spinor.Homogeneous V.parity (spin := V.spin) (U := V.blockSites k) fun s => V.blockCoeff k (wordIdxNats s)

/-! ## The positive traces of words -/

/-- **The positive trace of a letter algebra**: the adjoint of its unit. -/
def NMor.traceLetter (a : Fin V.pieces) : V.NMor [a] [] := (NMor.unit V a).adj

/-- **The positive trace of a word of pieces**: the tensor product of the traces of its letter algebras. -/
def NMor.wordTrace : ∀ W : List (Fin V.pieces), V.NMor W []
  | [] => NMor.id V []
  | a :: W => (NMor.traceLetter V a).tensor (NMor.wordTrace W)

omit V in
/-- The tensor product with the unit matrix of the empty word on the left. -/
theorem siteKron_one_nil_left {S : Overlap.SiteAlphabet} {X Y : List (Fin S.types)} (M : SiteMatrix ℂ S X Y) :
    siteKron (1 : SiteMatrix ℂ S [] []) M = M := by
  ext z x
  simp [siteKron, Matrix.kroneckerMap_apply, Overlap.siteAppendEquiv]

/-! ## The contraction of the other blocks -/

/-! ## The routing of a word back to the sites of its blocks -/

/-! ## The marginal at one block -/

end VerificationData

end SymPlGH.Evaluation.Odd.Record
