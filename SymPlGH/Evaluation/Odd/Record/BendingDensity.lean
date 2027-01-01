module

public import SymPlGH.Evaluation.Odd.Record.Bending
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTwists
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFlat

/-!
# The densities of the bent tree states and cap systems (statement)

Lemma 15.23 (a tree state has as normalized density a pure neutral state,
which factors as a product of pure densities over the groups of external positions of the single vertices,
each group of bounded size, ordered by the super flip; up to a scalar each block density is an actual neutral
state lying on one of finitely many rays that do not depend on the size of the tree; a full noncrossing cup
system on an interval is a tree of this kind), Lemma 15.24 (the letter type: the selected piece, its block
labels, old slot).

For a tree state without grows (`IsFlatTreeState`) on a word of pieces `U`, the vertices of
`treeVertices` are its blocks: each is keyed by its coupon, its six labels and, at every output,
the piece and the accumulated twist (`treeOutputKeys`), read from a finite table `blockTreeK`; its
positions are those of its outputs. The statement `FlatTreeDensities`: the compressed density of the
tree state, cut by the component, is the action of `c • y`, with `c` an element of `L` whose complex
image is a nonnegative real and `y` a diagram of the verification category whose fibre image is the
graded density of the product of the block spinors, ordered by the concatenated positions of the
blocks with the Koszul sign (`blockProductC`): the graded permutation of the tensor product of the
block densities. `CapSystemDensities` is the same for cap systems, the
caps keyed by `capInputKeys` (piece and accumulated twist at each input).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The compressed density `P_U (t t^*) P_U` of a state, cut by the component, for the verification
data `V`. -/
def VerificationData.stateDensity (V : VerificationData R laws) (U : List (Fin V.pieces))
    (t : R.OMap [] (U.map V.base)) : R.OMap (U.map V.base) (U.map V.base) :=
  ocomp laws (pieceProj laws V.reader V.comp U)
    (ocomp laws (ocut R V.comp (ocomp laws t (oadj laws t))) (pieceProj laws V.reader V.comp U))

/-- The compressed density `P_U (c^* c) P_U` of a costate, cut by the component. -/
def VerificationData.costateDensity (V : VerificationData R laws) (U : List (Fin V.pieces))
    (c : R.OMap (U.map V.base) []) : R.OMap (U.map V.base) (U.map V.base) :=
  ocomp laws (pieceProj laws V.reader V.comp U)
    (ocomp laws (ocut R V.comp (ocomp laws (oadj laws c) c)) (pieceProj laws V.reader V.comp U))

end SymPlGH.Evaluation.Odd.Record
