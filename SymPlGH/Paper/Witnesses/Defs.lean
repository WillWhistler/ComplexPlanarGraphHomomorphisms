module

public import SymPlGH.Encoding.Product
public import SymPlGH.Statement.GHDefs
public import PlanarHom.RotationFaceCycleDuality

/-!
# Signed witnesses, direct pairings and pins on one face

Vocabulary for prescribing one face and pairing the original witnesses
(Section 48).

A signed witness family assigns to every input `x` a finite set of positive and
a finite set of negative witnesses; its imbalance is the difference of the two
counts. The signed interval of an integer `a` has the labels `0, …, |a| - 1`,
all of sign `sgn a`. A direct pairing is a polynomial-time involution on the
witnesses that reverses the sign on every pair it moves, together with
polynomial-time maps in both directions between its fixed points and the
signed interval of the imbalance, keeping the sign. No family is added to both
sides.

A pinned plane input is a connected multigraph with a genus-zero rotation
system, one face of it, and prescribed colours at some vertices, each with a
corner on that face. Its value sums over the colourings that agree with the
prescribed colours.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH.Complexity

/-! ### Signed intervals and direct pairings -/

/-- The imbalance of a signed witness family at one input. -/
def imbalance {W : Type} (pos neg : Finset W) : ℤ :=
  (pos.card : ℤ) - (neg.card : ℤ)

/-- **A direct pairing** of the signed witness family `pos`, `neg`: a
polynomial-time partner map, an involution on the witnesses which moves a
witness only to one of the opposite sign, and polynomial-time maps `rank` and
`unrank` between its fixed points and the labels `0, …, |a| - 1` of the signed
interval of the imbalance `a`, inverse to each other; every fixed point has the
sign of `a`. -/
structure DirectPairing {X W : Type} [DecidableEq W] (inputEncoding : BitEncoding X)
    (witnessEncoding : BitEncoding W) (pos neg : X → Finset W) where
  partner : X × W → W
  rank : X × W → ℕ
  unrank : X × ℕ → W
  partner_polytime :
    PolytimeComputable (prodBitEncoding inputEncoding witnessEncoding) witnessEncoding partner
  rank_polytime :
    PolytimeComputable (prodBitEncoding inputEncoding witnessEncoding) natBitEncoding rank
  unrank_polytime :
    PolytimeComputable (prodBitEncoding inputEncoding natBitEncoding) witnessEncoding unrank
  partner_mem : ∀ x w, w ∈ pos x ∪ neg x → partner (x, w) ∈ pos x ∪ neg x
  partner_partner : ∀ x w, w ∈ pos x ∪ neg x → partner (x, partner (x, w)) = w
  partner_pos : ∀ x w, w ∈ pos x → partner (x, w) ≠ w → partner (x, w) ∈ neg x
  partner_neg : ∀ x w, w ∈ neg x → partner (x, w) ≠ w → partner (x, w) ∈ pos x
  fixed_pos : ∀ x w, w ∈ pos x → partner (x, w) = w → 0 < imbalance (pos x) (neg x)
  fixed_neg : ∀ x w, w ∈ neg x → partner (x, w) = w → imbalance (pos x) (neg x) < 0
  rank_lt : ∀ x w, w ∈ pos x ∪ neg x → partner (x, w) = w →
    rank (x, w) < (imbalance (pos x) (neg x)).natAbs
  unrank_rank : ∀ x w, w ∈ pos x ∪ neg x → partner (x, w) = w → unrank (x, rank (x, w)) = w
  unrank_mem : ∀ x r, r < (imbalance (pos x) (neg x)).natAbs →
    unrank (x, r) ∈ pos x ∪ neg x ∧ partner (x, unrank (x, r)) = unrank (x, r) ∧
      rank (x, unrank (x, r)) = r

/-! ### Pinned plane inputs -/

open PlanarCounting.Statement in
/-- The multigraph of a valid graph code, in the form carrying rotation systems. -/
def codeGraph (g : GraphCode) (h : g.Valid) :
    PlanarHom.MultiGraph (Fin g.vertices) (Fin g.edges.length) where
  src := (g.toGraph h).src
  dst := (g.toGraph h).dst

open PlanarCounting.Statement PlanarHom.PlanarityLRRealization in
/-- **A pinned plane input** with `q` colours: a connected multigraph with a
genus-zero rotation system (vertices plus faces equal edges plus two when there
is an edge), a corner `face` naming one face, and prescribed colours at listed
vertices, each pinned vertex having a corner on that face when there is an
edge. -/
structure PinnedFaceInput (q : ℕ) where
  graph : GraphCode
  valid : graph.Valid
  rotation : RotationRows (codeGraph graph valid)
  connected : ∀ u v, (codeGraph graph valid).componentSetoid Finset.univ u v
  genusZero : 0 < graph.edges.length →
    graph.vertices + Fintype.card rotation.Face = graph.edges.length + 2
  face : PlanarHom.MultiGraph.Kasteleyn.Dart (Fin graph.edges.length)
  pins : List (Fin graph.vertices × Fin q)
  cofacial : ∀ p ∈ pins, 0 < graph.edges.length →
    ∃ a, ((codeGraph graph valid).dartPair a).1 = p.1 ∧ rotation.faceOf a = rotation.faceOf face

/-- A pinned plane input has an edge: its corner `face` is a dart. -/
theorem PinnedFaceInput.edges_pos {q : ℕ} (input : PinnedFaceInput q) :
    0 < input.graph.edges.length := by
  have := input.face.1.isLt
  omega

open SymPlGH.GHStatement in
open scoped Classical in
/-- The value `Z_M(G; τ)` of a pinned plane input: the sum over the colourings
agreeing with every prescribed colour of the product of one matrix entry per
edge occurrence. -/
noncomputable def pinnedValue {q : ℕ} (P : Presentation q) (input : PinnedFaceInput q) :
    P.field.K :=
  ∑ σ : Fin input.graph.vertices → Fin q,
    if ∀ p ∈ input.pins, σ p.1 = p.2 then
      ∏ e : Fin input.graph.edges.length,
        P.interaction.table (σ ((codeGraph input.graph input.valid).src e))
          (σ ((codeGraph input.graph input.valid).dst e))
    else 0

end SymPlGH.Paper.Witnesses
